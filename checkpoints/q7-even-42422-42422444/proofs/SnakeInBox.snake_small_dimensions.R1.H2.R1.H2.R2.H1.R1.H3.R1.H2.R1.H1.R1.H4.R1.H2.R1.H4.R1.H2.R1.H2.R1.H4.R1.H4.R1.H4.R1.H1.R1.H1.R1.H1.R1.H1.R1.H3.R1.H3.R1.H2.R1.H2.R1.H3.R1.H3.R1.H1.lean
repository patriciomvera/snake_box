import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s22202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117012562409111576) (lf 57349) (lf 57349)) (node (lf 3288653861) (lf 1103500665089097736) (lf 3288653861) (lf 3288653861)) (node (lf 1098997070629994644) (lf 6125057704176870785044) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3522871)) (node (node (lf 109960827576452) (lf 7822320307239519846454) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638307581975) (lf 134701180649508) (lf 34638307581975) (lf 34638307581975)) (node (lf 6778806339) (lf 7453250307880231714852) (lf 6778806339) (lf 6778806339)) (lf 3482023)) (node (node (lf 172051) (lf 7822320312737077985344) (lf 172051) (lf 172051)) (node (lf 1597507) (lf 138003608223824) (lf 1597507) (lf 1597507)) (lf 2007251) (lf 116553870163979)) (node (node (lf 2080595991) (lf 9371927890719907987540) (lf 2080595991) (lf 2080595991)) (node (lf 119310502109321) (lf 855785093397463048) (lf 119310502109321) (lf 119310502109321)) (lf 3195139) (lf 819749693805658136))) (node (node (node (lf 1597573) (lf 1144008871808286764) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1103472078591655956) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865737) (lf 81369229557780) (lf 66526426865737) (lf 66526426865737)) (lf 3227973)) (node (node (lf 81605370723245044590002182) (lf 1116992771199778870) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 137999849750566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13134568224772871192612) (lf 972868784883105830) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3391869)) (node (node (lf 84023517546408279848181766) (lf 1026926274868330560) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 55530236715075) (lf 666607517010395144) (lf 55530236715075) (lf 55530236715075)) (lf 2023543) (lf 981890277923356683)) (node (node (lf 1318945) (lf 1144039658134208598) (lf 1318945) (lf 1318945)) (node (lf 1654980) (lf 5534689831825006821388) (lf 1654980) (lf 1654980)) (lf 3244301) (lf 981884780365135896))) (node (node (node (lf 2483134469) (lf 981879282807259180) (lf 2483134469) (lf 2483134469)) (node (lf 103365704188044) (lf 134700241125398) (lf 103365704188044) (lf 103365704188044)) (node (lf 104576584825608357357895706) (lf 6125057705276382412822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375445)) (node (node (lf 1187857) (lf 105558888153146) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 1130525563669954602) (lf 12953559213) (lf 12953559213)) (node (lf 1925227) (lf 108863999754288) (lf 1925227) (lf 1925227)) (lf 109960223064088)) (node (node (lf 48930482233353) (lf 954873079011115080) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377182341) (lf 7969687068957837836296) (lf 125908377182341) (lf 125908377182341)) (lf 25233924214) (lf 109960223309896)) (node (node (lf 11476983971) (lf 1117021358502264934) (lf 11476983971) (lf 11476983971)) (node (lf 1695943) (lf 7231817308207136849932) (lf 1695943) (lf 1695943)) (lf 3195163) (lf 900825483422728216))) (node (node (node (lf 188423) (lf 9372062976718496792620) (lf 188423) (lf 188423)) (node (lf 3288702993) (lf 138001058578458) (lf 3288702993) (lf 3288702993)) (node (lf 69825364451407) (lf 828753601236353050) (lf 69825364451407) (lf 69825364451407)) (lf 3318163)) (node (node (lf 5570207763) (lf 1117009263874179130) (lf 5570207763) (lf 5570207763)) (node (lf 1144019871287656606) (lf 138003608961118) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925295) (lf 891820483728162884) (lf 1925295) (lf 1925295)) (lf 900814492534374444)) (node (node (lf 2214813717) (lf 9150611991234194735176) (lf 2214813717) (lf 2214813717)) (node (lf 40136939708425) (lf 7453223270889304653832) (lf 40136939708425) (lf 40136939708425)) (lf 893021) (lf 139647037456470)) (node (node (lf 94569074278532) (lf 1103473177297993736) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 6124994653782087483412) (lf 14698569875) (lf 14698569875)) (lf 3424553) (lf 116554004594712)))) (node (node (node (node (lf 548871) (lf 136347495743512) (lf 548871) (lf 548871)) (node (lf 162730271342600) (lf 1103463281961631756) (lf 162730271342600) (lf 162730271342600)) (node (lf 47834326425623) (lf 7305649324896429572116) (lf 47834326425623) (lf 47834326425623)) (lf 3473723)) (node (node (lf 614411) (lf 900819987877920822) (lf 614411) (lf 614411)) (node (lf 11437512780695877238806) (lf 1103486373316771876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181459491) (lf 90165322580004) (lf 7181459491) (lf 7181459491)) (lf 3539315)) (node (node (lf 172037) (lf 900825485436059712) (lf 172037) (lf 172037)) (node (lf 5033746499) (lf 6124949611188743929864) (lf 5033746499) (lf 5033746499)) (lf 2023635) (lf 125351036928011)) (node (node (lf 6375596055) (lf 9371972926716181774420) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 101164197216264) (lf 1663051) (lf 1663051)) (lf 3326211) (lf 94563771711512))) (node (node (node (lf 1204363) (lf 900814489246040108) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 134700106907668) (lf 26941055082509) (lf 26941055082509)) (node (lf 12691760790363645214744) (lf 101165002522644) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260743)) (node (node (lf 1433745) (lf 9150566945342316298294) (lf 1433745) (lf 1433745)) (node (lf 12886417590) (lf 1103490771497566246) (lf 12886417590) (lf 12886417590)) (node (lf 15369543845) (lf 909828290939273254) (lf 15369543845) (lf 15369543845)) (lf 3506557)) (node (node (lf 100065692762246) (lf 1144019866924793920) (lf 100065692762246) (lf 100065692762246)) (node (lf 11953940565910847266820) (lf 6051207670890045292552) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8121147447) (lf 105562176798784)) (node (node (lf 12953329809) (lf 1144042956669141078) (lf 12953329809) (lf 12953329809)) (node (lf 1605772) (lf 6124985642184786214924) (lf 1605772) (lf 1605772)) (lf 3244303) (lf 1116992771199516696))) (node (node (node (lf 9463472261) (lf 1144008871808516140) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 1103486372377247766) (lf 4228259887) (lf 4228259887)) (node (lf 122610245066907) (lf 828753600967917590) (lf 122610245066907) (lf 122610245066907)) (lf 3490133)) (node (node (lf 2214731785) (lf 1144019866924613690) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956091) (lf 134703462531120) (lf 69823350956091) (lf 69823350956091)) (node (lf 13355992207901063725098) (lf 891817192172601406) (lf 13355992207901063725098) (lf 13355992207901063725098)) (lf 9060401176)) (node (node (lf 10330573015638421438472) (lf 981894675970048072) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 47834058006599) (lf 828750301493461000) (lf 47834058006599) (lf 47834058006599)) (lf 16711884985) (lf 116557292945492)) (node (node (lf 15235113123) (lf 1130480481410842632) (lf 15235113123) (lf 15235113123)) (node (lf 184723389923344) (lf 7231844329804901122060) (lf 184723389923344) (lf 184723389923344)) (lf 3391773) (lf 1026926274868150296))) (node (node (node (lf 1237127) (lf 100061329965110) (lf 1237127) (lf 1237127)) (node (lf 417827) (lf 137999044706330) (lf 417827) (lf 417827)) (node (lf 17114587343) (lf 738678303040503840) (lf 17114587343) (lf 17114587343)) (lf 3424613)) (node (node (lf 3422773267) (lf 136347495612474) (lf 3422773267) (lf 3422773267)) (node (lf 1581121) (lf 1130525565012131902) (lf 1581121) (lf 1581121)) (lf 1007735) (lf 1116987273641295883)) (node (node (lf 2214764557) (lf 1144024264971436104) (lf 2214764557) (lf 2214764557)) (node (lf 48933703852101) (lf 747672308155727880) (lf 48933703852101) (lf 48933703852101)) (lf 16779215036) (lf 1117012562409111563)) (node (node (lf 1026915284114751620) (lf 137997836484616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972254741) (lf 675621313334919188) (lf 48933972254741) (lf 48933972254741)) (lf 3391789) (lf 1053958868151468056)))) (node (node (node (node (lf 286739) (lf 7379517379178834346028) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 1130494775330652172) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215151126) (lf 828753600833699860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 1663115) (lf 8043735279319965663286) (lf 1663115) (lf 1663115)) (node (lf 101717107859607) (lf 1130514568150859812) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772442787) (lf 7305793448880598712356) (lf 15772442787) (lf 15772442787)) (lf 3424633)) (node (node (lf 14228299922) (lf 954868679890862144) (lf 14228299922) (lf 14228299922)) (node (lf 14161584323) (lf 6051198663690790535176) (lf 14161584323) (lf 14161584323)) (lf 2056371) (lf 136347495383051)) (node (node (lf 12819112095) (lf 1026940568519524438) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 7305793433487435923464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3383707) (lf 1053936877918584856))) (node (node (node (lf 1597587) (lf 8633977040986658373676) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 1130512368053829652) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711885001) (lf 882786896194338836) (lf 16711885001) (lf 16711885001)) (lf 3195211)) (node (node (lf 1695883) (lf 1053942375477198902) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 1103503965637296166) (lf 136352328261814) (lf 136352328261814)) (node (lf 1612353544697692230) (lf 7305793449980110340134) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3408255)) (node (node (lf 13745439023113) (lf 9150611986836148224064) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 7231799291609604079624) (lf 125908377182403) (lf 125908377182403)) (lf 7986798679) (lf 1116998269764829248)) (node (node (lf 2885984291) (lf 1117012562409209946) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 7010429357724455305228) (lf 6376005711) (lf 6376005711)) (lf 3162391) (lf 116553870163992))) (node (node (node (lf 10000375941) (lf 9371927868729675431980) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 137998776270870) (lf 11745452199) (lf 11745452199)) (node (lf 1126021967331803290) (lf 855785094336987158) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178841)) (node (node (lf 5436088337) (lf 1026930672914726970) (lf 5436088337) (lf 5436088337)) (node (lf 106115691372719) (lf 16844980272) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442795) (lf 972885284000301124) (lf 15772442795) (lf 15772442795)) (lf 9060532248)) (node (node (lf 6107389979) (lf 1117002666804428872) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 720650712538939400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1007723) (lf 1117009264881107028)) (node (node (lf 6778298403) (lf 1103464381204840456) (lf 6778298403) (lf 6778298403)) (node (lf 5839167571) (lf 828752500785184780) (lf 5839167571) (lf 5839167571)) (lf 3178785) (lf 954873077803057176))) (node (node (node (lf 40133852274697) (lf 1116992771199549494) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282388627) (lf 137999447097376) (lf 12282388627) (lf 12282388627)) (node (lf 1818840) (lf 891800691847594016) (lf 1818840) (lf 1818840)) (lf 3408231)) (node (node (lf 12013707411) (lf 1053962166686400570) (lf 12013707411) (lf 12013707411)) (node (lf 175926222913568) (lf 1130514570432561222) (lf 175926222913568) (lf 175926222913568)) (lf 1007715) (lf 100062403674123)) (node (node (lf 1279072873855795212) (lf 981901273039814740) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 12101460473106039078920) (lf 7305658325498614562824) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 14093884496544902398014) (lf 1053967664244621323)) (node (node (lf 6912598055) (lf 1130507969201946632) (lf 6912598055) (lf 6912598055)) (node (lf 12544200348022960848916) (lf 7305604288900155785236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3309873) (lf 125351037157400)))) (node (node (node (node (lf 1106053) (lf 9371765739143089799212) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 137998105182220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106603545) (lf 7969741118750436147220) (lf 48934106603545) (lf 48934106603545)) (lf 3522881)) (node (node (lf 11611021453) (lf 981884780365398070) (lf 11611021453) (lf 11611021453)) (node (lf 135801968320663) (lf 1103503965503078436) (lf 135801968320663) (lf 135801968320663)) (node (lf 59930162274341) (lf 972867685371740196) (lf 59930162274341) (lf 59930162274341)) (lf 3539321)) (node (node (lf 1237015) (lf 8634031095177303195712) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 7010429355525432049672) (lf 15235342531) (lf 15235342531)) (lf 9224480056518695862450) (lf 954868683179196480)) (node (node (lf 14966579355) (lf 1144034160575987798) (lf 14966579355) (lf 14966579355)) (node (lf 15772246211) (lf 7969885227341442498568) (lf 15772246211) (lf 15772246211)) (lf 3260681) (lf 864791188308672536))) (node (node (node (lf 872488965) (lf 8043735273822407524396) (lf 872488965) (lf 872488965)) (node (lf 103365704237220) (lf 1103472078725873686) (lf 103365704237220) (lf 103365704237220)) (node (lf 52232909840411) (lf 8191246162823429537812) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 1433759) (lf 9371999931821271629878) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909034) (lf 1130507971483648042) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876169) (lf 7969885243834116915238) (lf 1876169) (lf 1876169)) (lf 9059893259)) (node (node (lf 48929945346057) (lf 9372062987713613070400) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377215173) (lf 5903651732698609958920) (lf 125908377215173) (lf 125908377215173)) (lf 16712130743) (lf 954873081225707592)) (node (node (lf 11208532131) (lf 9372063002007264231514) (lf 11208532131) (lf 11208532131)) (node (lf 13893198023) (lf 666609716033650700) (lf 13893198023) (lf 13893198023)) (lf 3326231) (lf 6845579288))) (node (node (node (lf 13221666949) (lf 9371972904725949218860) (lf 13221666949) (lf 13221666949)) (node (lf 1433767) (lf 1130493676758532122) (lf 1433767) (lf 1433767)) (node (lf 761947) (lf 828750302701420570) (lf 761947) (lf 761947)) (lf 3440987)) (node (node (lf 10805715081) (lf 1144024264971190330) (lf 10805715081) (lf 10805715081)) (node (lf 140200686117023) (lf 134702926594110) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315742765) (lf 999907981276201030) (lf 7315742765) (lf 7315742765)) (lf 136348770959384)) (node (node (lf 981871590588432522) (lf 8634058121173113978952) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 113263053914246) (lf 738665108900970504) (lf 113263053914246) (lf 113263053914246)) (lf 2056427) (lf 125351037157383)) (node (node (lf 6778363941) (lf 1130491476527284232) (lf 6778363941) (lf 6778363941)) (node (lf 14698586323) (lf 101164465389580) (lf 14698586323) (lf 14698586323)) (lf 3260711) (lf 109958008471576))) (node (node (node (lf 900799099506311300) (lf 8043645207327418089526) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 169328146415636) (lf 1130525562998865952) (lf 169328146415636) (lf 169328146415636)) (node (lf 1769632) (lf 7305658340891777351716) (lf 1769632) (lf 1769632)) (lf 3441003)) (node (node (lf 14161207443) (lf 1144039658134208570) (lf 14161207443) (lf 14161207443)) (node (lf 106115557171361) (lf 1130525565549002822) (lf 106115557171361) (lf 106115557171361)) (lf 679987) (lf 105557411708939)) (node (node (lf 2214846491) (lf 1117009263874195540) (lf 2214846491) (lf 2214846491)) (node (lf 14564270279) (lf 101164196954120) (lf 14564270279) (lf 14564270279)) (lf 17114587327) (lf 136347495743499)) (node (node (lf 95668720124038) (lf 1130512367248523272) (lf 95668720124038) (lf 95668720124038)) (node (lf 1098997070630109380) (lf 7231844334202947633172) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3473717) (lf 139646433148952))))) (node (node (node (node (node (lf 90117) (lf 1144034160575987736) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 1130522262853320712) (lf 2617548809) (lf 2617548809)) (node (lf 52232775721031) (lf 738671705970737172) (lf 52232775721031) (lf 52232775721031)) (lf 3359035)) (node (node (lf 106507) (lf 900819986804178998) (lf 106507) (lf 106507)) (node (lf 65425170161703) (lf 137999715532836) (lf 65425170161703) (lf 65425170161703)) (node (lf 7181492323) (lf 101166076002340) (lf 7181492323) (lf 7181492323)) (lf 3359091)) (node (node (lf 204821) (lf 900825484362317888) (lf 204821) (lf 204821)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (lf 2007219) (lf 119855827861562)) (node (node (lf 4228112411) (lf 1026937270118940756) (lf 4228112411) (lf 4228112411)) (node (lf 13490495625) (lf 882806691161735176) (lf 13490495625) (lf 13490495625)) (lf 3227907) (lf 94561892663320))) (node (node (node (lf 1204359) (lf 7379562415175108132908) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1130493676355878932) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972287513) (lf 855785094202769428) (lf 48933972287513) (lf 48933972287513)) (lf 3342661)) (node (node (lf 1187979) (lf 1144014369366655030) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 134702523793446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603340847750348836) (lf 855785095410728998) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3416479)) (node (node (lf 84023517546408279781031942) (lf 105559962075200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042054213) (lf 7969660047360073564168) (lf 55531042054213) (lf 55531042054213)) (lf 8523817079) (lf 981890281211904064)) (node (node (lf 4362346521) (lf 136347495743574) (lf 4362346521) (lf 4362346521)) (node (lf 13557596300) (lf 5682263784414951669772) (lf 13557596300) (lf 13557596300)) (lf 3326221) (lf 1026920777309929496))) (node (node (node (lf 4630618117) (lf 1026915279752052780) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 137998776008726) (lf 1433647) (lf 1433647)) (node (lf 104576584816600607743361050) (lf 738672805482364950) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391829)) (node (node (lf 1140957193) (lf 981890277923356730) (lf 1140957193) (lf 1140957193)) (node (lf 12886450348) (lf 16443179056) (lf 12886450348) (lf 12886450348)) (node (lf 58830516477995) (lf 107757508788272) (lf 58830516477995) (lf 58830516477995)) (lf 109955994812427)) (node (node (lf 10330573015638421454868) (lf 8634031099575349706824) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8412670170696942895236) (lf 6051252706886319079432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 206716307161176) (lf 109958008471563)) (node (node (lf 12013854883) (lf 1144042956669141094) (lf 12013854883) (lf 12013854883)) (node (lf 1827023) (lf 7305604284502109274124) (lf 1827023) (lf 1827023)) (lf 3244315) (lf 954868679756480536))) (node (node (node (lf 319495) (lf 864791188308705334) (lf 319495) (lf 319495)) (node (lf 11215908654132681342992) (lf 1130507970409906202) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967070927) (lf 891813891624452122) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 1812127763) (lf 119852807929914) (lf 1812127763) (lf 1812127763)) (node (lf 1144019871287591070) (lf 1130512370872401982) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 2089167) (lf 7969885260326791331908) (lf 2089167) (lf 2089167)) (lf 900814492802809900)) (node (node (lf 2214813709) (lf 9371972920119112007752) (lf 2214813709) (lf 2214813709)) (node (lf 48933703852103) (lf 738665111048454152) (lf 48933703852103) (lf 48933703852103)) (lf 208915397443676) (lf 139646433148939)) (node (node (lf 125355869642914) (lf 1130494775062216712) (lf 125355869642914) (lf 125355869642914)) (node (lf 981901281160872082) (lf 828744804740546580) (lf 981901281160872082) (lf 981901281160872082)) (lf 3457321) (lf 981901273039798296)))) (node (node (node (node (lf 155659) (lf 1117021358502264856) (lf 155659) (lf 155659)) (node (lf 162730942431240) (lf 1130484879725854732) (lf 162730942431240) (lf 162730942431240)) (node (lf 52232641372183) (lf 738671708118220820) (lf 52232641372183) (lf 52232641372183)) (lf 3506491)) (node (node (lf 1155211) (lf 8633977046484216512566) (lf 1155211) (lf 1155211)) (node (lf 105015777091763) (lf 1130507971080994852) (lf 105015777091763) (lf 105015777091763)) (node (lf 15772459235) (lf 972867685371478052) (lf 15772459235) (lf 15772459235)) (lf 3252619)) (node (node (lf 696341) (lf 8633977051981774651456) (lf 696341) (lf 696341)) (node (lf 5570617411) (lf 7969624018563054534664) (lf 5570617411) (lf 5570617411)) (lf 2023603) (lf 6845579275)) (node (node (lf 6375858207) (lf 1117009263874326612) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 972878683709308936) (lf 58829979607107) (lf 58829979607107)) (lf 3449251) (lf 981879282806915096))) (node (node (node (lf 1335435) (lf 8043681230626878980140) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 137998641790996) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564368585) (lf 972878684514615316) (lf 14564368585) (lf 14564368585)) (lf 3342663)) (node (node (lf 1695889) (lf 9371927874227233570870) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 1130512369261789222) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099004218327990436) (lf 101166210482214) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539325)) (node (node (lf 100066162565254) (lf 8412697187890150195264) (lf 100066162565254) (lf 100066162565254)) (node (lf 13490495683) (lf 6124994647185017716744) (lf 13490495683) (lf 13490495683)) (lf 8523800679) (lf 105559961894923)) (node (node (lf 105563922088080) (lf 1144050653250650198) (lf 105563922088080) (lf 105563922088080)) (node (lf 1695823) (lf 6272559594774731063308) (lf 1695823) (lf 1695823)) (lf 3260687) (lf 1144014369366392856))) (node (node (node (lf 10000343173) (lf 8412697176895033917484) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1130512368188047382) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 747680006884605974) (lf 122610245001371) (lf 122610245001371)) (lf 3539285)) (node (node (lf 3288473609) (lf 954873077803057210) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 138001997414448) (lf 69823350956087) (lf 69823350956087)) (node (lf 109412288167125515646877738) (lf 104465953325118) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 5771558923)) (node (node (lf 1269787) (lf 1026930672914841672) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 7231844327605877866504) (lf 56630687899719) (lf 56630687899719)) (lf 1121531563521802424) (lf 116554004594699)) (node (node (lf 8338730055520019054755) (lf 1103463281693196296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1513254010252492816) (lf 7305631306099873546252) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3440925) (lf 1053947873035026456))) (node (node (node (lf 1368199) (lf 981884780365168694) (lf 1368199) (lf 1368199)) (node (lf 417811) (lf 1130525562596212762) (lf 417811) (lf 417811)) (node (lf 17114587295) (lf 747685502295261216) (lf 17114587295) (lf 17114587295)) (lf 3457381)) (node (node (lf 5570256915) (lf 139646433148986) (lf 5570256915) (lf 5570256915)) (node (lf 35738356162593) (lf 1103490773510832196) (lf 35738356162593) (lf 35738356162593)) (lf 974947) (lf 864791193073483830)) (node (node (lf 6241394701) (lf 9150639012831959007304) (lf 6241394701) (lf 6241394701)) (node (lf 44535120437257) (lf 828753600028393480) (lf 44535120437257) (lf 44535120437257)) (lf 2089087) (lf 1144034160575987723)) (node (node (lf 125355869642884) (lf 134702523547656) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544200349672429731908) (lf 7969669061156398088212) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3440941) (lf 1117009263874179096)))) (node (node (node (node (lf 548883) (lf 7822239236948668891180) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 1130496974353940492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777753) (lf 7231871355800711905300) (lf 1777753) (lf 1777753)) (lf 3375425)) (node (node (lf 1155085) (lf 8634031089679745056822) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 134701180911652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1053967672365564066) (lf 882795692287361060) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3449251)) (node (node (lf 116558232961156) (lf 8043735284817523802176) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 6124985639985762959368) (lf 15235326147) (lf 15235326147)) (lf 1859795) (lf 139646432919563)) (node (node (lf 14966595743) (lf 119853613269078) (lf 14966595743) (lf 14966595743)) (node (lf 14698537163) (lf 882780299124572168) (lf 14698537163) (lf 14698537163)) (lf 3178761) (lf 1116987273641295896))) (node (node (node (lf 1597603) (lf 9150485875051465343020) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 137998642053140) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354006204616) (lf 7453376399873705295892) (lf 136354006204616) (lf 136354006204616)) (lf 3244363)) (node (node (lf 1302663) (lf 1116992771199909942) (lf 1302663) (lf 1302663)) (node (lf 16644571321) (lf 1130525563401519142) (lf 16644571321) (lf 16644571321)) (node (lf 1612353544697692198) (lf 882796791798988838) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3441023)) (node (node (lf 48929945346069) (lf 9371972915721065496640) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295834821) (lf 7305586267904576503816) (lf 14295834821) (lf 14295834821)) (lf 7986798647) (lf 1116998268757737483)) (node (node (lf 2886000675) (lf 1144034160576086106) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (lf 3211543) (lf 5771837464))) (node (node (node (lf 11074117765) (lf 1026915279886385196) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 1103503964563554326) (lf 12819226795) (lf 12819226795)) (node (lf 1126020317460381850) (lf 101165136740374) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342681)) (node (node (lf 5436219409) (lf 109958008471610) (lf 5436219409) (lf 5436219409)) (node (lf 106115691372703) (lf 134704670638128) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772246187) (lf 909835988728627270) (lf 15772246187) (lf 15772246187)) (lf 6845300747)) (node (node (lf 85232590957989897410068490) (lf 1144024264971305032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 927851487757353094) (lf 7969714090555602108424) (lf 927851487757353094) (lf 927851487757353094)) (lf 1007707) (lf 1117009263874179083)) (node (node (lf 368677) (lf 1130485978969063432) (lf 368677) (lf 368677)) (node (lf 6107603027) (lf 7453223273088327909388) (lf 6107603027) (lf 6107603027)) (lf 3244321) (lf 109956934729752))) (node (node (node (lf 4899151881) (lf 7379562420672666271798) (lf 4899151881) (lf 4899151881)) (node (lf 3422855189) (lf 134702523744288) (lf 3422855189) (lf 3422855189)) (node (lf 14899937440) (lf 101165807829024) (lf 14899937440) (lf 14899937440)) (lf 3457383)) (node (node (lf 14161191059) (lf 1117012562409111610) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421881) (lf 134703462613062) (lf 106115691421881) (lf 106115691421881)) (lf 1007667) (lf 1053942377423388726)) (node (node (lf 1279072873453092876) (lf 1026937269984608340) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 119310502125765) (lf 747672310303211528) (lf 119310502125765) (lf 119310502125765)) (lf 1720444884831944766) (lf 1117018060974129252)) (node (node (lf 6912663591) (lf 1103489669972656136) (lf 6912663591) (lf 6912663591)) (node (lf 12544200349672429617172) (lf 693635711844433940) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3375413) (lf 6845808664)))) (node (node (node (node (lf 1138821) (lf 864785690750566444) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 1130525561656688652) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 66526426882121) (lf 7305676346494193844244) (lf 66526426882121) (lf 66526426882121)) (lf 3547567)) (node (node (lf 11610988677) (lf 1026920777310191670) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 1130525563267301412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1603340847750594628) (lf 828755801064947750) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3187075)) (node (node (lf 47832447000599) (lf 9150539929242110165056) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 7231790284410349322248) (lf 14161633475) (lf 14161633475)) (lf 2040053) (lf 954868679756480523)) (node (node (lf 12819095703) (lf 125351171489878) (lf 12819095703) (lf 12819095703)) (node (lf 15772377291) (lf 7969903241739952013320) (lf 15772377291) (lf 15772377291)) (lf 3326217) (lf 900819985864507416))) (node (node (node (lf 1409359877) (lf 8412670155297269645356) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 1130493676490096662) (lf 95119165653132) (lf 95119165653132)) (node (lf 50033349713947) (lf 972858889278717972) (lf 50033349713947) (lf 50033349713947)) (lf 3244369)) (node (node (lf 1695903) (lf 9372062982216054931510) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909018) (lf 1130512369530224682) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711983305) (lf 972868784883367974) (lf 16711983305) (lf 16711983305)) (lf 9060401163)) (node (node (lf 18143619751945) (lf 954873077937373256) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369674949) (lf 6051225685288554807304) (lf 15369674949) (lf 15369674949)) (lf 17114783927) (lf 109960223178824)) (node (node (lf 11476967587) (lf 1117018059967348836) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 7969660049559096819724) (lf 14966972619) (lf 14966972619)) (lf 3490073) (lf 128649974464536))) (node (node (node (lf 13221798021) (lf 1116987273641771052) (lf 13221798021) (lf 13221798021)) (node (lf 1564847) (lf 1130494776270176282) (lf 1564847) (lf 1564847)) (node (lf 761941) (lf 7231844337501482516506) (lf 761941) (lf 761941)) (lf 3473755)) (node (node (lf 1204243) (lf 116554004594746) (lf 1204243) (lf 1204243)) (node (lf 140200551833759) (lf 138001998348358) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693613) (lf 111063023091786) (lf 7315693613) (lf 7315693613)) (lf 139646432641035)) (node (node (lf 119857371897994) (lf 9150566955237920948296) (lf 119857371897994) (lf 119857371897994)) (node (lf 1646665) (lf 828752500516749320) (lf 1646665) (lf 1646665)) (lf 2056411) (lf 6845808651)) (node (node (lf 6778298373) (lf 1103472077786349576) (lf 6778298373) (lf 6778298373)) (node (lf 14295916739) (lf 101164465651724) (lf 14295916739) (lf 14295916739)) (lf 3309863) (lf 1053952271081603096))) (node (node (node (lf 900799099506311300) (lf 8412580088802280210486) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 20669825044) (lf 1103473179177041956) (lf 20669825044) (lf 20669825044)) (node (lf 1859683) (lf 7453232293481722200100) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 12013756563) (lf 136347495743546) (lf 12013756563) (lf 12013756563)) (node (lf 106115624304824) (lf 138002265931850) (lf 106115624304824) (lf 106115624304824)) (lf 13651140118577370775602) (lf 109955995090951)) (node (node (lf 2214846487) (lf 1144030862041071700) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125705) (lf 891787497708060680) (lf 119310502125705) (lf 119310502125705)) (lf 1148555360443547838) (lf 136348770959462)) (node (node (lf 100066766635142) (lf 1130514566271811592) (lf 100066766635142) (lf 100066766635142)) (node (lf 1098997070630109332) (lf 7305631310497920057364) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3506485) (lf 1026940568519524376))))) (node (node (node (node (node (lf 155653) (lf 1117018059967332376) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 1103503963624030216) (lf 3288653833) (lf 3288653833)) (node (lf 52232775720983) (lf 828752501322055700) (lf 52232775720983) (lf 52232775720983)) (lf 3391803)) (node (node (lf 221195) (lf 8043681236124437119030) (lf 221195) (lf 221195)) (node (lf 11437512784544503578662) (lf 134702523777060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913024067) (lf 891802890870849572) (lf 6913024067) (lf 6913024067)) (lf 3391859)) (node (node (lf 5704458261) (lf 8043681241621995257920) (lf 5704458261) (lf 5704458261)) (node (lf 5033730115) (lf 5682227753418909384712) (lf 5033730115) (lf 5033730115)) (lf 2056439) (lf 119852807700491)) (node (node (lf 6375596059) (lf 8634103163766457532500) (lf 6375596059) (lf 6375596059)) (node (lf 14564270217) (lf 891813890416492552) (lf 14564270217) (lf 14564270217)) (lf 3260675) (lf 900814488306286616))) (node (node (node (lf 1335431) (lf 8043645201829859950636) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1103473178103300116) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865689) (lf 882806691967041556) (lf 66526426865689) (lf 66526426865689)) (lf 3162439)) (node (node (lf 1187975) (lf 8412697182392592056374) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 138001058676774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789637) (lf 882806693175001126) (lf 15369789637) (lf 15369789637)) (lf 3441021)) (node (node (lf 819742003734659206) (lf 1053947873035206720) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953868501719538221060) (lf 8191020976244990836744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121147495) (lf 1026926277217255488)) (node (node (lf 10625612834976808763408) (lf 139646433280086) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1654924) (lf 5903624713299868942348) (lf 1654924) (lf 1654924)) (lf 3162383) (lf 100062403674136))) (node (node (node (lf 2483200005) (lf 94564845797420) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 134702523662358) (lf 3288719403) (lf 3288719403)) (node (lf 104576584825607806998102042) (lf 7969732112650693017622) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424597)) (node (node (lf 3288473613) (lf 1026926274868150330) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 16845832240) (lf 1564735) (lf 1564735)) (node (lf 13355992207901063921738) (lf 118753162035248) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 116557292929048)) (node (node (lf 10330573011789929414664) (lf 9150539933640156676168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 6125039683181291503624) (lf 1630279) (lf 1630279)) (lf 25233924184) (lf 1117002667811340360)) (node (node (lf 15235080355) (lf 1144050653250650214) (lf 15235080355) (lf 15235080355)) (node (lf 1513254010252492816) (lf 693631313797922828) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3277083) (lf 105558888153112))) (node (node (node (lf 581639) (lf 900819985864540214) (lf 581639) (lf 581639)) (node (lf 450611) (lf 1130512368456482842) (lf 450611) (lf 450611)) (node (lf 17114587355) (lf 101165405175834) (lf 17114587355) (lf 17114587355)) (lf 3375461)) (node (node (lf 3422740499) (lf 125351037157434) (lf 3422740499) (lf 3422740499)) (node (lf 9371810785588483047582) (lf 1130514569895690302) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2089135) (lf 972885277557784644) (lf 2089135) (lf 2089135)) (lf 1026915282100977708)) (node (node (lf 6241394715) (lf 1053952271081848904) (lf 6241394715) (lf 6241394715)) (node (lf 44535120453641) (lf 7969732104954111623176) (lf 44535120453641) (lf 44535120453641)) (lf 2056381) (lf 1026940568519524363)) (node (node (lf 1026915284114751620) (lf 1130496974085505032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 7231799298206673846292) (lf 1744981) (lf 1744981)) (lf 3195179) (lf 1026937269984591896)))) (node (node (node (node (lf 286731) (lf 1144050653250650136) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1130488178260787212) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 7969732111551181389844) (lf 65426780905495) (lf 65426780905495)) (lf 3522875)) (node (node (lf 1269899) (lf 9371846809433940754486) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 1103489671851704356) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789603) (lf 891813892295540772) (lf 15369789603) (lf 15369789603)) (lf 3375481)) (node (node (lf 10000416900) (lf 9150485886046581620800) (lf 10000416900) (lf 10000416900)) (node (lf 13356277955) (lf 5534689829625983565832) (lf 13356277955) (lf 13356277955)) (lf 2056419) (lf 128651921014842)) (node (node (lf 10805829787) (lf 9150639019429028773972) (lf 10805829787) (lf 10805829787)) (node (lf 12175256455500754599946) (lf 999900281473581064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3514795) (lf 1026915279751708696))) (node (node (node (lf 1597579) (lf 8412616112101741101100) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 134702523645972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16711885013) (lf 999900282278887444) (lf 16711885013) (lf 16711885013)) (lf 3457353)) (node (node (lf 1302667) (lf 9150611981338590085174) (lf 1302667) (lf 1302667)) (node (lf 136352328261814) (lf 1130514568285077542) (lf 136352328261814) (lf 136352328261814)) (node (lf 56631493189671) (lf 972878685722574886) (lf 56631493189671) (lf 56631493189671)) (lf 3359103)) (node (node (lf 819742003734659206) (lf 981890278728876096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14295802051) (lf 675614714117668872) (lf 14295802051) (lf 14295802051)) (lf 8523800663) (lf 1053947874981527616)) (node (node (lf 1335331) (lf 9150612001129799385178) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 666609713886167052) (lf 5436465227) (lf 5436465227)) (lf 3293455) (lf 105557411708952))) (node (node (node (lf 11074084997) (lf 981879283612598316) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 1130514567211335702) (lf 4228243499) (lf 4228243499)) (node (lf 1126021967331868874) (lf 82468741185558) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359063)) (node (node (lf 5435957257) (lf 109956934729786) (lf 5435957257) (lf 5435957257)) (node (lf 69823216705591) (lf 138002265882672) (lf 69823216705591) (lf 69823216705591)) (node (lf 13355992207350703931434) (lf 891820490707484740) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 119852807421963)) (node (node (lf 3959676955) (lf 109958008586312) (lf 3959676955) (lf 3959676955)) (node (lf 98530627489893313900199942) (lf 7305631303900850290696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056315) (lf 981901273039798283)) (node (node (lf 1351717) (lf 666607519896076296) (lf 1351717) (lf 1351717)) (node (lf 184723389874192) (lf 720652911562194956) (lf 184723389874192) (lf 184723389874192)) (lf 3490077) (lf 1116998268757737496))) (node (node (node (lf 1630343) (lf 1026920777309962294) (lf 1630343) (lf 1630343)) (node (lf 3959873587) (lf 1130494776672829472) (lf 3959873587) (lf 3959873587)) (node (lf 1144036915530023070) (lf 828753601639006240) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3539301)) (node (node (lf 10134659219) (lf 1026940568519524410) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028272) (lf 1130512371275055172) (lf 175926223028272) (lf 175926223028272)) (lf 974931) (lf 900819990092513334)) (node (node (lf 1279039888104259596) (lf 9371999941716876279880) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 48933166948361) (lf 7010510420318724866056) (lf 48933166948361) (lf 48933166948361)) (lf 1720444884832141406) (lf 1144034161448697946)) (node (node (lf 1368103) (lf 138001058430984) (lf 1368103) (lf 1368103)) (node (lf 12544200349672429731860) (lf 828747003763834900) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3457325) (lf 1144030862041055256)))) (node (node (node (node (lf 548899) (lf 819749695953223724) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 137998104920076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106603593) (lf 7305658332095684329492) (lf 48934106603593) (lf 48934106603593)) (lf 3408193)) (node (node (lf 3020005381) (lf 9150539923744552026166) (lf 3020005381) (lf 3020005381)) (node (lf 105015642742935) (lf 137999715794980) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 891802891542118436) (lf 1876069) (lf 1876069)) (lf 3473785)) (node (node (lf 116558232961156) (lf 8412670166292385923136) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 666607514862911496) (lf 13624729795) (lf 13624729795)) (lf 1859763) (lf 900825487650652224)) (node (node (lf 10671579287) (lf 1053962166686400598) (lf 10671579287) (lf 10671579287)) (node (lf 15772278987) (lf 7969876220142187741192) (lf 15772278987) (lf 15772278987)) (lf 3211529) (lf 1144008871808172056))) (node (node (node (lf 7158066364012550996100) (lf 9371846803936382615596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 1130488178931875862) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794139) (lf 891794095449096212) (lf 1794139) (lf 1794139)) (lf 3342667)) (node (node (lf 1433735) (lf 1144014369366786102) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 138000118186026) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400238163494748198) (lf 7969876236634862157862) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506559)) (node (node (lf 18143619768329) (lf 1116998268758048832) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369576645) (lf 675614716265152520) (lf 15369576645) (lf 15369576645)) (lf 7986667575) (lf 1144019867529101376)) (node (node (lf 3422871587) (lf 9150639022727563657306) (lf 3422871587) (lf 3422871587)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (lf 3227927) (lf 119852807700504))) (node (node (node (lf 13221601413) (lf 8634103141776224976940) (lf 13221601413) (lf 13221601413)) (node (lf 1433771) (lf 1130525562327777302) (lf 1433771) (lf 1433771)) (node (lf 9224371956382669815962) (lf 972878684648833046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359067)) (node (node (lf 9731940489) (lf 1053952271081603130) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117047) (lf 134705073340464) (lf 140200686117047) (lf 140200686117047)) (node (lf 1126029114627145898) (lf 108863999836230) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 136348502523928)) (node (node (lf 120407194820755) (lf 8412697192288196706376) (lf 120407194820755) (lf 120407194820755)) (node (lf 109964519030918) (lf 6125057697579801018376) (lf 109964519030918) (lf 109964519030918)) (lf 1007675) (lf 1144030862041055243)) (node (node (lf 6778363941) (lf 1103466580228128776) (lf 6778363941) (lf 6778363941)) (node (lf 6107619411) (lf 828753600296828940) (lf 6107619411) (lf 6107619411)) (lf 3277089) (lf 981894675969933336))) (node (node (node (lf 79791760533807327459983364) (lf 7822284278442500816950) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 20669939748) (lf 1130507970812559392) (lf 20669939748) (lf 20669939748)) (node (lf 1818784) (lf 972878685319921696) (lf 1818784) (lf 1818784)) (lf 3359083)) (node (node (lf 10403111059) (lf 1144034160575987770) (lf 10403111059) (lf 10403111059)) (node (lf 106115691421857) (lf 138001997496390) (lf 106115691421857) (lf 106115691421857)) (lf 811091) (lf 1053942377691824182)) (node (node (lf 1279072873855746060) (lf 116555078352980) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 13490512069) (lf 7969741112153366380552) (lf 13490512069) (lf 13490512069)) (lf 17114783967) (lf 1117018059967332363)) (node (node (lf 88859811120685952352403462) (lf 1130511267736879112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311307530437) (lf 6051252713483388846100) (lf 119311307530437) (lf 119311307530437)) (lf 3391797) (lf 128649974693912)))) (node (node (node (node (lf 1204357) (lf 900814488306401324) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 1130488178797658132) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48934106505241) (lf 101165002260500) (lf 48934106505241) (lf 48934106505241)) (lf 3178821)) (node (node (lf 774698310208405636) (lf 100062403936310) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651925158) (lf 1130496976098770982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603340847750594596) (lf 101166210220070) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3219847)) (node (node (lf 84022336846697872777953286) (lf 9371900858127027437632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 7305577260705321746440) (lf 15235375299) (lf 15235375299)) (lf 2007269) (lf 105562176667712)) (node (node (lf 14966579351) (lf 1053967664244621398) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478159274122) (lf 972852292208951304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3178765) (lf 954863182198259736))) (node (node (node (lf 2483101701) (lf 9150539918246993887276) (lf 2483101701) (lf 2483101701)) (node (lf 103365704237196) (lf 1130494776001740822) (lf 103365704237196) (lf 103365704237196)) (node (lf 104576584825608357357961290) (lf 828750302432985110) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3342673)) (node (node (lf 1695919) (lf 900825483422728250) (lf 1695919) (lf 1695919)) (node (lf 11585104751532957843482) (lf 1130514568553513002) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2040009) (lf 101166478655530) (lf 2040009) (lf 2040009)) (lf 94560952975371)) (node (node (lf 48930482233365) (lf 8043735289215570313288) (lf 48930482233365) (lf 48930482233365)) (node (lf 14295801989) (lf 828747002958528520) (lf 14295801989) (lf 14295801989)) (lf 2039929) (lf 109960491614280)) (node (node (lf 12013838499) (lf 9150639028225121796196) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 8191020978444014092300) (lf 1695947) (lf 1695947)) (lf 3522841) (lf 136347495383064))) (node (node (node (lf 1105927) (lf 9150638997438796218412) (lf 1105927) (lf 1105927)) (node (lf 3288719405) (lf 1130496975293464602) (lf 3288719405) (lf 3288719405)) (node (lf 1826911) (lf 7305631313796454940698) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 1543675923) (lf 981901273039798330) (lf 1543675923) (lf 1543675923)) (node (lf 864796144030826654) (lf 138002266783818) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2089195) (lf 118759604551760) (lf 2089195) (lf 2089195)) (lf 94561892663307)) (node (node (lf 119857170497674) (lf 9371927884122838220872) (lf 119857170497674) (lf 119857170497674)) (node (lf 44535120453701) (lf 7231862342004387381256) (lf 44535120453701) (lf 44535120453701)) (lf 1007725) (lf 136348502523990)) (node (node (lf 125905692565667) (lf 738665113934135304) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916691) (lf 5903633724897170210836) (lf 14295916691) (lf 14295916691)) (lf 3375401) (lf 1117002666804314136))) (node (node (node (lf 109960357789828) (lf 8633941017687197483062) (lf 109960357789828) (lf 109960357789828)) (node (lf 1499191) (lf 1130494776941264932) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 7969741127546529169444) (lf 6913040483) (lf 6913040483)) (lf 3539307)) (node (node (lf 14161240211) (lf 1117021358502264890) (lf 14161240211) (lf 14161240211)) (node (lf 106115624304800) (lf 1130525565817438282) (lf 106115624304800) (lf 106115624304800)) (lf 2023669) (lf 109960223064122)) (node (node (lf 4228128799) (lf 8412697198885266473044) (lf 4228128799) (lf 4228128799)) (node (lf 13490512009) (lf 909801896485978120) (lf 13490512009) (lf 13490512009)) (lf 3162371) (lf 139646433280011)) (node (node (lf 100067236438150) (lf 134699301863432) (lf 100067236438150) (lf 100067236438150)) (node (lf 9002984002601856041108) (lf 720657309608706068) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522869) (lf 119853613269016))))) (node (node (node (node (node (lf 548869) (lf 1144039658134208536) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 1130525561388253192) (lf 3288637449) (lf 3288637449)) (node (lf 48934106488855) (lf 7010501419716539875348) (lf 48934106488855) (lf 48934106488855)) (lf 3440955)) (node (node (lf 352267) (lf 8412616117599299239990) (lf 352267) (lf 352267)) (node (lf 11437512784544503578646) (lf 138001058660388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6913024035) (lf 909817289648767012) (lf 6913024035) (lf 6913024035)) (lf 3424627)) (node (node (lf 5704458261) (lf 8412616123096857378880) (lf 5704458261) (lf 5704458261)) (node (lf 5570601027) (lf 5903588682303826657288) (lf 5570601027) (lf 5570601027)) (lf 2023651) (lf 119856096297018)) (node (node (lf 4228112407) (lf 9150611997831264501844) (lf 4228112407) (lf 4228112407)) (node (lf 972888033719779464) (lf 909828288926007304) (lf 972888033719779464) (lf 972888033719779464)) (lf 3318163) (lf 954857684640038936))) (node (node (node (lf 1597575) (lf 7822320301741961707564) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 1130494775867523092) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426767385) (lf 891813891221798932) (lf 66526426767385) (lf 66526426767385)) (lf 3227975)) (node (node (lf 1302673) (lf 8634058111277509328950) (lf 1302673) (lf 1302673)) (node (lf 136902151184567) (lf 1130507971215212582) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789605) (lf 891813892429758502) (lf 15369789605) (lf 15369789605)) (lf 3473789)) (node (node (lf 86871553228934) (lf 1116998268757917760) (lf 86871553228934) (lf 86871553228934)) (node (lf 11953940559313576148996) (lf 5903633718300100444168) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147479) (lf 1026926274868150283)) (node (node (lf 12953329823) (lf 1117021358502264918) (lf 12953329823) (lf 12953329823)) (node (lf 13557596300) (lf 6051198665889813790732) (lf 13557596300) (lf 13557596300)) (lf 3211535) (lf 1053942375476805656))) (node (node (node (lf 4630683653) (lf 1116987273641639980) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 138001058545686) (lf 3288719399) (lf 3288719399)) (node (lf 122610245066955) (lf 747680004737122326) (lf 122610245066955) (lf 122610245066955)) (lf 3473749)) (node (node (lf 5435957261) (lf 1116998268757737530) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244535) (lf 138001460478000) (lf 35738356244535) (lf 35738356244535)) (node (lf 13355992207901063921706) (lf 882809992917844030) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 116553869885451)) (node (node (lf 10330573015638421454856) (lf 9371900862525073948744) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 47833655337027) (lf 720650710391455752) (lf 47833655337027) (lf 47833655337027)) (lf 16712130745) (lf 1117002668079775816)) (node (node (lf 12013887651) (lf 9372063010803357253738) (lf 12013887651) (lf 12013887651)) (node (lf 1513254010252492816) (lf 828750301761896460) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3375389) (lf 981890277923356696))) (node (node (node (lf 1122439) (lf 954863182198292534) (lf 1122439) (lf 1122439)) (node (lf 483379) (lf 1130514567479771162) (lf 483379) (lf 483379)) (node (lf 14967070879) (lf 6125057710773940551712) (lf 14967070879) (lf 14967070879)) (lf 3391845)) (node (node (lf 5570224147) (lf 6845808698) (lf 5570224147) (lf 5570224147)) (node (lf 1144019320927797406) (lf 138001460625470) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 139653681889454) (lf 972886377069412422) (lf 139653681889454) (lf 139653681889454)) (lf 1026915279751708683)) (node (node (lf 1812111373) (lf 1117002666804559944) (lf 1812111373) (lf 1812111373)) (node (lf 48933166964745) (lf 6272640657369000624136) (lf 48933166964745) (lf 48933166964745)) (lf 2007229) (lf 119853613269003)) (node (node (lf 125355399856260) (lf 134699301601288) (lf 125355399856260) (lf 125355399856260)) (node (lf 51133264076869) (lf 7305586274501646270484) (lf 51133264076869) (lf 51133264076869)) (lf 3309867) (lf 116555078336536)))) (node (node (node (node (lf 548875) (lf 819749694074175532) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 1130491476795719692) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151174) (lf 747678905225494548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277119)) (node (node (lf 1400971) (lf 954863182332723254) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 1103490771363348516) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772442819) (lf 101166076264484) (lf 15772442819) (lf 15772442819)) (lf 3408249)) (node (node (lf 116558232961156) (lf 9371846814931498893376) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 5903624711100845686792) (lf 13624713411) (lf 13624713411)) (lf 2056403) (lf 128649974464523)) (node (node (lf 10805829783) (lf 9372062998708729348180) (lf 10805829783) (lf 10805829783)) (node (lf 12175328513094792527882) (lf 7969849198544423469064) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3547567) (lf 94564845453336))) (node (node (node (lf 1335443) (lf 900814490319781932) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 101165002874900) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 136903762026697) (lf 7305793440084505690132) (lf 136903762026697) (lf 136903762026697)) (lf 3162443)) (node (node (lf 1433739) (lf 9371972910223507357750) (lf 1433739) (lf 1433739)) (node (lf 16644513974) (lf 137999850012710) (lf 16644513974) (lf 16644513974)) (node (lf 65427854647335) (lf 999900283486847014) (lf 65427854647335) (lf 65427854647335)) (lf 3383707)) (node (node (lf 18143619768341) (lf 9150566950839874437184) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543875) (lf 828744803935240200) (lf 15369543875) (lf 15369543875)) (lf 8523800631) (lf 1053947873035026443)) (node (node (lf 2617548835) (lf 9371972930014716657754) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 828743704692031500) (lf 5436465223) (lf 5436465223)) (lf 3326223) (lf 109955995090968))) (node (node (node (lf 13221568645) (lf 9150566939844758159404) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 134700241387542) (lf 4228243495) (lf 4228243495)) (node (lf 1126021967331868826) (lf 972859988790083606) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3424599)) (node (node (lf 3288604689) (lf 981894675969933370) (lf 3288604689) (lf 3288604689)) (node (lf 96114251522628260181950494) (lf 16442327088) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772442827) (lf 107764488208452) (lf 15772442827) (lf 15772442827)) (lf 125353386082328)) (node (node (lf 3959644179) (lf 1053952271081717832) (lf 3959644179) (lf 3959644179)) (node (lf 98531217785703672605851654) (lf 7453205256490795139080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1040507) (lf 116555078336523)) (node (node (lf 303139) (lf 1130484879457419272) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 6272631652368769122316) (lf 1728595) (lf 1728595)) (lf 3522845) (lf 1144019866924613656))) (node (node (node (lf 1122313) (lf 1053942375476838454) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 1130496975696117792) (lf 12282388643) (lf 12282388643)) (node (lf 14967054497) (lf 7305658338692754096160) (lf 14967054497) (lf 14967054497)) (lf 3359079)) (node (node (lf 10403094675) (lf 119853613269050) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028256) (lf 134703328395332) (lf 175926223028256) (lf 175926223028256)) (lf 974899) (lf 954863185621057590)) (node (node (lf 1279072873855795220) (lf 9372062992111659581512) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 48933703852041) (lf 7231871349203642138632) (lf 48933703852041) (lf 48933703852041)) (lf 1720444884832141374) (lf 125351171489803)) (node (node (lf 3691372583) (lf 1103486371437723656) (lf 3691372583) (lf 3691372583)) (node (lf 12544182333624451366932) (lf 7231817312605183361044) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3522861) (lf 119852807929880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412535047308448284716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 1103490769752735756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426882133) (lf 747678907372978196) (lf 66526426882133) (lf 66526426882133)) (lf 3440961)) (node (node (lf 9887652990688889487364) (lf 9371900852629469298742) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802505322647) (lf 1103500666968145956) (lf 135802505322647) (lf 135802505322647)) (node (lf 59930162520101) (lf 7969885242734605287460) (lf 59930162520101) (lf 59930162520101)) (lf 3506553)) (node (node (lf 14228299908) (lf 954868680964603968) (lf 14228299908) (lf 14228299908)) (node (lf 14161600707) (lf 828743704423596040) (lf 14161600707) (lf 14161600707)) (lf 1728691) (lf 900825487919087680)) (node (node (lf 12819095707) (lf 1117012562409111638) (lf 12819095707) (lf 12819095707)) (node (lf 14698504387) (lf 891787498379329544) (lf 14698504387) (lf 14698504387)) (lf 3227913) (lf 100059450884120))) (node (node (node (lf 1089541) (lf 954857684774584364) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 1130491477466808342) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133398212635) (lf 7969885233938512265236) (lf 51133398212635) (lf 51133398212635)) (lf 3178833)) (node (node (lf 1695879) (lf 9150639002936354357302) (lf 1695879) (lf 1695879)) (node (lf 32439015923739) (lf 138001058709546) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040037) (lf 891803991053746214) (lf 2040037) (lf 2040037)) (lf 3539327)) (node (node (lf 48930482233367) (lf 9150639008433912496192) (lf 48930482233367) (lf 48930482233367)) (node (lf 13490495621) (lf 7969669054559328321544) (lf 13490495621) (lf 13490495621)) (lf 17114800375) (lf 1144019866924613643)) (node (node (lf 6644097059) (lf 9371999951612480929882) (lf 6644097059) (lf 6644097059)) (node (lf 6375989319) (lf 7453151215494289850380) (lf 6375989319) (lf 6375989319)) (lf 3277079) (lf 125351036928024))) (node (node (node (lf 11074183301) (lf 9150611975841031946284) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 1130491477735243802) (lf 12819226791) (lf 12819226791)) (node (lf 6241869909) (lf 882787995705966614) (lf 6241869909) (lf 6241869909)) (lf 3391835)) (node (node (lf 10805715085) (lf 1117002666804314170) (lf 10805715085) (lf 10805715085)) (node (lf 140200686117039) (lf 138003608223792) (lf 140200686117039) (lf 140200686117039)) (node (lf 7315742821) (lf 972886383511928902) (lf 7315742821) (lf 7315742821)) (lf 136347495104523)) (node (node (lf 86871821664394) (lf 981894676775387208) (lf 86871821664394) (lf 86871821664394)) (node (lf 113263121064070) (lf 6272631650169745866760) (lf 113263121064070) (lf 113263121064070)) (lf 2089211) (lf 119855827861590)) (node (node (lf 827429) (lf 1130488177992351752) (lf 827429) (lf 827429)) (node (lf 102157552558725185994768402) (lf 828755799320117260) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227943) (lf 1026930672914726936))) (node (node (node (lf 79174032212100) (lf 864791189785149494) (lf 79174032212100) (lf 79174032212100)) (node (lf 20669939732) (lf 1130514567882424352) (lf 20669939732) (lf 20669939732)) (node (lf 14899937440) (lf 828753601907441700) (lf 14899937440) (lf 14899937440)) (lf 3391851)) (node (node (lf 12013723795) (lf 1117018059967332410) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389089) (lf 1103500669249847366) (lf 106115691389089) (lf 106115691389089)) (lf 811059) (lf 105562176487482)) (node (node (lf 1302559) (lf 1053958868151484500) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 765686706665242632) (lf 110514274869385) (lf 110514274869385)) (lf 17114783935) (lf 128649974824971)) (node (node (lf 819750800901554310) (lf 1103490769484300296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307415701) (lf 828750302298767380) (lf 119311307415701) (lf 119311307415701)) (lf 3424565) (lf 136347495612440)))) (node (node (node (node (lf 1335429) (lf 981879282807029804) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1130491477332590612) (lf 1417261) (lf 1417261)) (node (lf 66526426882073) (lf 891794094777827348) (lf 66526426882073) (lf 66526426882073)) (lf 3195205)) (node (node (lf 385035) (lf 1053942375477067830) (lf 385035) (lf 385035)) (node (lf 9076653869361651925142) (lf 134701314867238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603336999258325028) (lf 891803990382477350) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375485)) (node (node (lf 84023517438318590189256710) (lf 981890277923536960) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 7453151213295266594824) (lf 1613893) (lf 1613893)) (lf 2007253) (lf 105558888153099)) (node (node (lf 14966841503) (lf 1117018059967332438) (lf 14966841503) (lf 14966841503)) (node (lf 13624713357) (lf 8191327221019652587528) (lf 13624713357) (lf 13624713357)) (lf 3195149) (lf 100061329932312))) (node (node (node (lf 4630585349) (lf 9371900847131911159852) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 1130496975025029142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 104576584825608357357961242) (lf 7969714098252183502870) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277139)) (node (node (lf 7600842271574581133446) (lf 954868679756480570) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104749883086422042) (lf 138000118448170) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644866248) (lf 104465953177648) (lf 16644866248) (lf 16644866248)) (lf 100064618266648)) (node (node (lf 48929945329673) (lf 8412670170690432434248) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369543813) (lf 7305604282303086018568) (lf 15369543813) (lf 15369543813)) (lf 206716307161176) (lf 1026930675263766600)) (node (node (lf 15235063971) (lf 9372063007504822370404) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 828747003226963980) (lf 14966972615) (lf 14966972615)) (lf 3162395) (lf 139646432919576))) (node (node (node (lf 73735) (lf 9371999926323713490988) (lf 73735) (lf 73735)) (node (lf 4362477613) (lf 137999044444186) (lf 4362477613) (lf 4362477613)) (node (lf 69825364451415) (lf 720660608143589402) (lf 69825364451415) (lf 69825364451415)) (lf 3539291)) (node (node (lf 1812111379) (lf 1026937269984591930) (lf 1812111379) (lf 1812111379)) (node (lf 1144019871287656622) (lf 16845832272) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925327) (lf 122058139484240) (lf 1925327) (lf 1925327)) (lf 864785690750451723)) (node (node (lf 981871590588432522) (lf 1026930673049174088) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 7305649318299359805448) (lf 48933166964805) (lf 48933166964805)) (lf 1007709) (lf 136347495612427)) (node (node (lf 125905692565637) (lf 1130493675550572552) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 6051207677487115059220) (lf 14698569923) (lf 14698569923)) (lf 3408169) (lf 1144024264971190296))) (node (node (node (lf 109960827576454) (lf 9150449851752004452406) (lf 109960827576454) (lf 109960827576454)) (node (lf 34638307680295) (lf 1103475378200330276) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181475939) (lf 828755800930730020) (lf 7181475939) (lf 7181475939)) (lf 3285391)) (node (node (lf 1220629) (lf 1144050653250650170) (lf 1220629) (lf 1220629)) (node (lf 106115624272032) (lf 134704670638160) (lf 106115624272032) (lf 106115624272032)) (lf 2007267) (lf 109960491499578)) (node (node (lf 6375612447) (lf 9150566961834990714964) (lf 6375612447) (lf 6375612447)) (node (lf 14564270277) (lf 972852292208689160) (lf 14564270277) (lf 14564270277)) (lf 3187075) (lf 1117021358502264843)) (node (node (lf 819750800901554310) (lf 137997836746760) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1098995421161226388) (lf 7969714097152671875092) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3359031) (lf 1053962166686400536))))))
set_option maxRecDepth 524288 in
private def p22202 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3c5368135147937fe02885110a0a349c1524a278206289a6d5cdab014137f655a82b5158d37ee0478de09bf3378c1784df780d607e26fac5970b4137ce15a82129be3021c1094def84be0bc20aec08d0ab605726f0c5591bc1181635186049bdb019c0258d569bd737146f4c2671a95379e2a482b29bcb18f430885a29bc71a4430b4de18382094410e4ddf8d1e37126eeca5b040a297a6edc10302161fa26ecc5411baf158c34786a30d41178e34085e282bb00740ae4d03811a340a6eac0a7016636726e8c06901da04a22c6c3d3084a115c2c64dc58a46150232bc6b10c071a8c32b45918b22180a348c6930d2116b62d680a08c871a8c3214dbf84ce09da6d4c26704e936860c68d709ad706546b54d65811a156c681c0ef02b92a1e13682cd05751ab606b8d668bb31abc3568d4c815b02b412d85d9154a08041028a8713da2ade0268dd4948f340c4eb45d984b6155c6d082e7015a35946bb8559052a139c0fc83ab078600bc2ec8d911b2a155c173829505c60ba45238061156e2b7c12280d30be1368612d85570ab2287a6c6c245048e2a7251bc06115822aec6d081891b1902b651b825b1b7635f46d480ad1b7e0a3451e8a6d14b637144f181351ba137160258dd49b7f096c2ab855905ce287e05d84e6815b096c6be85571b7e01ac1468d6305ce07dc056801f013a287a6dfca6d1b7e296a6ddc55703360a3c1734da984b6155c0cb85d905ce00bc00e828d1baa278c0f08a7d840e29f251dc0d51b51287e50f8a3b141605845064a3b82d2058c50e4a37946e096c6be8dd5003a012c0268dc50bb235cc6dd8201144604bc51d4dbb840236ea6eac0670aae156403b8dd38156139a6ddc7830ab61e2c026815114b128de12d8d7d146e08146e389d900a6015c4e48169139d28de6dd8a371ae701a40cd8d72946f35dc6dd85d91b22096c6be8db3146e091c031820513b2274c4eb8dd1026e280c2a482b305d2367e2ab85591b3e139a6e8c55b0f1605443c14dbb805e07846e34a3784b635f42ad855702ee0b9c147815b146d36be1338dba946f36bc51a8179146d373e0508d810bc937360268d2a9b97156c2ac8abd1a522aea6e4c1911afa0bdc05481aa8baf1a2c2eb4dc7840208144ef4dc5803a012402585d9143f283c50f816714ad370e0cd828f0255165e3458596825701a40954dc18ab615644fd8d2913f136fe0b08a269b7b01840508d99024536ee13a81c5057536e635786029b6f0c3c1d44db581760b9a6d9c0cf019627626d8c2751a9335242a04daf82f6060452b4dad809601e22cfc69d0b3d340627d85631a021a0a6bcc49d09f635e43324dab8b4a1a6c2ce4da98116012404e4da78b520282313c68b0c4d36960318065155535ae0468d6a9b4734a457c4da181b6038c2ec8a5c9b3f0eac2f84d9d809601da50ac163142929be0b18a6e9b2f365c0504d9b8d1616d26ccc5b50d1616a26cbc5ab1a3e04722f8c0a10b5a098c2c3c5870be136566c98a6b031228d26c9c181030a29526c8c085010e29726c7c0d3019627fa6b3c08b1acd16c634d85b09ad302846b485929b1b102c09145c58cfe17126c5c181023936260dd821c9b0f0eec23646258d3618926c2c3af00ca06146c1c0a10afe16926c0c69d0b4d35fe6b485d09acb1444282806900d60a846b24d7d8aae064417b82e29af7035403b45d9832e35522dbc5b70cfe17626bcc6af0d0535de2ac81eb811e07aa689c0911a25176e2c385da9aeb1ac433bc6a30ced35ce14781249ad7156c6b541eb84a6086a0f1c1e3003e07aa6b8c55b02b702340ad4d6f870201f26b6c08d1ad703d40af4d698d3616926b3c051013935962ab80b3016a0b9a6b1c5571ac3029c05482e680fb019c03e4d5f87ee044a6aec06b04ae06e40fc4d5b80da0c341aa4d59804200cc0f0469f8d3e158a6abc0d900ed35562ad8d53811a057a67ac3bf08d90b862918cf485bf0b8405c82de9a7f02ec17146018a3e0ccc1fc458f8b1e18020e2cd3f0c05070e0e181c50a3116361f686490a86163434b4d518a3e15a26a7c15102dd35362918d429a9709dc6a4c68f0beb1a8c2fa458b8d22162c30b82ec8aff15fc6a3c637078d351629c851b054e152a68bcd17006915c629785708b23164430982ee8bff1abc2ff4d438a9e15c22fbc5f705de162c30b4d418d5a34fe35785f29a7b09dc68cc5631a3217da143c11b050d1a1e34384fa8c8b1a4c32246558caa1abc2e345bb8b1a16ea69dc6af0ca934e6320864d8d5e1932249c4930a3134de2e58d358d2617da249c02f0062124a699c253042d34c619d83a09a5f0c9400b861d0d3615f2696c39b07410fae1e883ea9a57019c1c2807c9a5302441dc83150739349e076810c9a4b043401781e69a47155c690c2c10ad10d4e036835280f3019c06c80789a3f19fc2db4d1d8946346e2b186691a331a4c3524d17837a06fc28c4d1580da0ee41a94d1387760e72688c3c3017d343e1d683c89a1b0364685c06700ed342606c8067070201e2087c0ed021d341e28d85370a9534161e286250d3618da681c9fb0872281a680c6af0d3d33fe12a821a99fb070410b4cfb8a82127467cc68f0ccf1a8c3334cf78a1e14042b44cf58a8215bc679c68d19e31abc3564cef8a4e107c2a1415981fa0562676c5290a8533ae1ed83dd006933a60e0825103fd) (ReplayFast.packedGroup 6 0xbac4614015802a0eac56e8210802b02bc0748015158a155c12d82e701be0914075827d010a2abc14a8add14a22bd458080e303023822075c20501d1037e0748015157e023c6f080ea815f0054261808500be03a41088dfb1c0602842d3869d0bca17047058ae7002a02bc042855b056a1c1c0a9801101be084c10f8223044228cc50c8a9515ba015c055809c8987060c573421181d20054075c205155d03a65688015802a0ebc5768da2802b08445628557002a096c17380e915ba0a3456d40e981d215fc70a40e995960f0470a4015842202bc042805f098603a46fd8add1c060f0c1de83c11c3e2bc45718015157503a610884c3158a156c2ab857f1c4608442618a110422130c057808500be156c2a685570ab2092405085a70d3a17042d282b511e223d40a980eb01d223bc241852b09621a166c486708b4b084426188e30aff0f0470744c3815e021402f855b0a9a155c2ac8ac71596060c69483c115f62b3456e8ab51bfa361447888f50142130c47785a70a561a7425885c10ce2054c35180eb01d21a12108c2110aae1564709821115ba2b142ad85571c460d94042805f0afe35fc05085a50b4e1a6c34e85930b821c0c4ca82b5142308145534995815e021402f855b119e054c0028075097a28444794703810a017c6bf80a10b4e1a742e0820d015e2b142ad8dfd0e06054c06d80e31c5515fe2bf821111c7155c2ac8af9153915fe5638ab51c223832108c57f017a2b142ab83c30422387c7008d9284230ef41e1857f1bf602f41b280af158a017c2ad85570ab229b4173827d052a28dc53e8245147e265410888e2947f2b5c2058a42946f0d145608abd147e0c2451b840b0b7218ac1a64a6d86ca021402f8e27077a15fc6fd80af010a017c55c8ab5157a092470c457f878629b40c2857e94db29b41068a7d1b1a092c5504a7d810a2aca536c0bd150602c404285591c4a08740dd8e2914da091c53e4e2b824e290a714c559017a02c4562855705c60ba4712821b043e017c6cf8a6d817a29b45504a83877a38a45418e0d815e021402f8d851c1a386605083091c3138a61b2808500be389e6bf8d829c4b2ad454ec20515392bd61e08af496030f0c5804e199c32169a711c46d1c3d3886045809107492b6e1e08ada802b02842d3869d0b82179431880149c3f060c0c28ae89c3b068423a4015802a0e3270dc69d0c61368e2ad855907620eb46d14e198d3a18c41c64e17875e0f126ccc0a11b32047a70ac5570ab2384e12d84e69c1f08145554e01852a0b9a6ffc55b0ab20e76048839c9b97024c1d24dbb86d60f1256ec5570ab209642734a6f8306021456e4a1394de284a057caed015d3616124824f15412bee2ab855915f309542734aed8ab6155c5628ae1878611b256ec0e3050236f2559c05f0142169434d86371c012ab606580cd15a12a6e6dd839c950737fc55341ad8072025a057c0af035a0ef454d8a82835b02bc0d68a9b84b215fa0d6c1ad150515fe56b8205156506b60578afd160202c41e08af90afe2ba40d68ac115362b846c94a9b86ca02bc57e80cd010a017c54d824515ad2a6e1d68d828aff02bc1e08af906ca02c41d680cd010a017c0c181ad158209346c141ad8ab2378410e8a9b156502be0d68259048602f405784390ab615645268d29073a0c3c2bf8a91955e0814568457f830a021402f80cd076236140508aed0b4a0dac2bf4a4d949a2b320d6c5570ab206b42734a4d840a2ab20d6c1ad152210e40c28085158a155c1d583c1077a2bc45728add15f60b9c52680cd04fa038c2058dbd048a2b32548c4390aae1564273855901620ef45488abc835b155c2ac8e0f1b96093421c818502a2021402f85570ab22bec06683b10142169c34e85e509ce02c405b81ac9037088c40d4e0f877a139a0d6c0ab035a383c10941ad835a06cc0fc8aac9c1f087c1d2809d00aa0e826e5c4391c2638447078dca9c27156455e808f152337845484dbb804e02fa056c22101592b866dd8ae095bb2b9412d8dbb15b93846047855904aa0874019855b077a0e72707c4390ab615647068091077a0e740198e0f1b0a2afc12a821c9b0b021406683651b09383e2ac82430492087455a4e0d8ab22af40478de104aa2a4610e8aad0376080c5484e0b9bf62afa2d7c5af0141293652a8439149929c602f8135023d07de13e81f6942b165c31d438b942a29c200ac24d056a004c00a815307160852704c40b1b79381e2d280a090370bac15a881a9c0735fc1248ab89b47368c57e4a9b8376080c54d4a6d840629b2700c365078937fe1028ac69b131a8c342c68509f5360622f88c09aff09341228ac6958b02ec05c8a838aae1564273460f8cfe183a515c0a11afe0692508ca11040a28ac5624661802e02846c085808bcf19842f34a6d8ab22a0c55a808f1b1128ae50882050a7a15945368a71027604d45158a4314b6381a6e4c0ed1ae504a603481289ae701a40ce812694db08145368ac705ee0aca536ca6d020628aa536c2c50a22141415782a5147b01a40768e028c431a2c3104a2783c6079c0dd823c9423289c5528a1114b628f409a8dc914d9296e0768d72942337fc5088a271aca296c552853d1c0203b4702816314d9381e17e82b29c0b01a4701c18f024d18ae308862a9c03144428282a5055d37fe5138aa50a7a0acc1578dff05ee)) (q (ReplayFast.packedGroup 6 0xa8a352c0871be51a8e0668dba8d3b0ec41e5469b849e29ba170c54f05c11a4e02b8d2481d305ec074468b82f629c20d6c08303591a262aa8dae8d0f15545434681802a291a2b8c54f0ae101d602f8074899b154426644c98aa21322265c5510995131e2a884c6898b154426244458aa61112220c553088110f62a9843c812f020c04b4153810a054a1a7c065069d0e3e044838e869b01941a6435180ca0d420fac06303e9048e0308122823f018408f412180c2048208ec06102390e36044838c872302241c8456d8a9e15b215cc5550571110e2a98442887f154c21f42bf8aaa0afa15ec55505790aee2aa82ba8adf153c2b745738a9e15ca33fc0691b3919ee34986868c9f1a4c32745e18d261782334c6930cd1198e35186888bd31a8c2f445c98d4617222c1c68b0b0518be34d8e068afb1a6c2be461b8d3618ba30cc61b0c31183630d860c8bfb186c2fe45ef8c3617ba2e7c61b0b9d16f630d85bc8cbb198c32e46498cc619222e6c6630b9919d6340867a8ce71a04339462d8d0218b2335c6810cd5162635785888cdf1abc33a46538d5e19ba308c6110ca518f6308863c8c47184431143d78cfe0f5a2eac67f0ba9160634e85808c3f1a7430f45638d56158a350c6a90ac51a2635085628d071a9c2b1463f8d4a158a27dc68909f5162634184fa87af18fc1eb40178b12005a2c2c585002d160e2c180168b03160400b457d8afa005a501c0e300c2362a4ffc08f1a6507fe03581fe83f701ac0fd41fd80d607f210ec08f0439085e04782168433023c10c421b811e086a4fdc08f19f915ee2ab857a87f7147c1fd444f8ab6113a26ac55909a911462ad845088a7156c229444d8ab61132096c069025901fe033807e813b022c04e412780d2049a255c51d0955100628f840087fb147c1fe43f98a3e0fe21ffc51f07fd01ee033807a8a97146c2a54159811a05620abc08d02ad11562ad845486ab01b41aa435780da0d5a4fcc0151b8127d618a8d1493e3013c68449ed80d633a24f4c015140d279600a8a0293c700544ff49df802a27ea4ecc01513f1275e00a89f493a700544f449cf802a27924e4c01513c5265600a89de91df00544ec48e3802a274a464c015139d1c0e00a89d68c6b00544f84631891e00d22f6c6810bd916fe16082388b4f063c09540df80d2063c06f4359832606aa131c2eb04c5084e31b83c883f301b41ac41f7832611b20aec6110c6901de34d85be806f05740508077006d057601b8da1006e00540fc8037002a07dc0ae8dfb0afe00dc03b80891ad600544f48db313a62764030818705d635944e7812f1ae2066450383b5145507e603b89f083ef01dc4fd415d806e35ac2888505054a159417e82a880ef05740338077014e35c2074c0dd025e0472050c01513d900de10980a114ce23245328065076607dc52f8a6314c200544eb80d91bf629741268d9100d616a403b8a59003a00dc024822101d2283451a80c5030e07e20fbcdfb14c6295c0be8a5d049a297c06782eb04b200544eb8ab714be2324532806504b237ec52e8d9114b208846cf4125832611c2074c06b031e0a4409240a18142084c057801f1bf60e9406b808b0aca02bc0dc8239013902be12c8df6814302bc57282131bf636440748a7502f22b1c0678dfb0afe232457180650142169c34e863106122b741e18ae908720e32057c56505fa084c6fd80af159a29dc55e82eb056a07dc38145a58372079a1c5c0a7015611b2057c2130aca0bf40578dfb00d62b7405583c3071601242d240af9bf607dc05745a58b4a01ea10acdcf042923261e08adc8bcb023c67f4213842600542f289d68427084c4648aa7158e00544f885a904022a2a464caed08e9206e033804d00f510de21d84371a011c1e06b81aa842715942ac8213011e095410d821d03760904012801f103635ec12a8559011e08740dd8706903700546bd89e88e0f00546e389e28427155c2ac82130b8302e450f4213802a084c4fd85c1157a0ad456685650ab6155c17e8a7705d62b84381c55b1186155c4648d8115f916ae2d580a08717159411e8a13056a0e2c381843914f2206c50d47038ab6230c40f82eb0446283a057c0150ab627944f489d9148e0ad40574213842617962da83a48b830e940248d0c8b6b01240338d7a8b53013468642139b0a060c042801513c627fc4f289e900c6034c1d682b5036602842d3869d0bca084c10f8223044227244ef808b00a616a406b809c8b53156c2ab8ae108e916961c183a08987009400f807683f336ac04b40df824a00746ab40b1802a276406889fe8103013c0404015958a35c405880df158a155c12b82e7051a005453041f787862b72074c3ab15b902c600a80b1052a298a058c0b101d2057e1de8adc81d302c400a8ac5077a37fc0188d551bb902c60588add01bf0a5400a8ddc81630054562805f0ab6156405880b7017a0eac1e183c1155a03a42618d6b02be00bc06d80ef043a15fc06f8acb15e2292c5188089026202842d4868b0b6a081408e81f71555037e05e80b10ab62b14261815f005e02dc0fc80de8aff35fc7018ab481bf2a4452683ab1b0a00541e180e9155a037a261c015078603a455683c10756297c5338a6914ca092406f4295958a35c2108c0871b7903ae312859281d3061c0c58a551ad629aa06fc089156500565568014815f) (q (ReplayFast.packedGroup 6 0x2dc464fcc79040e327a722c20104062dfa721cdc704e92f860358019004a079c36781d718f91b46035806900ce1b44595813f17c11b460358067027204cc58946bf8da21afa720cb8b026e2cba71fc12f165d16de2db813502762f8a2dbcbf7026230f2091c1f50b6e048a71ec0230032044a71dc55b0ad138e630c86b68da307cc3684c0d82063032372c1d303ae1b9271bc02b1b7d38d636886c106961b22719c06b00ce2dac64e820718ed38c6102820319051d0637681f30e8138be00c802503cd38b61c2807e800f16643148365069a001c03a41cb8a26145c0e54e2b86060d7c1a64e1f8092387a6b7c04f1add38a60108027005a00cc67583fc822b03cc1ec81149c4f10e40a94e2581ae0272711c31d0a31387e06a807a9c2b0d0402b84aa9c1f06a423a4e0d82960e242284e0b953a0e92704c66f0be5381e081810b0fc9303608586c497bf3024606840717bd195632a81708cb7012c03e43ef8646196c1f784f509f212846e382768cb7191c325866b0bfa196a701c4f704f1364e23f849a89db13b42778d929c0314ec16a857a9bfb0b2c1774dfb88b637d60828d3897af08a45eb4df383aa128a330c3090cc12fb65fb8bed02c62eba6f0c2771bbb17f434c85429bab10ac1fc4dcf893a371e33585f89b1b0b046c64dc184ca040c13b4dbb84ca09da6dbcd351b512b7656e85629b5f0be42b44d199a3236a26d5c51d0ad1368e34785f51b51368623f849c9b3f0244046846508a136761e983ec9b3314d41434d3987a210641f6441188b614d408d8419020a104469c83ec9b270fb411fc277005717f4325401b8582022c00d808f0056348c548823e9b231a0c335849a9b1b022c047823c8b1f163c34c4d8b84ce34f26c2c03900ea37d40d64bc582d205845e24d8184a2103e0e08df6839313ac27a840e838f071c0e485189aff021c12285ac9af706e46fb4d7980c606bc2be4d7181120ed43174d65819603346444d578a5615ba699c191017d349e614836b184934961e083569a2b06ec10b45d98bb21a3267cccf90a81344623f84a081d703ac1a64d09977604e45d046578cae10fa680c2a90a952bf621c838c95db015c0894ae781ba038c5d14acb80c236623bec4a903cd1de602d80348edf0b0404c823c8ecf065407a812c8c2f34d430b446188c215b23adc2cd19da33cc6a1474f88fa1272395c6530cc9045e23e8d788223045c00e811083db1cac0f685cd010602140b881a108f207b42e68083010a05cc57e8779085a042c3a7472b8c161caa3a1c333080107b657e877908b611643a78767085a0f6430081ec8e170f6430046f187b20fe2369c42d19fd07b60f680ff0e56181c573870a8d6b19a433c465b84f213dc250464f8106021c55b41ed8e8607b43a7845b010a020c565872a8bc3068423c41ed99fe1d9c32d877d07f60f3c576875b0cb21974296845f0bc2193c35a8d010822350c08c85170a122bf43bc82c50da6046c37882a503da01cc10481d7096e1dba680c41d0da533fe1ec83fa95fb2bf4347865b1b8a1df255cc4d715712bb632d877d010a02241e783d915da1d9a67ec45f08890af616482bc99d315642b44b0187b20cec1ff4afd8c0a1caa57dc33b09552bd6226845308ce2bc6077815695db111422f875a95d3181c573cd351b7d2b9627c827695c7104c2384add8b9e05ca56dc09907492b5e1cd844c8d4317343504ad18a46150a55fc61f0c711dde1ec844c8e5702140438abe8cb713743bb872b0cb619d432f860d010a022404384cd09ee0afc3854acd832e055a555c45715552ab627280be8e572b34395874f08b60214041847508e206842098171155a172c2bd86910a7614dc3788ced0ef12ab6162872b0e9e116c0428083010e05c42e3870b1b720af2395cacd0aae147c556857b058a15a423a847103420bd4209842d0e561d6c3bc85270a862ace6f182ee955b2b445568acd0a6e1de429080850106158423a84710342104c559817095a32b3429b87790a4219e434884710826150a566c0850112117423287670eb60f542224acb8c161734563c10b02e52b066dc85c6957f1c2c55ec267057d2aee0dd82189573022404384ca956f07541164ab59bae150a559c5cb155f1a442a14aad8112021c26e8aac899711fc2654aad89921dda555c3d308852a9e04580d7017d2a8600e81e08d0b1a1425942cf856a0b3a54ecdb707392a5602b81e6952314740f340eb81d601d2545c08d08d2119405f8a878046354a541c19501ea055a224c44902b129f60c38281023929e60778a77831a055a07ec15702b603f42264a75809a0e1403d4a718336049a318c4910c6129be01881f886330c6418b8518842b021c12682b5042929b60288d2694d70ec43174a699a3209e2532c069033602fa531c02f021929861b78a5f80ea29662cd863d0795295e05c81aa948f067c5234a5586060d32528c4df017d2936188834294970efc0fc4a4784b63442521c3bf06ad28fe24584d4946f0c3451ac3bf06a528ce13382b8946318f41e64a2b8066079a50fcd1f0b09286e11b85689433146c2b44a1384b60b72508c30d03f1283e1868352941b16242f94a07809a342a189c05301ae08dc04e431186260c4428c4a03830a18ba357c19103551aae0258d0a8d5303b46ea81268d4f03b409342a3826a280a14dc29b0a16) (ReplayFast.packedGroup 6 0x23bc5a380d3079215a431c8e2f035d009e6e580e906b6176c01380e50d760d940498475150e0dc2013c027016e37fc566427d82f60374035806700ba0d246cb81a504fa0ba41758b2116d91d76068817b075e0d246cb81a505020bb22c0cbcb168506c62258d52835f01ac033805d1c3616041c784c10eba06bc0d981b116a906be035806716ce06bc5ab475d816a009411a82188bab078425545d39be2179c6bf43498ba617446cd862f0692047a0f7c6bb03de0d941b38cc500d6081465d41ef81ca07bc35d81331cd90dc60338b0483df11e40f786bb01ca019c5ce835d075e2e542ea83710ec21d7406e806700ba365c041808916160e7c5cd476180ce034c5bf475d80ce060458c8b4086e3019c35d8b9d01d2039406e81ef075e0dc40358b75016a02cc13e828105ba2e3a2eac06b00ce2dd41238b7e86e301ac0338b7500ba0bdc5bf8b8f048e034c14081870d72365a172c5090a2e0a920f7c0e501d2019c0978b53140227946d7806701ca04bc58d8b5281d303a408180e481d3019c50b8069165e1aec1b880e9142e019c3b0846f171903a650b806717121aec1d780e500d22cbc06e806b16d602d405980a500ba2d2435c817b01a21d746cd8a7d01d2047c5c0827d08162e340f785ab0baa0694174816105ca2a2c59e41ef80ce01ac0f78b6a8ebb019c0348b2f02f601ac5b5805d0046369c12781610eba2e0250bc6bb06ca01b40358e5d1956080c5e58c8e8efb06243b9c40b023d1aee03686bb0ee61df47258cd48efb01b43b986bb00d6329c00c802504061df464647738d76285c5e58772942f1aec0368a1715d6019c4ec8acc942f01b450b8c710d76285c036806b040a31ba50bc0e502d22cc4036806713b22cd450b8568966b2cc435d8b3500da019c4ec839f15d615a259ac06d00ce27641ad83a10bb615a2598c6bb01ca01b4052801916322f0c04e82370ee52c8605a80b305b91dce3b9806d1c8e2c7e1018c84963b0be458dc0b3014a06aa58cc0b30046055a566c0b3014a2c642b446bb80ce01b45c280b3014a1aec5668b1985f206aa35dc06700da039435d8b4c959b019c03689f713b215a235dc0b300da019c01181610d751a0628983fe856301b40338b4b16a20d745a640e581ca0ac43404213848e084a340ce550d011d765668b3c8497091c125475780d2019c598835d16691a060338b1b164116f622e80b7016601a403380270046156c4718dff1aaa102c34087568497092c5bb40e58b7a0dac072806d1caa30d2316c229012d16f607282b100da395461743518d2a1512072c07301ca0ac41b0835106e3102c364435180d239545f242b19632008c00c8d5f01ca0d4458c8c3105622c74205831f082615242de83710c5a1a542a2875c8b7b0ac42de8c20963b01a45f445bd80d6081460b42b186a20d946188067163203940348b0d08160edc03382b10a9201a4586818900ba16f458780d1079218dc6b8862f163e020c1cf8b028b7b104c0d086c90eba05242de86990a890d46072806d06a230d40368067163a307c0348be703120ec4066805d1866084a60fc06b00da30541238c1e986701b40418089176a0e7c619435186a22c6261cc5fd04f530de58b8c2706ca30a2618cb1918620d446144c319862019c58c836506a22c5a618cb1900da0d446134bfb9a96150259fc0b7016a009c6ff8d7d006d2c6672a806d16322cfc61b836f18692cfe1b3836518752c66036806716322c723b0c06d0ec22cfc1b38bf186ca337259fccd7164b0dbc66a4aeb95e60dac57549cd89b6076413d84a39b8e128a3b9c2051c8d1d860368067170a2e2c1b18b888d77055c59f464d80d6019c123824516cd176e01380190a3e14741a142138c5e084a056c0ad139d12be22b8d9c81cb395407244ad9bba36fa1a8c3f71c790726277827681cb03940368067163a30d41b7836b16360d6c033806d163a01a45f38c39186e11bc5fd8135184e15240358c150daa10cc19d86c90d9e149c29f868f0d1a199c32681c90406127a0dbcbf117f6058c5da40e581ca0d841b28c311cbe2f2c60540e580ce2c94033806b162601a45868b1700ba39ac587817b1cde2c8c5908b1b075e0d74068854901ca0d2c204840d036e0ac40da808301122c0c1cf8b1e8563019c0358b13048e2c520dac17b0b5616b42ea85db036906de0338b23162e15244e6806b162606bc0db80e71622199434684a9093e14fc3b941b582f607d413e811b05620ba40d240e7836e06d42c440e580ce27340358b1300d22c3402e86bb0eba1d8412782811b4e36f4313801301ca039c1a884af095a39c23b0c0670ec139c629f85890d1939be09b8e6d880e1b22735c46f16332c8c1b18b208ec32c6417085790ec139a631486271a3e369c005811e9ccf17e42f182089ccb11fc26b849c9cc711f424d4a9589522a52730c5f504f5397e0358203182d397666a8c5d86c2333a5e5c4a91c5d2f0e5e18c5d02ce2f2a5e1c16902c22f0a72dc5230ad92a1e2258a869cb30b246a64e5786120e32543c0b3150d395601180190219394e3478e518bea09d26f4c1d71b512ce66f48544960b2c14583816716712c160b481611609393e7258b849c9b17dc6df4df389b637ca58dc06d16360d941b58c2e963701b40338b1d06ba2c6a725c36506d63332724c4071881391e036806b00ce)))) (q (q (ReplayFast.packedGroup 6 0x131a739ce7309393ae619983a09d6f0cb41ff4eb589f210fa758c0ff1d613ace0688d828bb3148c2ec435186a212724eec31f1c862772758c31f08013abe26d84d710b93ab606983c686a319ac1a84eab8366174e12285d29b9714a46e54ea985de378c6774ea79d2e17ca32bc52d07aa117c32b8d429b4316243328da09537024454d467b84ca14d433d4ea588fe131a5abc1d916ae08b2751c1d71d45346e2a88d1a8bdf17bc3364ea39986371c6d04ea19c86368274fc61704ed3a761e18acc993f0ef464f839c847f041c11f4e9b80a2044a679c54319e615ba74cc0f902513a5e69d843e9d2b14ac4a64e93805e00cc1f14d05820e3412748c6950ce612ca6cec4251b3915f62be861d064d3a3e22e857a9d1b041c3ee4e8b84ca14a414242ed84be0bb2744c0270d813a1e29185290a4a22d2742c12705353a0e294852710ed3a062a98551136939fe209840097cb0f3c27c8be49cfb074c13a45db88be176a73dc45f1cb52f965f283fe985f0f546174b5796ae17aa73cc1d91a3939de081827a9ceb3714728ccfb0d1e13dc7284e7389de390a737cb510a891e466e08790989b31342e54e6d83ae330a735c42d08e1397e1ea843c9c0734d47014e5d87aa268a729c0730291388e2918527133138462928527134919a605d8e22894334d433482791c221282723c0ff1b7538f635683a89c6b024c1d44e2780a20ea2711c0ab169d384618f80ff07fd37e61ec805b00ae0ffa6a7c4d71a9d162e2c585409aeb13146ba8e5a99f3135c67c8d929be30f544bc4def89b6198a6efc3d1132d346e68d8d929baf1ac46eb4d4f88fe353a6eec5251569375e295856c9b9709947384d9d820e13b261ac1d91869366e11f83f29b1710cc2384d7f9a6a35f60e98cc29adb0d2c20d8d6c9af3352c2fc4d6d8a861a5433984b09abf099429985889697120c5a54d119a2219b26a7c1d70939352e33585d0960f135c5834d419b8e09ea688c6191bdd33b60ec8c31986233b2682c23f1be933f60eb827a998b14942a04cc384ca09d264fc31b1c4530e661c8562990f076413d45d5806600842ea4c71890613122eac31d061e1752637c10b09d92da628e8d2089db13b45b44c5783ae1d3a626c1d716ad312e29d857a95cb2b941f84c3b83ae30d62a8847f09ae30ce68d849c986309947294c1f814e307a617c45f0879308611983a8983f354c055803107392f9e0d18be697d30b0450c4745804e1d1238ac0270e292f9e1658ab297cb03fc13b4bcb9bf2150a265c4d709952e6e29782cb0add2e3e018802102252d862a884830a4a36245b04b1d8aaa362a359cb1d0d652df620b8421129d28361328a0d1b752dde6a0856e96db06546b64b698a861a3c2fa8643157d2d9e2a78b0a96c31a3c2a041c98cc618fc3478d35039215025acc54916912d5e69a827a96ab17cc13a4b519cc21a3a5a7c1ab08e916360698d82820b04142c64b4d8042079a0e2cabd038a36a22ecc5d90a852d2e1a584b0899b120c2664b41859223da59fc43108e12cd625b843296630cdc1d44b218bfa09da559cab319d92c7e0ef84aa963b1a446e24b19831a02fa585c6631bbd2c261648688960f153c331868f15a12c161f98aeb805609ea39cc0270e7109460e0825104392b7605480a7043a00bc0ab4acd8a6e15ea55fcae507d92a2e0858adc950f375c2a2475b8a5e1d6a10ac1830429001e066800694cf036403f42cf849a0b3a316c3c114dd0106020862c94bb0614713441187a2104250bc3d519f91a9612686a48d3b034434e42b1875a0ac24fdc1990361277626b8d108ec30b2c2b841ad818606b22dec0850112299c0438e1114b902de059806700da27642ad80b70aae16f423689e888930664224475d84a227ea3abc085010e2af235dc3c304aa02fa35cc6b916c2081464346b98402080c5be464d885611c22f1c42d0a95176e296856c8ba3075426d874e8b0300bc00e81e6881b09640fe43718a2e0a820f2c1bb03c90d261ec844e868f11646a742b1860a0e3213ecc9f040a2c7a109c18f0e0d07be02a809c835f0da406383af060606bc6828e2a836b18ec1e241af86d2010c0638419064a2afc1e241a59a4206aa073c07f00fa02ac072c02106a5009e01380e700d2019c35d80e5034a2f2c59441a580d2009c03380e7165a01ac074c2011655039e01386bb00d20d94626802700d21aec1b2806b040a312a072c0690eae0d841b28c56804f1aec072836106ca009c0358cb3040a330a072c02703de039407480e7025e15240d7835b0866147c56682b0804f009c07480e5034a039c1ad85db026206bc2b48067163a2d420d7c067167e23ba0d2c0e5025e039e35d835b1c6901762b68cf30a85009e072802702d2017205ac33b086501760728027025e07bc07485490daa1ae4068817b0d760ebc1b2841301ba0174364834b068e1034204853f0d2a1a3434c85e30c3206bc0738045016a06d46bc875d0ba2093c17681a4836b01ac0338b68816b0d6c09785db016a01ac033802504022724584827d0ad2193411a821681cf01ac033805d16aa27740738b59048e06d20d7c6b900ba073410582130411009e01386bb06b607bc07480e5035e176c59f8acc835f0d9403381af008a16020d7c06706ca2c1c1cf8b4f06120d6c2ed8549075e03740d782eb9a6210ca0d7c08900ce) (q (ReplayFast.packedGroup 6 0x1d8274fc131184536de1338e9e8cc3068c0818bf48bd70ecc330422b89b208ac6db85ea97870f5421f41b7978606da733ce6704f12d460eb8b511b891a0619d86809d47135c7514b21818a33e433684ef16413d3601883df1e43114c790844c9e9715847974f498726118c2264b1f811e024451f427786822c7a135c48d03ba2bea080c26b020209da57bc10b0f392b3e1b28af6819703340658ace9a9314a46a48cc29457016c51583429e8f13dc13a4f458c4a1942728c4db1ca12bbe1b6836f15dd3d0e04c82409e83189430e4ef3830e3bca79fc0cd000d346e26b8d1a9e7b042c4c54f3b884a1fc279cc10b0fc13a960238ea49e6f099c15fc20f057d3cd60eb8edc9e67116c69e444785b6049a18dc31b088e0e72776c29d0542066c77681269ca307647284f3196c60d9c64a4f2f83ae3942796c33b07f1163e1668529155e163c6e24aaf83e62aba599c05f166539d61348276815b159411c80ac966701840328b329c83148c26d8e749c73147c71d4c5b9bfe0c3c01b4c558a4633e25dfcc5b18aa2efa6fec0ef01e6113a62dc169177d316612a821c97f30b5c2bd4bef9c7237f25e4c45b0cc52f065e0816702c22f225e0cbc102d2316a5e3cbef02c62fe25dfcbc702c22efa62ac16718b1205e0eb81d3102d00f601e8074989f39040a0813518a92dfe5bf8141026a313a5bfcb7f16593116796814118892dfe09b8b7e9e5b2d9409b8b2881c7038c08f4f2b81e204324ffc1c713fd3ca614a87029e4f101c2144f25807201d2791c26d05753c860cc81569e3f0674095404b8096044a78ec3b9062a07e278dc3630789287e030806305110a16144828500c2287a78cc39b08a539ce232844e916311644584e519ca213ac7394e519ca2150278bc10b09db116c2764ec9875a0f1a0f4c05b03d10a161428289030e047a41bc8371d913c562ac8a18914f11fc3358675114e1272789c2c105f93c460c6815700462a9a715c3b71c553c3e06c84789e1b0ecc184834c9e1703d44fd4ea586060d7c747c3e90649311609a8c449cd30b147474d978a4e12b2386c5550aa21c326c9c10b1b7532f613382ba955f09b414245898aaa099c2c448a79126073410682388d031a0425542cf83060b3a262c4d70989224e26b8ea490df155c6d540c589ae364a020c0c500811a2e2a78cbc886f154c21b465980c2365a075c0611cd1001e1b5803f00e9001609a800706ca347c3458013000a03aa082c1051e06229c44988b710de11d423c889f08ba104c55784590cb20f544584aaf8a4e2aba449c10508ea3c2c2168893113e1e9c23288a708ae21bc11fcdf504ce08fa785c10508f134de12d8acc9a03012c03d48b182a210fa37ac10b1b7d1bce235847488d30d1c69b8dbe820b3c2c37a86f308d2224c786846508d611bc453889f155a22c40d485310f4e041468088b69e1b3c2c37a86f30af6138c12d81911e1a0b72234cf0b03421bd4379889f08d215ec27182c51e1a21f43d38471085a3aa445b4f0d83520b5a234c46508d211ac37984e5154e3afa785c8b10a6e22dc4378f0b1b7e17f434c8cc49e17040c3d34f0984ce37860818de0955b138c5564f078aae15a216bc2d905ae02fa782c1a905f93c0e23284749d3f3a7c76f4f0198562e2c0988c549dff022c04883a69dfb27d41d04efb8872395a2fbc267059217da768c9ab12de10544c74e3f85921e5a49cc19f05c522ee45d893896ef0b245bb8da88457083c1154e099da2105c21089028b6f16dc5a48e3f162d131e1078ef11c12131a77bc2671ded3be61a589aa997b154c2aa88f498ff0cc41ed83fe97af32f45eb8c7e97ff02445ff4ef785920aea056c9d3006e02b44ca4ef5809e01f261fc1971aa52a860178aa097ff0c3c01a4beb987e2ffc591813517d53bce06e811e987f094c59b813b187d094e097813116a507ae129821c815b15640f580ac9bff37fc01b4a71854229c414e45f78bee09d2774c2571bed22ee47f82c711753b7e16482ee9be3122c26a81bb1dd1377e6f88ddf12fd21fe76f887e9d870b244324b7996f23b0a778c1d31b513bbe48d82c911c13bb61508eeb81f21462774c4d509c2085a773c26f1dd1374e0548dd296f33b9c5bc4ee984e200d2679c52319e50176291805c90ff231c166887e9dcf081c1008b6a9dcb11743594ee385920b2c4344e31858e1efa5bccc9d1c622de2770c05902253b7e16582c910e103c607880f30a313b766d18dc49db7064c5534e5b83660852708cdc51c211ace3598e5a90832104415841d0f153b66401842312b93b5e76c8ed7084610543e24ed99222240420e87c29d9b3b3420b84250fdd3b5e3e0841912050f9e2918cf907ce2d9a769ced3082e10943fa4ecd8fc6107c4b84ecb9d9a3b2c211841912a13afe75f83a4935325b420d89a89dab108421387e0906f20dc20b84250f1120de41b841f0f0d3b4e4bb841f0fd12df65be8943083625da768c90108362442767c3231a3509ce13983f09d9b25e43f5841d12893b2e3ee84150fed3b2641e884708321e4a251c4a304e939d60ec8e749d8f37b41c34ec583b2216a262c47f09892a6e1de8a9a9d872d6c63b820519053b061e983d1123d3a5e08383ee8d3f3a5c34f422f8bde08ba75fc3bb1539368623f81d904ca368275ec43108f1387622e8e1c9be30f4c6f84ebb8906) (ReplayFast.packedGroup 6 0x15e41c54123840a2c0a07bc0ab06a500a60038ba100c205dc0188a6f07560efc1dc8bbd176e2ee40c48089023a16bc31e835506b63b22003c00704b22ea400e80a9175a0814775400783fe06545d48031000e2ed41a9837d0d35001e01880f501ee03e40ff80290046001c05f8a0b141206545d482a30182048c5d88063174602140bb82150a3209fc2bc8bbd030a16bc0ae8efb176e0a0e267865884ff001c173828f175d08562bb829705cd07fe0ca8ba900c603d45d1808502ee0eac0fa83c1176a0f0c1de8bbd176e07c60c284391c31048e0ca8ba900c603d45d1808502ee036c017818303ea07fc2e2812307560f041e183bd0b5e2ed45de8bb702ba10e452e8309056a07c41c8412383fe17140fa80f51746060c0ca8ba901b600c401782a3098608545db85d7043a344c5d584350245085601884c31eb62ed40fa80f5174602140bb8183032a2ea403180f701f20a8c2d7815d0b5a179c0ff860f0b8a036c0178a0b14120c24268821d09ce2eac2b5857503660ad416786a50a3208540a9828304fe11ec26c843689a3018c0038a0b141213041c884350d3a146426885aa8d3b15d423644c383ea03d45d1808502ee060c0ca8ba900c600c407c82a30b5e05740ff85c501b600bc5de869d176e10e452e82b51756087426083910612130a34ecba30bae1966227839c8baf018c26084d30b57396c5d544c39eb62ed2151cf5b16822ed20ffc1f501ea2e8c0c181951752018c04281770b5630f45dc41f5823a2ee20f8c4c1043a2eaa0cacb95005e07fa0bbc2431c6204860178df6823f05fc5f640eb800e049a04fc0c9028201d2008cdcd174e08045d4807f00fa02a45df400d81d60d32005c315061a0e8a003c1f11606001c1ad8121176a02ec0538f62800f2ee408e8121176a130c5d4800b07620eb45de8bb7033a067c0cc8193062a2e845d88ba3174a0a040068b03026a0a8c68f85990c2e001c5d9400d9772002c1d68bb702422ed40068bbb06f627d2006c4c317522ee400583b1177a067c5d8819d1742064c5d2819915ce047409b8a7d146216e2005cbb902ee3d9c5d281f11606002c5d8819b032e067c5d08ae7177a00340088bbb080a047c34e85b8802307c43b9400d82422ed42618ba9014e04dc5dd837b103633945d3400b9772047400581f1160600347b38ba509862ea40318177049e00445d0819d17da2ef2008c4c31752018c5dc811d001a05dc1278da70bae04845da828103ea00447b28659026e2eea006cbb9023a04845da84c3175202ec0448085013e2edc5d18315032a065c0cc8ba117622ef4006840506a60dec5dd469d8c7a1a720f8c4c303e22ea27b3c4c3175234262d4869b960607c61028bac823b03340688f66801704845da800b16060df40908bb501760d5a005c121176a2ee42618ba900c605dc08e800b13ea2edc0448d82823b130c0f88ba8801704845da80bb0d36002c5088bb2801734245dc84c31752018c0bb80070b2607cc2d8862f010a002c5d1811d032a2e8234dc12106f22ed2090cbb909862ea4031817702422e840cd8195033a063c5d88ba3177a2e94127808501a21a6c581836517d91a6e34d8f6a9c5b0d7452a469b977204845d08195174602140bb84c31752018c0c78ba501a2066c5d8824f033a2ef41ad8bec82432ee41d784c3175205dc0908bbb0d362e940688e2d08162ef40cf819917622e8c573824f0502021432c81350ee71dcc5814e319752091c5d64e2d97721a6c5d283af01a20014581812117761dce0538e2c8d372ee41d784c3175216a40c6819303222c0c5d18bbd17620334205869a82432ee41d784c31752101c0908ba50b5206340c88b0317462ec4066869a82432ee40688e31026e130c5d481210ee63da27b5c0a700fd071e0e3821c9ed30a045d84f67974a16a4581477382ee066c0cb819f17422b9c3b98bbc9ecb02ec053837b1ec7039403d44c39ec6029c05c84c31bed3d8e05c8b031af62e9c1038bac9a132eec6848141031e2e9218bc31707fd3bae6858b029c632bfc31e85b89b7b0eb4182838e977f007c6fb45a9977e2ea42d48ce584022eb22d4c5a9174d048e15a8152801b061c0308281001a369c6de85d7002207d2006c00b001a048a63ac0f71dd530f61d683af176e3c745da4bed8762360a3bcc17d049218ba188c3110ef1103e1218245048e2eac2078ba8977f09646fb801f1a192e7600e8078972b0a445d7431b87760c6a5a4c37701012d061d78bb892672ba465e461786ea0d52176c2ed0c2e39f2462c8c5172a0d9467248c586ba0d845ce48af977e2fb243dcb41126121b64578933058e23e23e7c7cf10f60b3446247cf85960b2443647ab8f3238c43e747998f321eaa45dcc75169204e461e487f90fe22ea5eec139027e05045ee4f618216246a7afc10b0fd91e1e081810b0f0d3d761e080af006607e278dc5b51ade0ea2090c17b080e048257fc3af1e352b3e5678afe9b0b030c6c24a2d8a360acc516435988f20d642384a61819a29827adc3c103f13d666f283c69eaf146c15989ea9c7f2b2c075801380260d323ccce3f0f3103ee07d81569d870b2c761492991d6228c16389289eab153c2aa88d885e3068c1784e958a5a3a520f4c343006607a27a9c01f00660d0a7a8c3d1082e0fb2799c10b1e653d3e215847897df0cec77f476197de))) (q (ReplayFast.packedGroup 6 0x2c62110c22117a103de186837701ed38660a88904809b013421b4de582a2195a6f1c3ad078a379404b4de1885610026d8cceb07fd013625c804c8b4b0f54489404d809a1692092c12508f1369e76384789673107c59c4da38a9e155447f4da19d3e2e0261cc45b021630e235dc08f0d75280e0428a029b3310140714007875a03440038d4681f7065c07d4d7188fa075c24f4d6d9ae60a92450cd6d11421ea420b879e9143106421288a09adb1e74447841f1129353623184509a83021c1228da6845f136c12f81d5045d07be1d281ef074134e6757885709b226f2699c53b08ca15ea695c3dd0219345e796851315f52eee0cc815a8b230b1c2c88bba9a2314a45fd4d099d862362673c1030f5d1d86238847908ba1d82672c1910c1d1d860d08760961b04dc5864ce384b60b8a670c2ef1bc63712635c1031ebd31a61e08bfa98cf05447538dbe8577054422c82ba989f040c08587e2987b23cc6df85fb0b76394a5f6ce37095d2ef6081810b0fd52ed60818bb497770b1c7914bb98a2a284a249c0fb0926055a5dbc1d717452ed60d18db697670c8c1084bb19c3e3bd41d44a7d94fa2b42127c09b02190936127824d193521b656e823a8f9f159c2b282771e5509e60b08ede805700ac13c45118f9e21b20e3c50b0a06144428b81c695ff034457f4397872e3d32563c45b158d2ebe1d98e568afb13fc2be4bad8ab22fa25d5c3af1c592ea60618f24974f100c71543e789ae0f9a5d2c4db1b412e8e26b8ea09743149c6b64a8b88b62a2a55bc4db156d2d5e26d8b5684a704cc1294b93858209025c8c6e31d950c5e18683168633015c68b4299821a044402c86f081c706040714293806204a414982990631231612a84d315750dc62848370851f0a3c462836706c60d7c5c9428f851e2e441b68369172d2e46670836f17210a3e1478ce28b53393c66a457d8a0e145428685a884af0cd41d041fd84ae07f2243c47d090e15f2557c533155d2e561bc8354968f052c2294b439a2217425a0c26d1b312c0e21683fa8d3f11640a8869e95fb068c76f4ae7858a312a565c2c71e4605845594a7d9bc63b7a537c47d0961294604c8ebe946311ac2bc8aad03520bfa147c28f19cd0bee16082fa906b199c321849d0ac234e2418c05b03d120be1a18055074911ee24e8dc708f5111e29d829d088e0a82408c97b084a1fe2371c6e308363b52371c6e3083e109449d46e38fa2105c3e946a187ee1a82137c81d01fe09bc40887851b7e17cc2ff8265105214d408d828903e620ba23dc26704f109be088826f106a11ec07f86e28e9f35043a746e3885a2bec41681d704f611c42f98e9508ba33c42b6426f88f614e428d855701e2155c28d826f09230b0c2b4426f8a720a9c70082d51ae60a7c14d826f015d11ee23d853901fe1b8c3708a511a8a12dc41187850cb620b40eb839104f60c7c2fc85f50cd63994418848f092229bc0768a3094df124430a8515188a0bbc535c2c5015e0a92528c54914a129761fb811094af10b40884a518a2a143428985390a3612dc4168a1301da075c23d80ff0dc61b841c8827b063e17e43358e651062123c2488a319c4e00d2509c29f0542095c0064a0b98da312409a8b6a9413054479149938a52376240dc1d70d0509ce32182731b111a0e34185630cd617f440d48bb89b6076433385f510373d1c24e47e783ea144c78c414780c2017c0a347ad9b462b42318c63109a91eae20f873a89f711f429884fa8947099c251479987b20e6c57a83fe8ee7135c76746a58a4a36c215dcd4d0d6218143018eb505750c3e1dd830e8d4301645c783428d3b024c1118bd68d3702a452b46598216040c3f34617876e100c1a68f450851183e509857a8bd70b1c166890e8bcf0ed457e45d7811217aa278c63f09e2126a2e2c2c11c7116be35083468b5703bc0c68d528b530c641aa45779dc621da268c4fd0a0a348210bc03304aa085a1c8c1d7072209ea267c49103e9130e26184cf168e080c63544cf840e08045a244c398d22d0c1028c66886f013403e422f845e1272207c1d704ce36c21f9c4e114a10f06293852513250e466e3849e861f0c3c1ce43118062008408642cf98a630a40988b8885473c041518be3027e2cba151c13902662c5a14bc5090a2e0a7a147c8c506d62e62008c06b00210a0662788ba842b09946f0421188b6042c71b83f283eb0e6c26a41b98a2a141c14e41958762062c317417784b634ca091c1110b6d04860778d52823b1e643d582cb059a1eb2027c0d114d500460dc8310800b2eb40088ba9000a048a008c259175a00145818d7b040e2e9a007c4a9075100360e18df68017013c6854005800a2ed41be800b06a900165d6840f177204742d48ba5000a2e840068bbb070a0042006c3af02f604dc1b18407001a003c71f400d826e0d8c0bd8407001903ae24584aa80530c3430b4005800a03aa003c17f1ae100160148bb516822ee40908ba9000a34245d24005842208540fa819500522ed40038ba102ee036c00e817b000a2b2c1478b02842307d40ca81211752001c5d0817701b6096c12a8bb11756061c1408210832b001c5d08121175200a45da840717762eb41008205032a2e9a090c25902410856017808701122eac10a8bb6851f04dc6958bba84ff134c62c421589a608720ffc435071506566e68b0282bb) (q (ReplayFast.packedGroup 6 0x55c2f58cf30b6d1d2645e8be70f5d16de48785b70fbd17660ab85eb111a219443987490bb11eb61668ad10d1e18143d68ced14660734417882a914f135c453482f841a16fa3d5c157111a221c79a88648eb71d6c3a4ce1d14f915c61668cf11b7215c422e8f2302960d223a2c15112a917ae3a288730e8a17ac45e47459a120b1c761888c82af055c25f8745085a341c3a4875185f211e23a4c55714311d163a284bf0aae0b0c50c474582ae12fc03686c11cd51d061c48b468e7f0b046a846b587fe0c7c35a473b82062ce232ac65508851ce63478cef198a253239ac41f119919be18f80ff1cfd1996332866f11251cc61ea88b08e5b11644674729815602ec0d5471d9c420b5a37fc46b0af51bf64b087d7083e252a377c95b0faa107c4a446eb90ca33b440e46d188d63c1435f46cf813a0e8a364cdc71ae1006600c8db08d77006435d430d80320c3218cc019063118c600c863087e700641f94177803205da362c01917f10b5e00c82d68d7f0064556455f80322ffa299c0191dcd124e00c8aa687bf006452340bf803202fa01ac01900690d1e00c8cea85b3136c16c432d95d637d216cc1d91871055e1a38157065a367c16c43719a6a37a20abc32d068e137400c853709c6146c2ab846500d615ec69b81571ce60f7c1f084750d7e38140c88aa70a920ea41b88bbf0685055e0cb815707c2124a243c1a30206393207ec0fd08a10b6600c853708ca2b3470782d917f210661de80fd1a990d1e052832d80ce0d1c362855f0d92106449e893f11022504196853288331b241a386c50abe106424346c98d92232a2afc01909ba0a9c16a8e011d3a139417f8edb1c15106620c88851d4613744ac441988ae0f4c033855f0d0a042c5f687d908322532364c019068e1b1403386ff11a2233c1e988d30d0a21941538a311c011a160eb847d04ca357c5aa453388fa09b429981f30d091b1600c83470a363c1c27182c30d8234dc56684750d7e137416d8aa71c151b0600c8e2108d613745288aac8d7f14dc5668ce508e9192e2fe84fa895f35e46f44347868e2e4449e8459128a24fc03384dd1286135c6ee8940887f11c423c8ebf01ae38940f780211a250d1e35f86c11722137422d8067087e135c1a3895b07822ad221fcc6f12d50d1e1e98151021612bc320864b1a76173c21f8e1d068d1b064aa896108ae36743eb46bf91ae233c22b8d9d0f5d157e3cd823f1105121e4aa87d708ae08fc4a5432d87aa24ea0f0c82f1a5902de20b8952814b11946c5406d885a01ae232847080d3104c67f8e0880cf155403388d70aa6233c7aa84650aa223542af87af1b3a232c1ec8ad680cf154c2aa88cf1eaa11942af84f308e210b43d788cd1a0a232a013c01901163a6c01a8ceb004b0cb41fc402398ea049a00cc02503c202940358069090e0a9c00c86c91d121afc0138067080e008c6204067814a078424382a700323a2435f86c109762f82013c02503c201b40358c790047075c25d86ce80330064011810d004e02dc0f0851b014a121c03486c100ce36bc5f5402783c2121c36884bd004e02940f082a70e811b06243854903c1121e24381e10dde1b12243c02703c210b421884870d811b96181832482270f9408941e18dca07843a246e18a5208520f0c1e1004e1b9405280b70e7633bc34785f50dfa36a477881d70dc22da439f41e18dca3a22012c019004a1ca40f046e5814a02dc37282c11aa21ca472a8c0d00d6019c38e86eb1626080458a46eb8406081c60746e58032008c086802503c2029405b86eb09721b9438e8c0d0a3e36bc7a74729814a0b0405b8019004a2a442b4472582062fea38ec06b00ce1c666008b11040a300a386cc0f162a080c60146f78a3e3c1a377c01900d2019c15180230219130e2188d44890f1ce4013873b00da01a403380230032044c38682a3020e11bc24340a5814a379c58d847881d3130c5bf8141026e03a462246ed8406311a36acebd05651b1625e8e88869b0ebc1a645b783462aca276c2651a090a061328d10816711f41c840a58dda01b405280b30d8a10ac1408da71bc10a0605286ed01660ccc36240b382160f9405286f70046006405982810d92044c20b8c2a85031bdc05286d48167104c27686d4814b02cc052806900ce008c00c828107ca044c0d585b6890f2f8c613840b18590a06243806b00d2019c01180190e320a0408982a30b6e104c0d0874919de1a6430c82ef058a0a6c3778c3102362cbc1018c4885030a0437647198dda1bdc3a88281885602cc052806900ce06ac14046ed8dda1bdc3a28e890e1a03fc013806900ce0a04209873b1b2e1bf2376c6f70e8a009c24381a11d121c6437687ab18620734375471980d201ac14d82c5004e3aa439d471587ee3b82386c06900ce16dc74446f78032009425b81e70dd701ac0338b78890f1ca4243806917fa01ac37b82c505361bac292871509721c940f98cc508fa3a4237bc4870a4a2ff403580690e621bac14d873509ba15e437b872d0e1a099c241871d15c61c54243864d0e320f447384735890e0b8439a47318e2a2ff40f984b91c5e38ca243c715097a1cc2242c485090d38ae1038b7497fb0acc25e871482b30f640ac4bd1990615246454b058ac22c1235ac0c5098b1ad42624bcd9c3e0e8a58ccb1902ce058c5fe4b19800a05845e6430d811a) (ReplayFast.packedGroup 6 0x32ca4ebc36f06d22dba4c9ccd717e22e2a4b1cca706ca32aa465c8cb1c8a2d941028c8a919732847158c7c91432d9464c8365192d220e0d486be90ef21dc5ba487d991a0d946474877996a0dac65d41e9895207a2431c86316e60d8c5b8486386ce0dbc65b481d903a2dd241bcb7519720d9465d482b96fa269c4c6841512d5207665a8361197120465af8b6306ba2d72262c4c51cc91f2e01d803900091f264f189d706ba27623d1c99f135a117c4df45a98b521e8c62e8b888f4f1e9c5c4836317091e9e1b38b24828b01cc0a246418ca619023d2c52d16951e8e725835d17051e7605e8db48bbf3ba4150420b8bbe082a3cdcb5916a5006600c868084d7142c23a401997de0cec63f83a900a60064135809d01560e74698479788e20e840928d868b4b11e42d28707824a1c1a392c4010c9a369c0928cf48ddf109c20d87f08dc3116448946c188b611644be462388b625ca2d2cebf08e109e677b82791b7d162e43a858b1d0614fc085868f0c8621d47a888768b1721d420b887689e3150434786910cce13c22c2c41b15950f5e27a83f086a31a0419d826b03be0062183ce1f16d50a2671e8478850b387c120424f90560e8a0e8cf1d070d038676085a4802f038400b81d10f4e107c44f41d1802e0a140708ed308421f6c062c33313fd005e070853d002e22840e88017018a03843cf841b09721e6a0e8c017018a1e8c07084130f3e149c26b855119f2376418f84591461031600b80e10a7a22840708017018a109c20f84b9110503160708017084e107c2098883018a11643858898818b232c26b855110223762022ccff0de203fc18f8b20802f011407080170a7a20dc294881d0a8101160708045082635240e68d16808b038414285290a821a3c2fa84130a7a0a2420d80c5008a1bf2062ce470e8501162a884130a7a135c67c8dd9063e116437886ef08361fba00bc0e1018a14a42a0868f0bea14f46dd80171c0e12e45c840178a52150434785f51b763524022868d0bfe099450f86770aa2135c23f8ab919f207445e489931b12040422c83070b0a005c1eb862308360c92062c5290a821a3c333841304ca2fec07f8401063e031419d85f5082614f44b1841b049e1bf2144c5290a821a3c2fa896319f20c7c7238400850b14a41328724839f077425540e181c2073c3d3835110f9073e07086e10f9614a429f868d0bfe1a3c2fa87bb058e073a070c0e10512151434785f5050a1e8c78b879d06762f943d28b610813099c3cb430b82060c2c13d428985120d462a286990c321a5c2dd81a305e2040c737830b840e0522144c0e10206218c74184ac850b11fc26b81d706a1073e2948cc30b16080474540e18f9214a429f868d0bfe1a54339868f0bea15441328cc31b7601140e786c10cb2120c0f98d5f051212d4070830b0812370414246cb8216040c3e146c18bea330c3608dba850b1b2c14247c98f922944294853f0d1e17d46dd86051b822b2c3db47c98a5214fc34785f514a237043e44a518a5214fc3478a478cce353a518c6f10f4127fe6ea83a1063619324b1cdc10fe11b060e680ff0d0101a629e80688a17119436042838a260a0a07dc50b01f5065e0cb815a8ef3055c4b145d787b63ada2d7c5550b5d0c7603285d682ff15445d240cf819e1de2027c17f009d0a0e18e82828feb35dc4ff44818aaa3462190c3210902126a212c7f5082e10943d947f58f62107c46d4421884e106c3fa40fb8a2e03ec73940b7816e106c210897a945f11644b84a1388b611644484959882611e22d2c5a512212556672857a928704a46e883dd07f51a7e1ea845f0d3d24f60858a2f1e65243e0858f509197226c20f87a2849f0ccc300874307ba093c1d446d18af21b42408c52510211eae0d387aa9163015c01a482b8042027240ec68f0bea35f2408c5270a5222723f2c45b0216366a16bc2d71c251eb63b08cfe81f7119407d857a8dff083c79b8e0d0991066e28385150a1a144c28e8a1301da049c05c819b0dfd0bce17985688f57119c23a46ff891a37dc0dc42db8a760b6c37f43ed87da3cec4b94297852e00323b0c3d915e91d6e28f855b07b214623a4cc53026a2e223a2c02100f91cd621389528e5b204420b841f0fd91bae22d8d9c8c270e2475c45b788be39622c8c45918cd15c622c8de487db107c20b87e4857710ac385402b87a2042c01583ec842b14cc28c406980d21eac10a85910b6e104c30982bb0dde15c467f85f31c8d184e39a87ae8b6f2b44347868d0c0a16dc1668f230ae205443d687448b6f16dc46845d9858a068478945b78b6e171437545b795a21a3c28f80670e5a37bc40e82c119d22c1c46a45919722164215dc2cd105e0aea2c8c2150f5616441668cf28b231eac10a8ad10d1e17d46c988ca842b08543d542ef858233a210ac21502ae254c0ab841f0fbd08560ab8529042a1f7a034c1570bd6176430982ef0c2614a40ab85eb0b22104c3b088b108e2117415d8d43120a1ac403485f51c8d1646568868f0d1a18143a485711e461d6c70c42ef82ae236448785b70826178417785910c2a05442fa895d1c8e33fa309c157111a2194439882b0826184c2f08ede8c27184c678882f1cb120ae53e81a30f3517662ec882b02ae17ac70488b18826178467047618ec222f2417c45d08e120ae2ec8157016f02dc4a345d98bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x399478a894e8f9f23344a682c1095e20a2115c1d3045518664508f3106de0d8c5af42798c3217f43068278816f31ac05b8c2a8f97054458441df92de243416488d683bb328c5c08205197d00d60ef81dd00691eb63e5807487070e0c77a47ab83a620ea3cacb87171a10e459e46c98d9237a23a1c42b0e851e463c9820f0f7912d623e84b485bb02a405382dc8f0302dc7684665875a1a8a1dbc35d1c2d004e2d8862508160edc009877c8c6304a4095801d014e342a13ec63104fa1e041008665080e2caa3c0cb5f080e2ca213ec27d040e081472446ed8322064c566425397d62f743768253027a2c9a376cbdd161a2c3a318c631080e310c3768b2c81d303a446546e188de29dc2274343803a0d0a345c5b504811936787807e8c63199464246018a72152a2f1c31106a916162848584891b0e242624347985230941ae8c26839f073c13b8dd4836f11c457d8432800b00140db835d1632317c58c8bc517e5066e6a883ff03361f3a0e7c48d039d09de2898277068d175e2ad8be88b6f259c20a898a842b14ec2ab851d094a0852299c45b121d0e56215864d063604941ca846c87eb14e42f142bb88b611644c382bb13590d061cd8f20801b37dc749800c86630cbc19f8532842b0d041fa833104290a7e5388d5d1af60a7c05c8126852f14e428d829705350c5e1028c0086230c4418b44638622175a20cc46308310e56055839503dd123e2168d4487e710ac3a1848f07e50e660ec83988aef0c8c2bb458b8a72146c2c2c5130a2e3bb22bbc34b0a620fac323867314dd14a66488c9306ca20420e5c1cb07f113860a888d6892f2bd44e242e783b2125c75882e689330764173449789b639e204dc09b16610fce3008d2b0e8507861cd81e085cf18fc7018c3284e700cc5a6423587361eb20e4c4db160d038616084e080d30b9c00b84dd01c22c9429482e7002e3a1c2a0868d19e21a3c30281550d161254034823504e60fcc6a4849908360f546e5849708b2072224cc577141223aa1f9c8a3116a11f45d042739cf615dc17042359d0e150434c86190d1a33c434786050bea0b9c11a828104e62e6c4cc858511e909ce6e087c6846b0fcc43c40e19d0e0b9c00b852902aa1a2c2a0868f0d3217d43028619046a038473685410d1a33c4173827311b6219c2db889684e709cc20b886909d2228a139ca1318dd03862a0868d0d1e0b9c37080e10cc618c42c58d490932125c139423585ce08d473683f28c63245c43a847d1abd0fce455827910d508d64898d9310f10556710839b09c234b41d28055013208d43f3863102aa0fca294c52905ce137400b45298f22148c29487808f231e44173801705862d723c8c7910f2a150434785f51ca220fc6c988188f2b371434782e70a9e125429e801715ca24a46f78b670556078c3ca8ee508e11e561bf81110f0e309424c8c048f2312543a0c53d097d0e8e1998b6286370ccc326842b1baa378423c831b0d5a0e8a265c74109950b9e17384df89ae3cba173c4df05ce203c56981048037006c441826a89c30e6c71d8501089a114c0cc8adb07e50b9e26e8d8d0e4a138478982e708e9137e26f880f092a1e5426e80c5020a01a429484210a7e1a3c2fa88bb0f211e56710880f0f2a2cbc082885f04ca076435289c28f2b104c743853f0d1e22ec41088490e761e523c0ce511031137e40784df1bb604142948dbb0bfa1a64769853e820b041445c44df9c4214f426f89291ca21e1c14087811b3a204a26fc7ab073634b439284df09c22c6c5a3843296c70b0467b8dd4901f203c29e82e1058a0abc17d4b618c36351a592c3330cdd203e4078f2e95cb0e6c1d28d2d150f07bc06b8b47097d203e26d8ad30a46103c4074725834e2c92337c42b0e4913ce22e8ae689d31a3c34c85f50c0a186413c41c9950e13a433781c889e3042c13d849915c913ae0a88f2889d313c427584e91b2107260e484e909e62fea494ce5112510cb6083832c96bb147c6744283877a0a0a012c3db00491bfe26c86fe8cab116432a402780a2009a08fc0d1023d00ae22d802a95a7075c6a44a9794022b4c1038a9696b3147c17747258de21c923fcc0c71bc51cd639a841f08361f7a39ac7350ff1236e48886990c321a3c30285f511b625ea5aac3d10b11236e13c88da96a702f469f4b4b8a2614345dc4b4786fe11e259cc37f08e1220e0d38882965f11e40928b2583520fca590cd8116f1070e74981c296370e9424984788ccb09f45b8820116f50afe3328e6484db09b415f4b15871228fa583c1d51865006658080188aab154c2aa87b495eb3be44b745af88b216ba1ccc34b07312bae556847090f721ec4df4ad1885a341a002cbc1178e0012565c1910af52ad616d86be9567374c04e46fd8a7a1bbc37e4aad87160d62259c47d096524a622d8459107101de03b815283a307441d0486990ce105c434472b863e1e6224ec6b71aad123e02c8e26873311f4258872b0939085e2478217073117ae2d485ea8aef24a42bb82cd1dc62302553c45b08b225fa370c45b0dc10e661cc84d4952336846284a7d98b60ea2173c19f05cd275e1b08c9490ef275c43b417b82f205ec3818d6b11c529461db83b1172d264e588820116250d0e01883428f4f1e9c4c9496392c62daa518ccad0272312250fcb7106be2dba4ffc9f50b51275e4eb8b7306da) (q (ReplayFast.packedGroup 6 0x31820afc6a7182102e65418c48816305a4608408f8216040c3e840639d7e19a47054015802a018c2548c2080c7005414a85bd0aca14342558335065e0a1479482410ab209444e48063011e0e7c04c803713be278c4e983ad01a6091c1aa83df13b207c44f440158aca08e425483a9002a02642548eff043e0e840af817f0ab615646948da507123ca44e789d313c627e46c789c9075e06cc1de81770c6a0ad40c185d2802b00540bf817a802b005404c821f0172156c2ac84a9074234a41c4815f1b4a05fc4e98f29139e18d44f180b113f2272415a83af1d5502e625480b9074105ee0bd88ee8173156c2ac825b15350056254855b0ab202ec00a8031005b0e741d0401589523bfc2b28035001e005405c82fd05a600b205cc4a9002a0a542de83a107120c5405c417f8972387a05cc0a70172155c23c847514ea067449c89f913a618d459987c913c623bc05883af022b033c6a34015852a16f400a81910326063c01b857f062a16d44e9863513d22ccc3e489e314a2363c0ca8d46805b12e401640e1802e24dc45b82c711f902561e9810b1419024e04a8093126a216c12f80e105e22022070c85b03a618542fa821b04f5025604a82c5012624d447d82c7059222cc4e2850b18950256070898b08b60252070c8fb01c217cc10d8dbe81c333c46dc8cbd029605444d8834907b239cc22e8573138902564d188fb047e2022049c8fb012a0384160823d012622cc04a80e1022a2714166851d02a21a240e684b91a422e4c70f8f28822b0254070851d1a45038607089b1012622cc0a88115138a14bc16686870c1a1adc2b7411589ba0452070c09501c204564dd89c1022a075c26b847f1e7a11ea08ac095058235442ab8b25097d025642d80931166099408a89bb09b63b140e389c10aa208440e389c1022a26ec42d84db012622cc4d1817f1362025447d417f8a6a0f540bf421b82062022108c98b1e7a116c534414f8c920f5a08ac8fb029e26c410889c11346116408a4211829e26c404988b310b623ec0a8826d1afe181a0fac245023d053e0a781c791f6024c45989a3101237042f985ff16820b3426e89c4829f216c04988b31382136447d820f029e006440487611b820e242fc86750991053e4d180931166262c22d84ed1011025642d820f04ca0f6423f8ec50942181c33c84cb04d9024e049855911f60254160814f136235444c58f3d07a62fb42c88413105d053e04a809301c31dec070409591f6099c04a89bb0126216c76284db1b5217cc6dc814f041a1d740e282b90296054416289b107363c6422885090a2e0f846b6414f812623ec0a789b1099e1f9c0fa814b150614542838a6b0d11053e47d814d88b2120204ac09311f6147404a82c105a2268c08ac115063e0cd419d898b0b6e084208ac0eb1a5a07344d88da902a20f542f981c51a76083458a8442812b024c42d88fb0ef6074c77885f31b7202541068d81038a28cc0a58151136234b41cd8f190662114428483e1058a35b204ac85b1de217cc69d848b147e07d41c489b108b2054472e8442812723ec4e0821b10b6083c26c81c70456074c77884c704ba09840e285f90be611fc244814b02a205340a785ed0cea36e44dd89b1045a132425c83970dfe024c04a8167071228d41d3831d08a60cfc08a8c1a847b26c42ad8daa8437086c0e3823c85a3116471d89b0847b0b0447d85bf1e2608f40e681a11012024c6d481030bf611a42e689b102ea38e422d898a84370b540e3821b1ba6384c1de81ee84370b4c3bd82d1058a23ec3b785bf017e07341ef83bd0d12052c0a884511361071e4e088fb041a071c1628a330c0e182469a86751b7e224c07f8f3d003226ea0e3c1c709a217920e3c25504a2086c10e81c71e2600bc70282a487df041c58283ee89c3381c0348bbc887721fc034851085eb09646bd427d84fa232a15bc01f14c5092e431883683d70bd423a411789260e92056c1d700f7074c42b402d804200c401680330ab2155c2ad801500f6045c0fd89c900c60adc01b89df05be358c3ce81eb187e02244e982e9049602b46ac821f04b60f7c0bb8a6513d236546d983b50be10ade2ad8559004200c40198d290abe1f2208bc58f004201ec2ad854d0aae1564018803309c207ec4e484f10fa6221c445888d1112135c2958ac518b2274c6aa89cf04021c0c15b8117098a10ec44247d3804201ec01981fb139215640f9895f1d462592278c86503e6234a03dc5571c3e01ec0558d6114f913862ad84b712b61384278458f804213c42c7886519ce0a022c7c1510ab6155c442895d0b1e255a278c5570ab23ca46e9807a881f2b0456342158c8617d45e4845b09e1066e10a819b1206103c4a5894d09ba253c2418557119a131c5b48828898f1364263473d859a2aba10ac8cd12a608544a8840f12962534662868f0bea3b746f586f5039a03fc340893a842b103c25b894a83372084414881312a6103c4a58557109224ec40c82e90e7a20fc29d87d3119a040c0d18469129212dc03583d9056608540cd4849881e252c25b89510dd61f4a41fc40f1296005c25b8950904320644a788cd04be08aa40cc81309ba254a409c8cd101f3a5416487cf8ade09e435b440f892a055c4a98e95119a103c0eb8b76881f233424a815712a63a5448187cf081e25423e7c1d70f9e23346d485f90cd6) (ReplayFast.packedGroup 6 0x18ec2cb8ba9007a2f5463b8d67095208dc50c84be82c710ac0884121808204820afc377146d05760768e9a82630f0c05f41219e7e166c31e86a2822734045b540038cca000a087c3b114c1036e2018407195e372462440d58d562daa028c0010d5501060208caa809f044408680f307f10106000804f18da010406a81aa808301042da8051194e013c636818f1892064c657840b16d6258c518813118220444215819a81ab01040278c6d00022a8c55281a701aa2dac06d86ad1c4a304400e8131024e312206dcaa5154600040278c6d034e069206ac1a51475014602085b516d6035477e8041009e31b406d8c110d5a01445b580d50226084c5b1810e82272dac1bc8a3081b72dac0278c6d026231243168e0481ab01040278c6d00022a8c55280d5182204fc65683731ab5035635681a5031e2974518404181b603546248041194a2dac518813114ba304206dc041194a000400540d5809e31b451e8c1117aa2a0c01c404381da1c52020c00100820d6c1b5807f16d5010606a8b6b17aa3274020862101aa2dac64e8bd5008601062d08633035a010410f822318ee326c0dd88c504aa086465484c11b79010e64e8b6b0086020c0278c6d0c4e2de410381211822015c06d8113194e28f451883791a49044e60881130dc9036e608805f0062036c0768a31172a329c18183af069e1b945d583270a62121425988350ce104860278c6d027e04c46568c490242329c1bc8e0500620d52090c303064e12542c08e0481ab2f54000807f070a0df465681af194d013e000804f16d60354624812f0d56304206aca8301aa047e6308161182104562da8bd481ef000403f40d5809e2dac000867e81830434028816317a901561a48110809f01bc0d08a0b009e2f545418176809f01bc0d0813b182229b4505403f82d231b201cc16718c1001e0b08c6080073c74654400180022f5400180d708f100060008b6b000632b40538039000e32940548c9d00022dac1088cab175236142c9821f0452088c30d8c7719362aec26084d31b7a32a2003cc9d00022dac10880071b0a087c114822318ee326c02d8196807328c409f815e800f00045b58003195a28c409f8c11014e1a9a000c001042232ac06080a701aa03645ea8c6d000e32940b48163182231840d88121195210d41d68b610561001e00380f7194d001e65580d918da000c656800115fe18e470d80d517aa036463681691822029c01f8163086a048463040038002000c653803917aa001c02a8ca5070a019465583af022a328c027815c822b03646368c9d0106084465580c10229013e0218cab0606084421a811f18c2112c65482b10c6618840278183064d047e06c816318d9015664e803917aa32ac0018ca7075e0844060805518ee3d640204055800e0e0401c8bd50006329c0008211009e12a40ab404f81b231b465583af042203041c58435078a18e470d803e800f00e40018ca70002001c2378c6c800f2f545b58cab075e001a01fc0a702d22ebc10d40398006000410880c101aa035c5b5804f0072329402a803f16f201d401d8c1106fe0fdc04c81e8807f32ac0018ca7075e08440608a58807303545b58ca70422030401f80750b3618f465583af042200e2027cc6d02fe2daa001c003000100267648ca880070de45214001995e0004653800317aa013c63680d9023e0024654411f81b22dac64e8cab0762084406083c50c722de42cf81ad043e088c0d9404f810601946558211023e32ac1d88211193a091464d804f0c7618e43138e1b0b3e05ec65483091e1a179c1c6840b18c210d40dacb6d189105ee0208c77037609fa003c211018206d403781a10422029c2cb817a800700046538caf000632a418480d718da327406a8b6b00ca32ac6578211000e07946524007807e199431d8639000e081c3108e1b048a0c9c15f8dbc83cb32a404480d718da32740328cab042207940fa8c9a83cb015406a8b790466065e25481e4800732ac1d8821101820f2c06b8c6d01aa2dac0328cab076208440608637047a000a000ccaf0002065c654822b17aa08f606a8c9d048a326c04c88c516f108ae6578cab076208ac2d1863d009d08ae6578001032e32a418a80a304562dac06c8c9d18da091464d84d31a5201040b48c77182237f40dd88b08457327412e81ac832f32ac1d8804f0c72386c64e8cab0492328c0cb80291949065e15884350872065c630404f842232ac01cc0c1078900066558caf076200045ea80d501ae32741158b6b00be31b465583b10422030431b80038006280c01c8a0a8007017c31d86370b2e013c0018074845708447568caa800332ac65783b1042203040418001189201840c48d82800332ac65783b10182000463680d916d6017c1158a0300732a0c630400996d600e464e8cab042202a43fc821f04462de468a8c9a8003020c6558caf07620844054822b0c36013c0008009193a3c7465487f9071e087c1148223098231dc55d8c9a8457084465580c11a8d084665580ab06b60844656836906c632945078ca6843730440d88ca8842308441ad8d248423258c6538c9d01aa2f5465582110b4618f41d780c1079108460208dcd18ed06c60b18c6101de06c20f8c9fb18c1071e6c28041043e088c63b81b3918a326a0c1c49502ad05fe505813b1b9230420bdcba9141604ec0af417782c6))) (q (ReplayFast.packedGroup 6 0x29ea023cdd303dd01060e682be807f10ac3858394807b0e24617403b83e6000201cc4370d15009e34785f51bd1004e1b78c888013074c3c6400788ca096c2bd4003980a30741038b16800301040018b6b00020d6c0138c11007632ac06680750b3618f40098008800332ac0098ca9000232940018b6b008200f2000cd5b0001000e00080f300020df40098bcc800300e40018c6d000e063c5518aa50256161401383fb195a000c636818f0026304400081ab02562a0c6a28c6108a62ef47668151084900e60018c6d000e004c65480271822010470280d5003a03e42378c61195e1154686843912c61f542158c4e800f329c0018c6d1892001c2058407195e11bc6564007800e31240098ca9194e00fc78680390b66386c5d78435008e32bc21c8c61000631b40c6835b173a354a024c3c30af2384a023cca7002632a4624803f1e1a000c636846f19560d8c6564039994e31240138c1101ba01043be80e31de632bc6308ca3000200e201fc0271822037402080010c52347c3be80e31de632bc6308ca3007302341ef400796d6258c0138c110076004c6548ca70766010465580cd14bd000e0038ca5000600fc6ad800301622f5465380391c3e258a01cc013007232a201fccab01a2004c654863b1a1d001e00180b117aa32ac0098ca9008200f41834003800632ac068801319520ed40138c1100820d6c0038ca7007e32940238305007a0f145b5863b06f618847478cac807f001c1ba8ca6800f0d6c0098ca90612000c65580d1076a0f1431d80070c4e0d3201cc6271e1a001e0018027018d000e0098ca900060eb46554003800632bc01c803f194605f40018cad195e004c6548089004e3044000800716d600ec064809f049a030435d4007807e328c657802718220004040808b0092001c126408b800632b46578027182201840328c49194e057c65283e90115012601f8ca302fa004c6548089000216b42c380b117aa012404e821f04c6327204fc05f013d00e601c8caa813f35a404f408b802632a418280271822011c192861d0c360e3421a816116da3182040c0d1195500fe0008caf01622f5404583de807332b41ad836906c6329451b8ca68007000c01f80390162258c70f8bd4807332ac0018ca70082009c608803916d600ec06480750b3618f40098ca907660f1a01cc039007e0004040403f86fe00e600983a0800f1aec0cc8006802700fc01c8c6d1956030c65280db18c202140bc80f50172004c0488001048602fc0cf8ca30492327207bc4d30bc903d61ae83af00ca3aca06dc10f017332ac0618ca506ba0ebc01c8c6d01a2009c6088caf078a058431d8c610c4e02e45d540139956030c652835d075e00e463680d1004e304402083bb072632bc1e281610c6e318400981b4818f02e408f4039995600e401fcf1d194d00e602080c3194a00e45b58f3f0b3618f406680c3076e329201cc115004e304401c803f01aa31242378caf004e304406e80c3194a010465580c7194e0de44fa40c786ba0ebc3be840b0b7218ac52a40c3807e009c6088041073e2f540618ca71956031c0b4816718da31844f88b6b12c61eb42c980d51892004c2378cae81ab03d4702403f800600fc5ea80d5195e32b40138c11194e100c1cf8cab194a2eac7a08ea481ab036c06a8c61004e30440008aa3154a058463681930349036e01f8bd5073e32940008cab013a009c6088cad07d2011c1b480410092014c5b58c771e7e165430f81d706510356089803f17aa32ac65683b1004e30441cf8ca5008e0fa41b480d5078a18ec3138621174e0c946538301077207e206accab01a6327201fc027182200fc06d80d5195e064c07b8c610896056a07bc02702ce304206dc0db1c6a03ce0008b4881b703dc1ad8ca7004e304465580c702ce318406d8c49008203cc089ccaf021f112c5dd40f3875e004c6a340db9e1611c206accad004e30445b5803b0082043c65540c386e627d2058c027016102e620580b8800700040018b490006356c6558b6b019a009c608803b00820d6c03a859b0c7a0f2c1d58a108183009c60881930332001c636403d9e7e28543324003994a32ac020800306fa3bf2001cb6b1e7e166c31e8002804f00f40138c4900a328f423c4027804e036c3168ca6804f0144652803d195a0004013835b06da044a013c0f318c2009c0608c6c804f014401e800115462a9406a8caf032632ac6f68b6b01862f546b38a1b0d763a6c0e5802681ab03cc630803d195a010400084051b3216e468f86110b3210a41f280d500822ea474d8bd481e7014401e80f30b561bc408840f381e600f423b40f380a200f422483f90221036e0288ca5007a32b4020835f01b60f941fc80f3024231242038f270ca218942d880131e1a038c65781f11951048606d8051007a0fe407983e5194a0c0c656835f0082185c6b98cae81b7036c5ea812102ba3122090c001007a32b40288ca506be0d14203819b0d560e1a06dce3500a332ac0148ca7007a32b4020800106c6014431d859701b632a41cf8bd517520352028c029194e00f46568363075e01445b580cd0789036e01e8cad06c6189c06d8f0c8187010401e8cad06de2ea42cd863d0b2a167c06183c5075a32a40e38c9c807b00f4088842b07ee3bf201ec0010d562dac0208aa5194e058c6558963075e03340908ca5078a) (q (ReplayFast.packedGroup 6 0x142c003846f02c7137421f40338aae15a42718e2102d2001c35f84dd006611d406bc0d71c1500ce0b484bd1c42058c35f8743000e3afc1bf8033074105a62358acb0de500ce2718e21000e02a405380d709ba11d41ce85790da200cc0188a2d056637dc74284e082c7001c23c81251c421afc0d484dd0b49002e2da80d900160ea20b0c70d1326081c18b415f81b20d620aec32307dd056e23e81c8821f136c1cc40fd829e12f400180fd0f76043c0ad87b1023e1edc22d877282b7053c21686f10da60c7c19d80ff0f6e27340ae410f81fa1eec01287bf0a9e053c087815b085a057c05cc33b017200620adc0fd021e1eec08f87b10ee6056a0afc7b709ae0b9c0ae40fd82b6047c01287bf0a9e053c0ae81d901fa136c24c8d1d01fe0c7c19187b1085a100207ec0fd02bb00e40a740fd892a087c10b80fd07ca115c0f087b481fb053c3d880fd021f11643da40fd885a08d204fc42d01fa39aa012c14f000612f43db811f021e1ec42168d2503ae027c01281e2821f053c25e811f00061edc00387b508ae1ee408787b2829f000c3db814f0f76137c3de414f8f6e05743468cf10d1e199c3d9814f0f7e1ef43dc85d10f06055473d87b482bb053c3df8dc50f79053e0a7815b80061eda0a7c7bd0f66053c29380070f6a056c209841b023e1504238868f08ba180c22c86131cbd056e29385430d1e001c3da855508b2198c26b84dd0f75053e3d985270f6210942a1868f0c8614ca0a5c47d1cda075c6e7404f809e100201cc11f00721e3c0eb8789092a078c692834b013e1524646409f8c9a186201cc039004b10b424a811f004a11c40928bb1146a142c04f81d70c321e9c19e854703ce06f40df875b15c100e608f803903ae052c1338ba3029e1fa43e184dd02aa1fb43e587e2829f075c6d485fb0c9217e43358323094635c424f856109ea19641f8414b8f620c8c22d812080730444160803903ae2eb450c80a111920a9c6ed8ea308122e8a090c10b03ae09ec1c8814f0bf5047e06a81210f0a136c0ec811f0fb6019c34187af09460b6422c831f0fa21e643ea4121892a055c3ef81210fba3cd43d7412182421f04160811f1e2a1f6a095c16b045d04860eb849502ae1f7c3d782c91b5217cc6788d570fb1047e3d7800301a2075c1338ba2822b135c58541138006055a087c4150aed03f623c869b0e5211bc0c9846d06b22c6c1cd8dd281f700246d440f58672073a06ec50701b902de29280b681e72fbc1a840e39a1615642ab8dd281c3154c34f40dd89fe2d2a02dc05b03d1036e08583d302a21644734893281ab000c068c8d10ef2034406d80d51b5217cc2ff826701ba3514209848f127e00ac0cd40dd8ef2221c39e895e81ab03543bc80dd110e0b340e685bf041a28cc3038d351b821f5a06ec1cd054e074c4168b930b7e387c59040db8ef225846f581030fad03560e9882c81a3241c16484870fad033617b81fd168a2dd409e81371626296c59540c983fa0002063c87d16b501b60ec820f1b5207142fc85ed02ce2ada035c1031cc101560eb825f1176082a003cf0308ca001c6fe80c700aa255403585090dc10156232800705b62bc402a400781920b6c29d84e301f634cc003849300da031c0688a8314ee00bc06640d188ca0b6c07e80fb1a6614ec063855b1ce60a0c28083e100460acc0668a71053e070411d8490819b0acc2ef406d819201ac2188d9f00da146c29d855b00062ad407d80d707521524526834314e2007c05740c9818e119406485370dda183a064c0c70192064416e81aa8193031c26e8017000611942bd850909fa138c272844d1ce60c341c48f1d0296036406b8add055a3c1c1d482c3167208ec0ab81cd186e003c26281031009031e6cf80c71e06069c0d484e5017d031e05d84188187075c40240b5882602d205cc3f9009e144c70a40b59a2e0cec25384011c2a013a04fc28f0de233d204ec3a90b6a074204ac5350129014e13c8562808f023c32c834b1e71003e00b80e10d1223f2001c053000611d423c800f04d63c0c25b84b905d61754689400f896e014c23a80030a3a003c04e8e3b0ad2143400a84ab061e011a04ec00300a6003c05a809f1ba612e46b38681013902d6001800f013e374c2b284b900a611e423a8a431c4214746908e1f0786139c1ef8259016a12ac05c82b3037102e615580b8813f12e41d4833b00a60272007c00f0186000c11b809e8187000c28e80c30ad1014e001851d00a612a41d483130ad221bc061c015013d030624184c680a712dc02940b78a5614c44d5405380a602dc001851d05ee0be471d8dab0a1a00dc255839f077a2a7205bc053097206a403f80b704b22de205bc0530006029425c84e7077a06a403f80a116d2011a052ce211105014e05b80d70752014c05b80d709c612e400184a51c162bec05240b780a612e40d5846b032215ec28381b680a7000c6e985c10355000e58f84b900a6137425b8a670e4a030419d84a9018611c422e80b7056604445de8002816f1acc1598111016d030e06084b906762cd2060c0530a3a33a424584ab06260ea2029c48b00a62bec25c84b7013b10cc23c405389ba11d428e8ce9095234b41d4823700a60e2c04e40b985be17ac0ee40b186760ccc25f409f89520ea40298ab28117075c0e988588013075c00440818402081c4f04075840a) (ReplayFast.packedGroup 6 0x182c32e8a16824b11640428083010e049432f85cf0c1a05c415e81a301f90496066808501122aac50b844108ba39ac3a540e9800e04940748712824b033409286d301fe03ba092c00701d202140418755081e1d5a074c1550252021404380e90e1e1cbc15e86071a6a000c6f4877081d303a42b5854f019a04a404280830eae000c38484d71516027c38040e98112021c07440d982520562066c0030eea033406c87530a3e04a467482c3024a05543b4412582521ccc042808308b2049432f85cf02e2068c36b412588b20214044812482b31d5c37c4129825205640948005085a1b1c08180ef0e010566002841308b604c42e58d350c8a042c55f4131810a020c5634129826204a2092c125088504c609880cd8efe2ae433e860d019904c609886e90106021c38887570c1217b455b812882632d6406c87528253000c3ba412587aa1d7a077cae90ead03a63048675099a07b206cc08501062b1c2e38db9019b1d5c38840b98a5220441b589d6816b381c0ea87868163064c098405986fa039a004c073083a2c8a002c51b000a175c6918be900b211c423c812508da0bdc1dd8036800b351402c8005019a146c05a800301722cfc75e845d05f206a4674831b001202c478e8a4b00420cac36740b1822202c45ef40b981b2351402c8005019a146c23c82f914ce02e42b4400983ae002440b84110f5503664fa847108f20efc51a81a9141e093a066c5a71e3e11ca05ac0051a8a078c55084bb0252349421b80b501732794471840713b102d602c87511b5502c670380a31d46376a002c4bd1a8a066c07780b90f3e07cc206800501ce356c43b40059a8a02e43cf80ef03e60014206819b016a02c432d80cc816b02e46a2879f000a36ec2fc866b01de07cc18f8d710fe2103477a819b01b202d45898367182902d605a811081b3306419d8110800b03bc6a280b90f3e07cc0cd80ff02161f8400280d906aa356c71440d99a8a066c206824a800b3bd470f807f01ce0ff405380d902b2001205cc1030171033660b8c1906d2304a05cc64d033601cc0778d45017204445918423111e07cc2068b12817303bc6a280cd017220540e9827b000617e46a5889a817335145d6889f01d209ec2fc866b1cca02e444d40e99a8a07340eb8d17113503366a280591286066c03980ef03e609940668e67039a03a417c815f17d2143c01b83f9073e09020afc265033601cc0f98e6700060112074cd45081a03a2077cd45113a066c3f9807301de37042fc866b020604340af816107f2143c5f4828882c31fcc081831f0676266c34981d7139a26545f4884482bf1004464831f06762fa44cd8df31089043677a865b080103be3f98dc10bf616ec081819b12ea108c2f08148808b075c02240d78b6a281c12040b1903a287c1b68367196101662a5850901622c0c1fc80590a0a351425b80d717d2078c086802f03f62de2058c54b0a0a2fa40588d45096e078c08880d708e23c7c20687190546002206bc4bd0c9902c606b80b10cb1035e2a580ff01ad02c60588d45081a00ea058c0ff0a9614241fd80b081af14241fd40b19a8a028e0818af680c72cdc5cf840b173100d61888352802f000c25f401181620044237806307b237e43708349005e03bc58081e6802302c42b282c10a3e035c0b4840107f6142428b83db07ba11c41ac8aeb02be35cc0518011006a005c2bc82e4802f0fec1ee84711ae60b0400b82a902c20a8c40588051d461ea20b4c0b100061a4a06bc0b119fe1bc419d869281630b0434d872901ae018c1a4846708de124c11d8cff043a00bc14c4063858202c40314161885a2b44575415f93e2057a058c2c10d361ca424981931cd6118c1ce80b10741035e1868f1110d9027600181e2808b074c421402d805a01140b0402d805a108406b8045818a05a2016c4d702d20274022841316ce346c18f83f907b600b43378734805b138c0164169813a01147668ed30aa6000c1f6811589ae206a04ec41302d20274003816a813b104c29e8b91000e1cb408a83ed066a027208ac551008a04520b5c41307b21bc43858f2d063e035c39a8c550ddd05a676984210e16035e08f841f033501167a580450826035c0b48459017226420b4c45b145d035e02284130836035c05c80c501a1035e00186c0808b104c29e800701ae011441586f1135205a40b5841b067626720b5c33b01a105a6209853d01ae011441586f1063e33fc07f85610a4637143478667093613dc5fd404581ae104c0b480450a4633e418f86f10dc5011600384130a7a01143c0416981ae058600186fc81af104c38580d7082e001c2b0816100063cbc4c4416181ae3d2c20b816102d2000c4c141698ac2104c241847107da117412b83891ae90586001898481af001c2b084130e16000c31180d70a463714347867702c20f9c67c831f07420e24638897482c3116c4bb40d788b625ea019c03301ae15d423a40d7806614dc29d82af09fa1d0c2ab8569081a002c000857516720ea418984e1162e080c602403382d2155c01985030e86001c71086bf0152003406b850b03c605ac0bb84791e36058206bc16909c6388435f800701ad00ce0b480070066388427186bf02f2035e23a84dd01ad05e62b380070aae05ac23c84dd06fe327c1d04177897a2ef432c8e070a4a05ac4ac853f09ba1a3c5238dda82d7)))) (q (q (ReplayFast.packedGroup 6 0x70c0fd40c397ae030c1108bd88067000c26e80330e8103ce2988b5480ab03cc0b887f300aa2694473816b176a248a02ac055010f001c04340558006266c422816b124605dc02a84bd033601cc3f941778006266c4228e51012505ae0b58003133605c604981690d1e17d40eb8da911cd05ae07a819b0006266c0028413085a1fcc4ba815d83ae057207ac431000903ce001899a81c3076407040ef800624540eb80ef123605a4347866700062454732891909ba247479a88be81df1f0c25e890100e6000c48a891712223b5c298834b03ae05ac69280ef01ea03ca0b5c209096a194c2ee4027804e05a207dc0fb029d005600a8b6882d305a4708854082d3151426e802c804b00942c64161804a34ba067c025019d057e012819482b300946c14131804a18ba094c0250b0501ae0eb806b0e7104961ef8474821f040c00c40e189b61a0a009c0870ad6075c00980c5021e12540f180e106b634940928129083a01cc02a891e82531f1c3f7825f06963212092c56b018a0d6c04381d70026043c692849503c603845e88129024a325a094c087092a15ac0f181d717a203141ad8013021e34940708549191a04961a5825f123d043e043810f024a1e2c2b5808703ae03140ae842d107104962b58087021e075c24a81e3018a0d6c3c5807302ba2d940868838821f15ac062835b1081004e07080870ad6031424a892d109a07640f1805504be004c5e840f78a62043a070c0e101ee15e423a40f7800a152417f40e1800a06a423780e0817f15242d4408789c609ac28584dd010e38843768d37017d03d62a4864c81e715245cc40ef970a10dc6468201198103ae211815c81d310b400240c5818a027a070c4e30e3a2b3206cc99711e625fc11f8018818b000c0ab800309ba00ce01980c5022103360858c68813f03344dc809f097a2572066c0cd0206200a066c0cd04f617f434c80d8819b03340e98850819b03344c08f17082e2662066c0cd135e027c4ae876d01e903667118540819b027c4ae80cd164a260204fc0d9013e26e42a2868f0bea000c4d781d71b5223d204fc4b7135e075c40180e110a212dc4d789b31cee17e43358d711cca0c8c4db89810ab22fa404f40e1896e26bc4d985d10cda17f477888f481b3200c20e8998819b075c06c80cd0ac212f44018ed91d2e257206cc9b91e96367440140cd83ae2664196880281872f5c34e8225190502260eb89bc810b26d447e8731134d020e790851309a901b600389be8033053c044880b00da1e4c3c880190bf219d40418092803300646df406d8032030c04287cd058201b408880cd0ab638ec5b480d8819b02143e680c3100205440668b691a42036640281d71441033614a8a1c80db02143e682c101860e8c0664019818602143e68089101603fc5de80190e86201407e806d0f260b04066cd511c72200414284ea8187053c13380850f9a02741608cf7018603fc044880b000620140e68bbd13ba0ffa061c14f0112202c001880508fe135c0e6847a811302143e686d90006201404480fd1b5217e433580b90f262d640aa87eb165e20042098bbd17d902e62e880928113000c06140878132382a042c0851002154c043880b0006201426b84590c7e158c306847f0112154c3fb80fd01c20f5433d8151101a1ea465e850b15cd0226044800310090226043880b0f26021440084591869021e04384dd1019021e07e808510020b240a884590cae1fda042c085000e2032042c14f0592099c176879304f21adc17482b30ab602143fb852d1a8611740aa8d510023004423a40858fd6044449e81550006202c26b88048107136475d4025804a1a3c092402581e618142f480b90106021c3ab80250dba2adc07b848b01de2bea012c0f30c0a02e401281cd010a03dc19d80ea810b03cc0eb80258c0a1d5c01283e50c0617d433380b9010a022413d827501fe13dc27c84ef01d203dc24f8cfb063e15843cc84430e0902e60948025019a02e455c40cd81b21a3c06640d98c0a036205cc6790d2202e2094c003019a1a3c30280f6824b009466281ec81e7181407985c9026103de3ab870881e71d5c38040ef8dba180c2fa85e9010a02240418087039a08b413a856109b213e438784431be20e6c38240e981e61c0206cc7570e1d033601280b9805a1512012c0b90252009436f8003019a1c9c0f6864f0bde1742066c0b90252009436f80cd09b612dc39340b98172009435e80b9004a000c37380850106068c0818c4d02d902e60e98003004a078c0448083010e02e45e780f717a502e601281e30112021c51d80d9017232046c086b918f502e60128a3b0171036625e80cc8173020c043839f13ea02e436180d102062d5a012c0e9004a036422c845b0e9903660668025085a11c422e80e901b2116438240d9819a0214044875701de182c07f865d16060f3c22280d8804b0334074808501120494216847108ba009432f84410e0a03bc06cc1030d99009606c81290b9e18340ac8757010a020c0b881a300490496042808902be171c69d8db9024a03a43ab870482bf057c094808501062b1c38d415f810a020c0b8813103461b1a092caab08860f543a540d981b204a439b80e90ed6021404480830ec60f5432a81a30db5036600180e90252021404380d90e421d9438282bd06e2181a06cc129010a022409280d90e3e) (q (ReplayFast.packedGroup 6 0x1ae0818b5080d300ac02e80330d66027a02cc84b1e6a207a015c02b0986019c002842d08260a9c00180590ff603f45d987e280b304440398103162e01641c1834680bb017400a89ad11e6099c0358b59176e26d202ec8f300ba000c4d6405d812612bc427402b80ba01a4015806b954e0362034c05d000601a4452897d04ca033202ec05d000601a4452828100c3040c3fd405d800600ac45489ad00ba26b45ac8ea313690176015884f017222a2015c005085a03d40338413005622644b8826500061f9419189908057001407a841300ba01843d08265000600ac3fd81d90071018602e800501ea019c209806100060574452405d800a10b407a8067082622443f18c4f00b9018622d84ec80bf000c3fd405d9b82046c2fd85bb0289012600189908017038c4e940018002002c0248bb10001012623c8385000100be1b480668003023401785010092114c0008579033e2b82000c05d0a36159c17e805f1eae0acc561820500010176280808d0092114c01783c3032607dc2728116809301840038061005e01741cd804880bb0174040805f00c200bc28e856708ce01ac2378387073e0cdc513807480d7017c02e84fd0a06159c17e86d5011e0a740414061812200bc1e18061071607dc570819d00ba017c28e84fd0a06159c28d812505fa1b54152806a80c300bc1e1805f0a3a1374030839c811b00bc04681990196112c57084dd183e1afa065c02f0332032c02f80748197147428085811e42354a02fc08100ba0d6c017845d0ace0bd42068d810472032c4ed8a9315022a3c6b28a7f150a017c1d7824505220a3451c8a89030e0562065c51d0a3602b401986b30115020628e8f5b1eba0186139807480bb0204030806700ba0d9c1b78af281030184033805d00522bba02ec06100ce27f41b1836913ee00a44f9402f8102032c02f80d106b6017428d8475005e29145208a4f14a60acc1d882f70796292431b824902bd00be28e8e05005e16040578074810303441ad805d15c6279c4fe8a0513a2280404083b106f227dc0328a8313d627546e183cb030a27bc31b82490261034657180618a36147c69280d100ce146c28f8433159d0176571851d00ba160417a806101aa146c28f897915da042c4e58a29040a289206ac51d0a3e035478b897281ab046428f803301aa33cc78b897a81ab13f428182c5054a01a2030c51d00ba09cc7ad82f500c2281456a8205156101862058ac913ee0814554405d95c614742b3851b00c201d46c08f5d047203540568033011601742058ac9040e27da06aca9908162a3a030c51b0a3a12fc0308ae30ace01d46c08f5d04722a5c1bf80d513b62a4c54c8a8114fe2a3c54680cb03120ec46a086271755035628e80448103032c06989e680eb0354040807513b503564f38a8104062a7a068c4331401023e28d82b314e63d5c09d808f0d4e28b2047ca4513d604d45394083823a2b62035c43b15b1019e06a826700d60344002811f033610b40418067011e36fc2f985fb0bfe19240798109054e37ec0a6410980d6066c08f842d1bf62202079c52d059a0a1a06ac06711a5034603389090106019c40788d28107019c089896880cf019c06a815b021201ac0028083058a152417d4083810603cc0eb80d10d62355a068c5f51b522352033c00300ce0342084c0f30a56020c0ab800301a2075c61d890b16ee2352079c0d50226020c4b6806782ae019c08a40838106044c46c82670006034423e80670d9237a418f85f30bfa066c07984fb128e0f543cc80c4810701ac0ad855917d2042404188bd0e2e0734035800301a211f429585590a3616041398da90bf217cc33585ff0b1235c439e83cf063e21cc1a08539120a0c641e983ff120104260a5855902b6058445e800301a2056c08981d71b5217e43358d71063e04240aa879682c32fa4035414b82960ba40ad811308e20554556414b800603440eb810980d610b4088808f0295020e001858102ee073400180d10a56056c0ab80670462066c0bc86fb0106117c1ea81610bea040408441618d6215b2084c47d0cce180c10a8e611b1235c421e810904d20c140b040838106233a0bcc1cd0a562dda041c39b010505de2ac8a1900d5056e001815701a205dc033815b08fa0ba403581d703c609bc08f81030cc230141c88549063e1c1c1d4417782ee01ac002842d000601ac002815700ce03440f181d702b6209c1378549021630120bbc15700ce208c001815b01a1055e2b0800301a2055c62b81d70cda17f4673827a82af000c06882670ac2315c0eb8e42825704ac5a1414d80d60fd44a0406b829a000c035402584920092035c0d100d6047a05cc265017239f20a6c00302ae05340ef890d12de235c0498279093905360a6883311ae05dc4ad874702f2053441982c1023e03444b5814d1066235c45381030bf236fa0bccb59128a3a345f68413165d053646b800302ee256c06884db03b205320bbc00302ee20cc06881d911ae36a405cc5f90cd602e20bbc1550006235c133896b176e03420b8c5491a4a30da0a5c5491809041634785f50de9025626e85370a7600cc049800302e2001c7408ddf029614842b58aa702160254506810510e2135c58e4095915a267c04a89ac8297000c00385370a7600cc0498ddf112a052c4c3417188fa120c4de414b8d0a15740a5416b8aae) (ReplayFast.packedGroup 6 0xc005800d001e24dc044802d003634e2016c00b11fa002c012cda90bf219ac62b8092801f000c00582e9001a009442e81d9001623f46d485f31a76001c0048151010a003c2798688804b002c47e80250016001c00480591319009637b850b0021002e0018033008a0094013800a804b00b40b4868f0c86012c01280690a662392034c169020a0092022c003008a01a40e9804b1c0e09ec2fe869902d101a60228003009620ec78b841710850116001802d87e61d02012c04b131201a4077400b800600940b4868f0bea019c0058033005a0114005853d01f501160b486950ce61a3c2fa804b020609ec0e9804510aa1e94429402d82d21a3c2fa804b100e022c73b402587e6002c0b4802d1e2e012c34785f510763bc446f400b8096002c01988070096268439d88f88017002c16080331ba61704359845d169d002e6e2868d19e2148c019804b00c20024230874106b6374c35982e11cf6035c0c5804f0136002c4f18759004901a627488de8057138c003802b1c42382c16180990d7d018e02880ee80b70284027405788b20022025c1d702d21a3c2fa853d1b523984081814e807f0d240044035882a019a006c035130e042c22d803f001900d6025893100ae00242e2803480af23dc00c8103007e099c02b89bf0a9e116469e403583c601ec47b8019020636fc69a803f00ae26fc2a7863f0576019c01a807317622c42025c04b00af006408180571262068c003803f001216bc47b4059812a036a02bc4dd003626f447b80930182215a025c2e911ee21ec2438804806b00641f980670cb601cc025807b03c6015c00483d91e9200d44cf841d16ca1a844084057886a23dc68181511675012e1f9865b00961cfc160806111ee3ca40a88008809700641f9806700e6196c159899f083a2e2c35089ff074100fe402803f11ee002408185611b7e054423485f30bf6068c69d8db90b9a24c455e8173044e267c42b8bc300361e8a01fc04b100a040c2ad806d000e23dc6df85f50c2a2bf4498873f007e005a025c8050ac2261c47b823f133d003658e88f68003000c0318549000210c4033842d010e3c6c52181e30222031c05a8c368003018c006843100ce10b4043804b1ade000441886a100ae0aa46928171016a031a02bc0a508e9000629b857b0aae00040f58daa8003001c031842d0a6e0034000804b1ade0aa42548b788097018c21880670a9234942d48a6708e90036031854900960b6c69b8063085a001c29b855701ba00343538057094a016202bc04b0a2a0b6c031842d086214dc15084470d4e0d0c02c404b80c610c429b8d37085a021c0038557009615246b7805b001a2de2025c5570a6e018c218842d009615ec6928067000e02fc02b8059051600e403e801d07c50166031843100ce14dc2bd8d25017e387c043842d0aae0d1c6e6805901861e1a02cc75d0b16016202bc0630862019c6928745017d012e0338b8f00ae0d54770804b017d018e043800702c50156001892103ae015403189270d4a099c460406380aa2484034800900d6018c077842d0de20c7c059406b81fe1b4c07781070f8901a603481030f8901a6490806301de10b421a805503ae01a426b80b3124a0c7c26e879680d324843a7805480c7075c3e280eb097a019a000c00102d50036000800c80c3000471d405f80020bca011c00100450176000829280b300043fa4057800203c2028c0011a41013e00085688073000428c402b80023c1a013c00105dd004e2d480668013002402f8009004e006401587c70026027c2a784bd00721ff4070847d025501261918066804f009c00480fc804f009c00187fb0013002403380c50ad62c940288049009d0146027800900d60312027c00900ce12f400480c5005624bc0d181031b6e23ca004c02b0012040c027892f0346265c20e8c3c809f0f04213804f00a2068c5e585430d1e1a5c2fa85bb06150146015805c809f109c1e08103005605a4256868f0d2e199c2e485f5117639842dd81011cea076c02781a31185013e0a38149028601c40278129064215840ba816f012e060403b859c809f16842e181ad02da06040a9404980061bac4be400980b201840248b0307ba000c0048d7308e10026015804906b6018402c810d04a61ca4081847103ee004c004899080930d6c0308059021a0adc0288049013e004c27284e30006264401a86931bee09f2024c05900c20144024802b06b6043403481a30ad6000c34980730f362d9439481d7006a07dc031899080931074030835b00b20434081807300aa178c024804f00ae000c4c881d701660d7c5af404982060c7c059804880d30184015806900de107448f406f856e00ac391805906b60434039806f07f2013c02b8b6503ae074c4958277104901be15b802b152a0cec5b281d7125501a6030810300b20d6c015891f021a0022030c111020601641ad802b000601cc030842301de25f40d18013013e36dc46e40618c9a2c8a02cc02b082610b402c81a301de057402ec00312550166015842d0222040c2a4835b17ee1ca402c8b1713e201e4072834680b30d6c0378d27141e30da015c06100560174019809f000601640b4868f0bea390477888ec80c301a400a802b00ba00cc04f88ed00c237aa034c001058233a4034845d00560174019809f0a4605a43478471148e104c4788f090ffd))) (q (ReplayFast.packedGroup 6 0xac01d8e1f13da0134061823b0f0d0046005800d022200ac008800b001a044400a8c23003600ac3ce8357002d0056005800d022200ac00d802900222c5c00a801b0016003401481110056004400bc017001100a663580a3059600b2005c00b0c9a002401780370052023c66b402f807200bc0228b82807333440308b8a806f020c0378b8a800b00145a94035800a1aba003c3f5000d00ce14b8006805b0014365402b8862001a012c539000d008600282e2803315240034009800e12f40048cdd0042006466a40218042039c5c440218012337402d8d5b199d0066031805717123bd46674009800a002400c8c29001a00843948357008e3352010c00d003230a4004804708ea290c66a40198222003621680068013001c006800900320b3c52b80928013001c0108c73031e00645c48a83147a049c2d38c2901f204fc66e842d000e14e456f827100720084639800d003211bc004805113ea020425283428043003400c8b89028204ec3a48cdd1852010c07680131ae627d454186a700a202ec01f8b8f06a50036006800680330064639802119ba04dc09e8c530d5230a2010c0070042006421780250122044461440258b6a1aa454180948043006432d807d00fe30a400e80a7024e024200cc00714ce0036218800719ba18040068c291ba2314c09b8139171237b4639400d827a04fc0998c731712037c6294001800a11c423c8359001a064c00380050e521a6c0008037004a2c6a002c00701ea00140034015805230940308c2880233bd403f807d184a30a4055802100ce0d4c6134005802a04440088bb1000a30a46928017962e01bc613401581d2001a007cd5b198e0184665400b897a001e00184bf07e6000c00380150016078c0428017002204445118c0b009e017c17c8c0718062fd423c80d306f2022c604863700ca0ebc067400b8016001c00a809c8017000c0468007002204446024007800e003c03880770031001e003801b001e01ec005804b00a600ca005c00f0016042c00c400b803601ec003800f00f218fc0018d3519fa002a007c01b007a000c00584db001e01b4035802b006a00b2015c00b09b61584016800b00920fac32386730a5a021c23e8054801f000c00584d7001e1564020801b007a136c00a8087016e099c5c880590056012c03a87ce80b301243f24041803600f4001800b0ac2021c019807308fa02dc0208049006a0fac32084b080ab0104258403d8036000c00584db007a00b4035852d00da135c007855d042a1ac42ed856d012e117459c403d8006002c26b800f0ac20154019806900e6023404f81210be60c7c69d8097007a0e8202ac0150006002c2ae808700aa0164052804a80ab02b40448054815b000c00584d7001e157405280750d9215c418f8096814b099c1e8864b0de9027e6d4807904f5026e028879500de3364631843919a5026604c8b8300de333204cc06700c22e1204bc025074102565ed8c6502ce30a2049cc5319ba04e409b8b891b5a31ca047c045170902066678b890102335203cc10b006501460478cda8033001c58e40118032024c00880510032000c03c80b503c62ec40028c8f16b634940378c8c800b152400240118032024c008855700320254533807f03fe11d204ac079000a1524050409381ea01e200cc0e900310246629812f18e5023e66f843918c902360eb800a81170d6c1e6406786ba019a041c36300cd02061b0806680df0d94033406386ce019a030c36b00cd016e1b6806680af0d7c033404586de019a020c34b00cd00de21a846c8013113c004402788aa0022012c39b001100462ad8008801b006c6e94007803600341f98067000e021c2b080b70006002c02b801100d603dc02c4011810e004422e856d0d62199c52380251cc500461ec84750eee0d2456b838914f21ad4007400780ae021c003800d016e0fcc0aa80110106003c0438003001629bc523867080230554007800d010e000c030800b002211745238dd6801b003401b800f03ae009a01bc49501020e6c0aa83a1150e0e92013c027010211fc22d8033006e03bc03a868902ca17da01bc0330ab60ba4263802b80c601b2013c081000e116c02540258e56003a00dc01b0002009c016800709ba009400d80010006002c007847f148e19c4043853109620d2c033837f0742021424640278002000c00584dd001e009c0ec8c870bf219ac7324027800200660818018803713740008557009e09ac285801b002202542bd402588e2142c21f401b802a064467184dd0055005600d8015097d006e00d8027001d006e00a800b058200943b7801b1e85009601283c308ea00941de803705ee0b0406b805a806f00dc028402587e613046c682d71e26009412a8af9016202543624025802a363426082d70b7e09cc6ff805080370834020400f801e009400d806f008a0226164848700310036001800b8016003200cc00b0031021e0058092810b002c05640838016125a040c00b154d01ee0058da280f3002c5de407780163d8203ac00b1ddd01ce00588e880e3002c463406f801624da036c00b107901ae005886080d3002c47f4059801626aa025c00b131d011600588fc8067002c470402d8016211a012c00b138d006e005801b11fa0094004810f02a211a42ec8932804b156c028801b801623f442e80031a7200340ec8024801f) (q (ReplayFast.packedGroup 3 0xac00680050006004a002c00b00560034050835706aa15f4007805d0009000e004800b005600340018007145600445bc400f801600ac00680a1001e0d5a008c0031ea602ba002c009004a02ec00280230535003e00480bd000a00ca006c00900fe01f405480a7003e00746fb812700420a6a004c00b00560034007800d001618c400487671e3e3a6404c80430b4e00441cf88ae8023026c013400f86aa0d5c01880bb0259003600a800b0056006c00680e706ae1e740078b80801b002c00680110146196400a802b002e00a40238cc903e60322014c00b001a044400d81231522358401a40178016003400880a30cb2) (ReplayFast.packedGroup 0 0x400c801b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22202 : (runProg 6 (evenMask 217) (s22202,get4 s22202 0) p22202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h76 h78 h84 h88 h90 h93 h102 h104 h107 h112 h115 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s22202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4881 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z971 20),Z6014,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2188 u110 110),Z7082,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3579⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z5444,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1358,(R Z6358 u88 88),Z1358,Z1358⟩,⟨(R u57 Z2515 57),Z7506,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3830⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z5588,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1659,(R Z6680 u104 104),Z1659,Z1659⟩,(R u121 Z2952 121),(R Z4383 u93 93)⟩,⟨⟨(R u7 Z716 7),Z5767,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1859,(R Z6839 u28 28),Z1859,Z1859⟩,Z3319,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5234 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z6114,Z1077,Z1077⟩,⟨Z2256,(R (R Z7123 u88 88) u104 104),Z2256,Z2256⟩,Z3635⟩,⟨⟨(R u7 Z317 7),(R Z5479 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,(R Z6408 u88 88),Z1391,Z1391⟩,⟨(R Z2585 u58 58),(R Z7584 u88 88),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3874⟩,⟨⟨Z518,(R Z5619 u107 107),Z518,Z518⟩,⟨Z1715,(R Z6743 u104 104),Z1715,Z1715⟩,Z3018,Z4439⟩,⟨⟨Z758,(R Z5806 u107 107),Z758,Z758⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6884,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,Z3375,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5277 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6190 u88 88),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2319,Z7202,Z2319,Z2319⟩,Z3707⟩,⟨⟨Z334,(R (R Z5512 u93 93) u107 107),Z334,Z334⟩,⟨(R u126 Z1541 126),Z6484,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2719,(R (R Z7690 u28 28) u88 88),Z2719,Z2719⟩,(R Z4002 u76 76)⟩,⟨⟨Z564,(R Z5667 u115 115),Z564,Z564⟩,⟨Z1758,Z6775,Z1758,Z1758⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4494 u115 115)⟩,⟨⟨(R u65 Z849 65),(R Z5864 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6924,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3443,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5312,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1194 20),(R Z6256 u28 28),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2415,(R Z7322 u28 28),Z2415,Z2415⟩,Z3756⟩,⟨⟨(R u1 Z396 1),(R Z5549 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1602 u93 93),(R Z6560 u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u120 (R u119 Z2855 119) 120),(R Z7798 u104 104),(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,Z4206⟩,⟨⟨(R u14 Z653 14),Z5696,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1822,Z6800,Z1822,Z1822⟩,(R u62 Z3191 62),(R Z4618 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5978,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z7040,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3510,(R (R Z4859 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4896 u76 76) u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z6030,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2204,Z7088,Z2204,Z2204⟩,Z3594⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5449 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),Z6366,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2525 57),(R (R Z7517 u88 88) u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3841⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z5593 u115 115),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u1 Z1672 1),Z6718,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2956 121),(R Z4399 u93 93)⟩,⟨⟨(R u7 Z723 7),Z5778,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R (R Z6843 u28 28) u104 104),Z1871,Z1871⟩,Z3327,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5249 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z6126 u88 88),Z1088,Z1088⟩,⟨(R Z2264 u48 48),(R (R Z7132 u28 28) u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3647⟩,⟨⟨(R u71 Z321 71),Z5486,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6422,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u116 Z2602 116),(R Z7591 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3878⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5624 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1738 u38 38),Z6750,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u57 Z3022 57),(R Z4450 u115 115)⟩,⟨⟨(R u112 Z804 112),(R Z5813 u107 107),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6888,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,Z3385,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5284 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),Z6198,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2334,(R Z7217 u28 28),Z2334,Z2334⟩,Z3713⟩,⟨⟨(R u7 Z339 7),(R Z5520 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1557,(R Z6506 u88 88),Z1557,Z1557⟩,⟨(R Z2743 u55 55),(R Z7734 u28 28),(R Z2743 u55 55),(R Z2743 u55 55)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z572 u28 28),(R Z5672 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1770,(R Z6783 u28 28),Z1770,Z1770⟩,(R u116 Z3117 116),(R Z4554 u107 107)⟩,⟨⟨(R u65 Z856 65),Z5956,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6938,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,Z3452,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5422 u93 93) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z6276 u104 104),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u112 Z2435 112),(R Z7400 u88 88),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3778⟩,⟨⟨(R u1 Z404 1),(R (R Z5557 u93 93) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1606,Z6592,Z1606,Z1606⟩,(R u57 Z2938 57),Z4247⟩,⟨⟨(R u14 Z663 14),(R Z5701 u115 115),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1829,(R Z6807 u88 88),Z1829,Z1829⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z4643⟩,⟨⟨(R Z915 u90 90),(R Z5988 u88 88),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2151,(R Z7048 u104 104),Z2151,Z2151⟩,Z3528,(R Z4864 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5210,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,Z6052,Z1038,Z1038⟩,⟨Z2212,(R Z7097 u28 28),Z2212,Z2212⟩,Z3613⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5465,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1375,Z6380,Z1375,Z1375⟩,⟨(R u121 Z2551 121),Z7539,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3860⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z5608 u107 107),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1694 65),Z6734,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2960 121),(R Z4415 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5790 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1897,Z6856,Z1897,Z1897⟩,Z3341,(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z6144,Z1107,Z1107⟩,⟨(R u112 Z2285 112),(R Z7147 u104 104),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3663⟩,⟨⟨(R u71 Z326 71),(R Z5499 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6438,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2634 u52 52) u55 55),Z7605,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3882⟩,⟨⟨Z548,Z5641,Z548,Z548⟩,⟨Z1746,Z6756,Z1746,Z1746⟩,(R u57 Z3032 57),Z4462⟩,⟨⟨(R u1 Z817 1),(R Z5830 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z6892,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5291,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R Z6216 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2345 u110 110),(R Z7248 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3725⟩,⟨⟨(R u7 Z343 7),(R Z5526 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1584,(R (R Z6516 u88 88) u104 104),Z1584,Z1584⟩,⟨(R u119 Z2758 119),(R Z7744 u28 28),(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R (R Z4030 u76 76) u115 115)⟩,⟨⟨(R u14 Z609 14),(R Z5678 u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1791,(R Z6788 u104 104),Z1791,Z1791⟩,(R u62 (R u57 Z3129 57) 62),Z4582⟩,⟨⟨(R u26 Z873 26),Z5962,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2086 57),(R Z6949 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3469,(R Z4839 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5429 u93 93),Z159,Z159⟩,⟨(R u121 Z1277 121),(R Z6308 u88 88),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R Z7437 u88 88),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩,Z3786⟩,⟨⟨(R u65 Z421 65),(R Z5562 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6632,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z2942 57),(R Z4351 u115 115)⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5753 u107 107),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1844 u52 52),Z6811,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z3234 u64 64),Z4679⟩,⟨⟨(R u20 Z924 20),Z5996,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2161 u58 58),Z7061,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3550,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5221,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,(R Z6084 u104 104),Z1072,Z1072⟩,⟨Z2246,Z7103,Z2246,Z2246⟩,Z3619⟩,⟨⟨(R u102 Z289 102),(R Z5473 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1387,Z6390,Z1387,Z1387⟩,⟨Z2579,(R Z7557 u104 104),Z2579,Z2579⟩,Z3864⟩,⟨⟨Z493,Z5613,Z493,Z493⟩,⟨(R u65 Z1701 65),Z6739,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2964 121),Z4430⟩,⟨⟨(R u71 Z746 71),(R Z5795 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1903 102),Z6865,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3355,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5269,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6178,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2310,Z7155,Z2310,Z2310⟩,Z3690⟩,⟨⟨(R u71 Z330 71),Z5505,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1469 u30 30),Z6460,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7614,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z3895 u76 76)⟩,⟨⟨Z555,Z5652,Z555,Z555⟩,⟨Z1752,Z6764,Z1752,Z1752⟩,(R u121 Z3048 121),Z4474⟩,⟨⟨(R u65 Z840 65),Z5837,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2016 71),(R Z6896 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3430,(R (R (R Z4821 u76 76) u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5302,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6240,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7297 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3737⟩,⟨⟨(R u71 Z365 71),(R Z5531 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1589,(R Z6534 u28 28),Z1589,Z1589⟩,⟨(R u62 Z2781 62),(R Z7751 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4044 u76 76)⟩,⟨⟨(R Z647 u78 78),Z5683,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6795 u88 88),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4597 u107 107)⟩,⟨⟨(R u26 Z882 26),Z5972,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u121 Z2115 121),(R (R Z6982 u28 28) u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503,(R (R Z4844 u76 76) u115 115)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5435,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6340,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),Z7494,(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩,Z3805⟩,⟨⟨(R u65 Z428 65),(R Z5576 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1644,Z6644,Z1644,Z1644⟩,(R u57 Z2947 57),(R Z4371 u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5759 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 Z1852 116),(R (R Z6829 u28 28) u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u119 Z3257 119),(R Z4703 u115 115)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6004,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z2183 u110 110),Z7074,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3568,(R (R Z4875 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4882 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),Z6016,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2194,(R Z7084 u88 88),Z2194,Z2194⟩,Z3589⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5445 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1359,(R Z6360 u88 88),Z1359,Z1359⟩,⟨(R u57 Z2518 57),(R (R Z7512 u28 28) u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3833⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z5589 u107 107),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2953 121),(R Z4390 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5774 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1860 116),(R Z6840 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3321,(R (R Z4770 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5235,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z6116,Z1079,Z1079⟩,⟨Z2257,(R Z7128 u28 28),Z2257,Z2257⟩,Z3641⟩,⟨⟨(R u71 Z318 71),(R Z5480 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,(R Z6410 u28 28),Z1392,Z1392⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7588 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3875⟩,⟨⟨Z519,(R (R Z5620 u107 107) u115 115),Z519,Z519⟩,⟨Z1726,Z6744,Z1726,Z1726⟩,(R u57 Z3019 57),Z4440⟩,⟨⟨(R u14 Z770 14),(R (R Z5809 u107 107) u115 115),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6885,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z3380,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5279 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R Z6192 u88 88),Z1129,Z1129⟩,⟨Z2320,(R Z7204 u88 88),Z2320,Z2320⟩,Z3708⟩,⟨⟨(R u7 Z335 7),(R Z5513 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R Z6494 u28 28) u88 88),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2738,(R (R Z7707 u88 88) u104 104),Z2738,Z2738⟩,(R Z4003 u76 76)⟩,⟨⟨(R Z569 u28 28),Z5668,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1762,Z6779,Z1762,Z1762⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4495 u115 115)⟩,⟨⟨(R u65 Z851 65),(R Z5865 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6925,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3445,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5418 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1206 u56 56),Z6260,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u112 Z2429 112),(R Z7355 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3763⟩,⟨⟨(R u1 Z398 1),(R (R Z5551 u93 93) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1603 u93 93),Z6576,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u120 (R u119 Z2859 119) 120),Z7799,(R u120 (R u119 Z2859 119) 120),(R u120 (R u119 Z2859 119) 120)⟩,Z4208⟩,⟨⟨(R u14 Z654 14),Z5697,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1823,(R Z6801 u104 104),Z1823,Z1823⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4619 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5980,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2131 u107 107),(R Z7043 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3512,(R Z4860 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4899 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6032,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2207,(R Z7090 u104 104),Z2207,Z2207⟩,Z3595⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5450,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,Z6368,Z1368,Z1368⟩,⟨(R u121 Z2538 121),(R Z7518 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3854⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z5594,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u1 Z1674 1),Z6727,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2957 121),(R (R Z4403 u93 93) u115 115)⟩,⟨⟨(R u7 Z725 7),(R Z5781 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,(R Z6844 u28 28),Z1888,Z1888⟩,Z3333,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5250,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z6128 u88 88),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u112 Z2279 112),(R Z7133 u28 28),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3651⟩,⟨⟨(R u71 Z322 71),Z5487,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6424,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2611 u118 118),(R (R Z7592 u28 28) u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3879⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5626,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u102 Z1739 102),Z6751,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u57 Z3029 57),(R Z4451 u115 115)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5816 u107 107),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1977,Z6889,Z1977,Z1977⟩,Z3386,(R Z4812 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5286,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z6208,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,(R Z7222 u104 104),Z2336,Z2336⟩,Z3715⟩,⟨⟨(R u7 Z340 7),(R Z5522 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,(R Z6508 u88 88),Z1560,Z1560⟩,⟨Z2744,(R (R Z7736 u28 28) u104 104),Z2744,Z2744⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z599,(R Z5674 u107 107),Z599,Z599⟩,⟨Z1773,Z6785,Z1773,Z1773⟩,(R Z3120 u128 128),(R Z4555 u107 107)⟩,⟨⟨Z859,Z5958,Z859,Z859⟩,⟨(R (R Z2055 u48 48) u56 56),Z6939,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3454,(R Z4834 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5423 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6284,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u112 Z2437 112),(R Z7412 u88 88),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3780⟩,⟨⟨(R u1 Z405 1),(R (R Z5558 u93 93) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1614,Z6602,Z1614,Z1614⟩,(R u57 Z2939 57),Z4318⟩,⟨⟨(R u14 Z667 14),Z5703,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1831,(R Z6808 u28 28),Z1831,Z1831⟩,Z3211,Z4647⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5990 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2157 u58 58),Z7049,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3530,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5212,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,Z6056,Z1044,Z1044⟩,⟨Z2242,Z7099,Z2242,Z2242⟩,Z3614⟩,⟨⟨Z247,Z5469,Z247,Z247⟩,⟨Z1381,(R Z6382 u104 104),Z1381,Z1381⟩,⟨(R Z2556 u115 115),(R Z7541 u104 104),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3861⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5609,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),Z6735,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2961 121),(R Z4419 u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R Z5791 u107 107) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1899 102),(R Z6858 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3351,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z6152 u104 104),Z1108,Z1108⟩,⟨(R (R Z2292 u76 76) u107 107),Z7152,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3665⟩,⟨⟨(R u71 Z327 71),(R Z5501 u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6440,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z7607 u104 104),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3883⟩,⟨⟨Z550,Z5642,Z550,Z550⟩,⟨(R u102 Z1749 102),Z6757,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u57 Z3033 57),Z4463⟩,⟨⟨(R u1 Z823 1),(R Z5831 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3424,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5298 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),Z6222,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2346 u110 110),(R (R Z7252 u28 28) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3732⟩,⟨⟨(R u7 Z344 7),(R (R Z5527 u93 93) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1585,(R Z6518 u88 88),Z1585,Z1585⟩,⟨(R u119 Z2761 119),(R Z7748 u28 28),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R (R Z4031 u76 76) u115 115)⟩,⟨⟨Z625,(R Z5679 u107 107),Z625,Z625⟩,⟨(R Z1813 u107 107),Z6789,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 (R u57 Z3130 57) 62),Z4583⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5964,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u57 Z2089 57),Z6953,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471,(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5431,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u26 Z1296 26),(R Z6310 u28 28),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R Z7448 u28 28) u104 104),(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,Z3789⟩,⟨⟨(R u65 Z422 65),(R Z5564 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1633,(R Z6634 u104 104),Z1633,Z1633⟩,(R u57 Z2944 57),Z4354⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5755 u107 107),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1846,(R Z6813 u104 104),Z1846,Z1846⟩,(R (R Z3235 u55 55) u64 64),Z4686⟩,⟨⟨(R u20 Z926 20),Z5998,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2162 u58 58),(R Z7063 u104 104),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3563,(R (R (R Z4871 u76 76) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5222 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u93 93),Z6092,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2250,Z7111,Z2250,Z2250⟩,Z3620⟩,⟨⟨(R u102 Z292 102),(R Z5475 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1388,Z6392,Z1388,Z1388⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7568 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3866⟩,⟨⟨Z503,Z5615,Z503,Z503⟩,⟨(R u65 Z1703 65),Z6740,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u121 Z2992 121) 126),Z4431⟩,⟨⟨(R u71 Z748 71),(R (R Z5802 u107 107) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1905 102),Z6870,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3359,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5271,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z6180,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2313,(R Z7163 u104 104),Z2313,Z2313⟩,Z3691⟩,⟨⟨(R u71 Z331 71),Z5508,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1470 u30 30),Z6468,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2706 116),(R Z7623 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z3939 u107 107)⟩,⟨⟨Z557,(R Z5663 u107 107),Z557,Z557⟩,⟨(R u102 Z1755 102),Z6765,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z3057 121),(R Z4478 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5855 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),Z6897,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3437,(R (R Z4822 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5305 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6244,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7299,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3738⟩,⟨⟨Z387,(R (R Z5542 u93 93) u107 107),Z387,Z387⟩,⟨Z1598,(R Z6544 u28 28),Z1598,Z1598⟩,⟨(R u62 Z2790 62),(R (R Z7754 u28 28) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4047 u76 76)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z5685,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1818,(R Z6796 u28 28),Z1818,Z1818⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4603 u107 107) u115 115)⟩,⟨⟨(R u26 Z884 26),Z5974,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u121 Z2117 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505,(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5437,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6350,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2507,Z7495,Z2507,Z2507⟩,Z3806⟩,⟨⟨(R u65 Z430 65),(R (R Z5579 u93 93) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6656 u104 104),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R (R u57 Z2948 57) u58 58),(R Z4373 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5760 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1853,(R Z6832 u88 88),Z1853,Z1853⟩,(R Z3260 u128 128),(R Z4704 u115 115)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6008,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z2185 u110 110),Z7075,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3569,(R Z4877 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4892 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),Z6018,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2196,(R Z7085 u28 28),Z2196,Z2196⟩,Z3591⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5446,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),(R Z6362 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2521 57),(R Z7515 u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3835⟩,⟨⟨(R u14 Z453 14),Z5590,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u1 Z1666 1),Z6715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2954 121),(R Z4391 u93 93)⟩,⟨⟨(R u7 Z720 7),Z5775,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1864 116),(R Z6841 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3323,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5239,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z6118,Z1082,Z1082⟩,⟨Z2258,(R Z7129 u28 28),Z2258,Z2258⟩,Z3642⟩,⟨⟨(R u71 Z319 71),Z5482,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,(R Z6412 u28 28),Z1393,Z1393⟩,⟨(R u116 Z2589 116),(R Z7589 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3876⟩,⟨⟨(R Z540 u76 76),(R Z5621 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1734 u38 38),Z6745,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z3020 57),Z4446⟩,⟨⟨(R Z783 u48 48),(R (R Z5810 u107 107) u115 115),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6886,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,Z3382,(R (R Z4808 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5280 u107 107) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z6194 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2321,Z7211,Z2321,Z2321⟩,Z3710⟩,⟨⟨(R u7 Z337 7),(R Z5515 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1553,(R (R Z6496 u28 28) u88 88),Z1553,Z1553⟩,⟨(R Z2740 u55 55),(R (R Z7723 u88 88) u104 104),(R Z2740 u55 55),(R Z2740 u55 55)⟩,(R Z4010 u76 76)⟩,⟨⟨(R Z570 u28 28),Z5670,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1765,Z6780,Z1765,Z1765⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4506⟩,⟨⟨(R u65 Z853 65),(R Z5868 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6927 u104 104),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3446,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5419 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6268,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u112 Z2430 112),(R (R Z7357 u28 28) u104 104),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3775⟩,⟨⟨(R u1 Z401 1),(R (R Z5553 u93 93) u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1604,Z6580,Z1604,Z1604⟩,⟨(R u120 (R u119 Z2860 119) 120),(R Z7808 u104 104),(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,Z4230⟩,⟨⟨(R u14 Z656 14),(R Z5698 u115 115),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1825,Z6802,Z1825,Z1825⟩,(R u126 Z3199 126),Z4627⟩,⟨⟨(R Z913 u84 84),Z5984,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2136,Z7045,Z2136,Z2136⟩,Z3519,(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4903 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z6040,Z1023,Z1023⟩,⟨Z2209,Z7091,Z2209,Z2209⟩,Z3596⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5453,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,Z6370,Z1372,Z1372⟩,⟨(R u121 Z2542 121),(R Z7524 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3858⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z5596,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1689 65),Z6731,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2958 121),(R Z4406 u93 93)⟩,⟨⟨(R u71 Z733 71),Z5784,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1893 u38 38),(R Z6845 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3337,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R Z6130 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u112 Z2280 112),(R Z7134 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3656⟩,⟨⟨(R u71 Z324 71),Z5497,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6428,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2629,(R Z7593 u28 28),Z2629,Z2629⟩,Z3880⟩,⟨⟨(R Z545 u107 107),(R Z5627 u115 115),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u102 Z1743 102),(R Z6753 u88 88),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z3030 57),Z4454⟩,⟨⟨Z811,Z5826,Z811,Z811⟩,⟨(R u7 Z1981 7),(R Z6890 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5287 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),Z6212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2342 u110 110),(R (R Z7243 u88 88) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3716⟩,⟨⟨(R u7 Z341 7),(R (R Z5523 u93 93) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1566,(R Z6512 u88 88),Z1566,Z1566⟩,⟨(R Z2745 u55 55),(R Z7741 u28 28),(R Z2745 u55 55),(R Z2745 u55 55)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u14 Z602 14),(R (R Z5675 u107 107) u115 115),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1787,Z6786,Z1787,Z1787⟩,Z3124,Z4559⟩,⟨⟨Z864,Z5959,Z864,Z864⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R Z6941 u104 104),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,Z3456,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5425 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1248 57),Z6300,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2453 u107 107),(R Z7413 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3783⟩,⟨⟨(R u65 Z415 65),(R Z5560 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6604,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2940 57),Z4322⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z5704,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1833,Z6809,Z1833,Z1833⟩,(R (R Z3232 u55 55) u64 64),Z4648⟩,⟨⟨Z917,(R Z5992 u28 28),Z917,Z917⟩,⟨(R Z2159 u58 58),(R Z7058 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3531,(R Z4867 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5213 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z6060 u88 88),Z1049,Z1049⟩,⟨Z2244,Z7100,Z2244,Z2244⟩,Z3615⟩,⟨⟨(R u14 Z264 14),Z5471,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1384,(R Z6384 u104 104),Z1384,Z1384⟩,⟨Z2560,(R Z7547 u104 104),Z2560,Z2560⟩,Z3862⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5611,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R Z6737 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2962 121),Z4422⟩,⟨⟨(R u71 Z742 71),(R Z5792 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1900 102),Z6859,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3352,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5257,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,Z6172,Z1110,Z1110⟩,⟨Z2295,(R Z7153 u104 104),Z2295,Z2295⟩,Z3670⟩,⟨⟨(R u71 Z328 71),(R Z5502 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,(R Z6452 u88 88),Z1461,Z1461⟩,⟨(R Z2637 u52 52),Z7608,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3885⟩,⟨⟨Z551,(R Z5645 u115 115),Z551,Z551⟩,⟨(R u102 Z1750 102),(R Z6759 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u57 Z3034 57),Z4466⟩,⟨⟨(R u1 Z825 1),Z5833,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3425,(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5299,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6224,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2347,(R Z7253 u28 28),Z2347,Z2347⟩,Z3733⟩,⟨⟨(R u71 Z361 71),(R Z5528 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1586,(R Z6522 u88 88),Z1586,Z1586⟩,⟨(R Z2770 u118 118),(R (R Z7749 u28 28) u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4042 u76 76)⟩,⟨⟨Z638,Z5681,Z638,Z638⟩,⟨(R (R Z1815 u107 107) u115 115),Z6793,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R u62 (R u57 Z3131 57) 62),Z4587⟩,⟨⟨(R u20 Z877 20),Z5966,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u57 Z2095 57),(R Z6961 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472,(R Z4841 u76 76)⟩⟩,⟨⟨⟨Z163,Z5433,Z163,Z163⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6316,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z7449 u28 28),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩,Z3801⟩,⟨⟨(R u65 Z424 65),(R Z5565 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1635,(R Z6636 u104 104),Z1635,Z1635⟩,(R u57 Z2945 57),Z4356⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5756 u107 107) u115 115),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u116 Z1847 116),Z6814,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u119 Z3254 119),Z4687⟩,⟨⟨Z943,Z6000,Z943,Z943⟩,⟨Z2164,Z7068,Z2164,Z2164⟩,Z3564,(R (R Z4872 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5223 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u93 93),Z6108,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2251,(R (R Z7118 u28 28) u88 88),Z2251,Z2251⟩,Z3632⟩,⟨⟨(R Z294 u78 78),(R (R Z5476 u107 107) u115 115),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1389,Z6404,Z1389,Z1389⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R Z7578 u28 28) u88 88),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3868⟩,⟨⟨Z514,Z5616,Z514,Z514⟩,⟨(R u65 Z1704 65),Z6741,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4434 u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z5803 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1923,(R Z6874 u104 104),Z1923,Z1923⟩,Z3372,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6184,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2316,(R Z7192 u28 28),Z2316,Z2316⟩,Z3696⟩,⟨⟨(R u71 Z332 71),(R Z5509 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1471 u30 30),Z6472,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7633 u28 28) u88 88),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z3983 u76 76)⟩,⟨⟨Z559,Z5664,Z559,Z559⟩,⟨(R u102 Z1756 102),(R Z6769 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3071,(R Z4480 u107 107)⟩,⟨⟨(R u65 Z845 65),Z5858,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6898,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3439,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨Z88,Z5308,Z88,Z88⟩,⟨(R u20 Z1183 20),Z6248,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2401,Z7300,Z2401,Z2401⟩,Z3739⟩,⟨⟨(R u1 Z389 1),(R Z5543 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u93 93),(R Z6548 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u120 (R u119 Z2853 119) 120),(R (R Z7759 u28 28) u104 104),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,(R Z4199 u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5686,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1819,Z6798,Z1819,Z1819⟩,(R u62 Z3181 62),(R Z4614 u107 107)⟩,⟨⟨Z897,Z5975,Z897,Z897⟩,⟨(R u121 Z2119 121),Z7038,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3508,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5439,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1341,Z6352,Z1341,Z1341⟩,⟨(R u57 Z2509 57),Z7497,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3809⟩,⟨⟨(R u65 Z431 65),(R Z5582 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6664,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,(R u121 Z2949 121),(R Z4374 u93 93)⟩,⟨⟨(R u7 Z713 7),Z5762,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1854 116),(R Z6833 u88 88),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3317,(R Z4707 u115 115)⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z6010 u104 104),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z2186,(R Z7077 u104 104),Z2186,Z2186⟩,Z3570,(R (R Z4878 u76 76) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4893 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),Z6020,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2198,Z7086,Z2198,Z2198⟩,Z3593⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5448,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),(R Z6364 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2522 57),(R Z7516 u88 88),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3837⟩,⟨⟨(R u26 Z456 26),Z5592,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1668 1),Z6716,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2955 121),(R Z4392 u93 93)⟩,⟨⟨(R u7 Z722 7),Z5777,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1866 u104 104),(R Z6842 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3326,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1086,Z6120,Z1086,Z1086⟩,⟨Z2262,(R Z7130 u28 28),Z2262,Z2262⟩,Z3645⟩,⟨⟨(R u71 Z320 71),Z5484,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1427,Z6416,Z1427,Z1427⟩,⟨(R u116 Z2590 116),(R Z7590 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3877⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5623 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1735 u38 38),Z6749,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3021 57),Z4447⟩,⟨⟨(R u112 Z794 112),(R Z5812 u107 107),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6887,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3384,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5283 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R Z6196 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2332,(R Z7216 u88 88),Z2332,Z2332⟩,Z3712⟩,⟨⟨(R u7 Z338 7),(R Z5519 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1554,(R Z6500 u88 88),Z1554,Z1554⟩,⟨(R Z2741 u55 55),(R Z7733 u28 28),(R Z2741 u55 55),(R Z2741 u55 55)⟩,(R Z4011 u76 76)⟩,⟨⟨(R Z571 u28 28),Z5671,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1767,(R Z6782 u88 88),Z1767,Z1767⟩,(R u116 Z3106 116),Z4508⟩,⟨⟨(R u65 Z854 65),Z5871,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6936 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3451,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5421 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6272,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u112 Z2431 112),Z7398,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3776⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5554 u93 93) u107 107) u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1605 u93 93),(R Z6584 u104 104),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u119 (R Z2877 u115 115) 119),(R Z7823 u104 104),(R u119 (R Z2877 u115 115) 119),(R u119 (R Z2877 u115 115) 119)⟩,Z4231⟩,⟨⟨(R u14 Z657 14),(R Z5700 u115 115),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1827,Z6806,Z1827,Z1827⟩,(R u126 Z3206 126),(R Z4631 u115 115)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5986 u88 88),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2147,Z7046,Z2147,Z2147⟩,Z3524,(R (R Z4863 u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5208 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z6044,Z1032,Z1032⟩,⟨Z2210,(R Z7096 u88 88),Z2210,Z2210⟩,Z3610⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5464 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,Z6374,Z1373,Z1373⟩,⟨(R u121 Z2550 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3859⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5597,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1692 65),Z6733,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2959 121),(R Z4407 u93 93)⟩,⟨⟨(R u71 Z736 71),Z5788,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1894 u38 38),Z6852,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3339,(R (R Z4779 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5253 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),(R Z6131 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2282,Z7145,Z2282,Z2282⟩,Z3661⟩,⟨⟨(R u71 Z325 71),Z5498,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6432 u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2633,(R Z7594 u28 28),Z2633,Z2633⟩,Z3881⟩,⟨⟨Z547,Z5630,Z547,Z547⟩,⟨(R u102 Z1744 102),(R Z6754 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z3031 57),Z4455⟩,⟨⟨(R u1 Z814 1),Z5827,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),(R Z6891 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3390,(R (R Z4814 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5290,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R Z6214 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2344 u110 110),(R Z7244 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3719⟩,⟨⟨(R u7 Z342 7),(R Z5524 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1579,(R (R Z6514 u88 88) u104 104),Z1579,Z1579⟩,⟨(R u119 Z2757 119),(R (R Z7743 u28 28) u104 104),(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u14 Z605 14),(R Z5676 u107 107),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1788,Z6787,Z1788,Z1788⟩,(R u62 (R u57 Z3125 57) 62),(R Z4571 u115 115)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5960,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z2083,Z6947,Z2083,Z2083⟩,Z3458,(R Z4837 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z5427 u93 93),Z141,Z141⟩,⟨(R u121 Z1276 121),Z6304,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2487 112),Z7416,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3784⟩,⟨⟨(R u65 Z418 65),(R (R Z5561 u93 93) u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6610 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2941 57),Z4330⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5707,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1836,Z6810,Z1836,Z1836⟩,(R (R Z3233 u55 55) u64 64),(R Z4675 u115 115)⟩,⟨⟨(R u20 Z922 20),Z5994,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2160 u58 58),Z7060,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3534,(R (R Z4868 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u93 93),Z6074,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2245,(R Z7102 u104 104),Z2245,Z2245⟩,Z3616⟩,⟨⟨(R Z270 u38 38),Z5472,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1386,Z6386,Z1386,Z1386⟩,⟨Z2567,Z7548,Z2567,Z2567⟩,Z3863⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z5612 u115 115),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R Z6738 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2963 121),Z4424⟩,⟨⟨(R u71 Z745 71),(R Z5794 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1902 102),(R Z6864 u104 104),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3353,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5268 u107 107),Z35,Z35⟩,⟨Z1119,Z6176,Z1119,Z1119⟩,⟨Z2304,Z7154,Z2304,Z2304⟩,Z3689⟩,⟨⟨(R u71 Z329 71),Z5504,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1464,(R Z6456 u28 28),Z1464,Z1464⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7613 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3886⟩,⟨⟨Z553,Z5648,Z553,Z553⟩,⟨(R u102 Z1751 102),Z6760,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u121 Z3045 121),Z4467⟩,⟨⟨(R u1 Z827 1),Z5834,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1995 7),Z6895,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3427,(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5301,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),Z6236,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2354 62),(R Z7267 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3735⟩,⟨⟨(R u71 Z362 71),(R Z5530 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1588,(R Z6524 u88 88),Z1588,Z1588⟩,⟨(R u62 Z2777 62),(R Z7750 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4043 u76 76)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5682 u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6794,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4590 u107 107)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5968,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z2105,(R Z6972 u28 28),Z2105,Z2105⟩,Z3501,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5434 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6328,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z7491 u28 28),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,Z3803⟩,⟨⟨(R u65 Z427 65),(R Z5575 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1638,Z6638,Z1638,Z1638⟩,(R u57 Z2946 57),(R Z4370 u93 93)⟩,⟨⟨Z705,(R Z5757 u107 107),Z705,Z705⟩,⟨Z1848,(R Z6818 u88 88),Z1848,Z1848⟩,(R u119 Z3255 119),(R Z4695 u115 115)⟩,⟨⟨(R Z964 u84 84),Z6002,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2177,(R Z7072 u28 28),Z2177,Z2177⟩,Z3566,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5227 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z6112,Z1076,Z1076⟩,⟨Z2252,(R Z7121 u88 88),Z2252,Z2252⟩,Z3633⟩,⟨⟨(R u7 Z309 7),(R Z5477 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1390,(R Z6406 u88 88),Z1390,Z1390⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7581 u88 88),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3873⟩,⟨⟨Z515,(R Z5617 u107 107),Z515,Z515⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,(R u126 (R u121 Z2997 121) 126),(R Z4435 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5805 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1957 102),Z6878,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3373,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5276,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u118 118),Z6188,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2318,Z7198,Z2318,Z2318⟩,Z3703⟩,⟨⟨(R u71 Z333 71),(R Z5511 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1472 u30 30),(R Z6476 u104 104),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 (R (R Z2716 u84 84) u115 115) 116),(R (R Z7688 u28 28) u88 88),(R u116 (R (R Z2716 u84 84) u115 115) 116),(R u116 (R (R Z2716 u84 84) u115 115) 116)⟩,(R Z3990 u76 76)⟩,⟨⟨Z561,Z5666,Z561,Z561⟩,⟨(R u102 Z1757 102),Z6772,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4490⟩,⟨⟨(R u65 Z847 65),Z5862,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),(R Z6922 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3441,(R (R Z4825 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5309,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1193 20),(R Z6252 u88 88),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2413,(R Z7302 u104 104),Z2413,Z2413⟩,Z3741⟩,⟨⟨(R u1 Z392 1),(R Z5545 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1601 u93 93),(R (R Z6552 u28 28) u104 104),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u120 (R u119 Z2854 119) 120),(R (R Z7760 u28 28) u104 104),(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,Z4203⟩,⟨⟨(R Z651 u93 93),(R Z5693 u115 115),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1820,Z6799,Z1820,Z1820⟩,(R u62 Z3182 62),(R Z4615 u107 107)⟩,⟨⟨Z909,Z5976,Z909,Z909⟩,⟨(R u121 Z2126 121),Z7039,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3509,(R Z4848 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5441,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1352,Z6354,Z1352,Z1352⟩,⟨(R u57 Z2512 57),(R Z7502 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3823⟩,⟨⟨Z440,(R Z5586 u93 93),Z440,Z440⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6674 u104 104),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,(R u121 Z2951 121),(R Z4376 u93 93)⟩,⟨⟨(R u7 Z714 7),Z5766,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1858 116),(R Z6835 u88 88),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3318,Z4715⟩,⟨⟨(R Z969 u115 115),(R Z6012 u104 104),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z2187 u110 110),Z7078,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3572,(R Z4879 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22202 ok22202)
