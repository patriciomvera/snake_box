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
private def s34619 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105557411430411) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 954863183406465078) (lf 6912598055) (lf 6912598055)) (node (lf 15772278987) (lf 1130493676490096662) (lf 15772278987) (lf 15772278987)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 109960827576454) (lf 1144019867529101376) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433773) (lf 1144042956669141050) (lf 1433773) (lf 1433773)) (node (lf 52232775721031) (lf 1130534359360454692) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 7969885233938512265236) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 1116992771199516696) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 116555078352980) (lf 1564735) (lf 1564735)) (node (lf 1818840) (lf 1130534361910591562) (lf 1818840) (lf 1818840)) (node (lf 3440941) (lf 882806693175001126) (lf 3440941) (lf 3440941))) (node (node (lf 1279072873855746060) (lf 7822284272944942678060) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 125908377215173) (lf 138001058430984) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030211084363) (lf 7969732104954111623176) (lf 61030211084363) (lf 61030211084363)) (lf 3342681))) (node (node (node (lf 1335431) (lf 94561892663307) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 8634103147273783115830) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1130494776270176282) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 6124994653782087483412) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 116557293076564) (lf 139275) (lf 139275)) (node (lf 20669939748) (lf 9371900858127027437632) (lf 20669939748) (lf 20669939748)) (node (lf 48933972287513) (lf 1103490771766001706) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 101165136740374) (lf 3227913) (lf 3227913))) (node (node (lf 14228299908) (lf 1053947873035026456) (lf 14228299908) (lf 14228299908)) (node (lf 1144019871287656622) (lf 9372062998708729348180) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 7969624018563054534664) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 8560262118987189125158) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 8412670155297269645356) (lf 10671579287) (lf 10671579287)) (node (lf 109964519030918) (lf 1130485979237498892) (lf 109964519030918) (lf 109964519030918)) (node (lf 1126030764498763978) (lf 1044936277747367944) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3539301))) (node (node (node (lf 4630683653) (lf 1053942377691824182) (lf 4630683653) (lf 4630683653)) (node (lf 1351104630041640972) (lf 109956934729786) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1513254010252492816) (lf 1130494776672829472) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121530463204868280) (lf 6125039689778361270292) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1302663) (lf 1144034161180262490) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 1116998268758048832) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 134705074077790) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 101165405175834) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 1144030862041055256) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559201) (lf 1026940568653824090) (lf 12953559201) (lf 12953559201)) (node (lf 1099005867797004484) (lf 8781316786604770230280) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3227973) (lf 122058139484240) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 1116987273641771052) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 134699570298892) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361574202983892762670) (lf 972852292208951304) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3424627))) (node (node (node (lf 319495) (lf 139647305891898) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 128649974693946) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1130534359092019232) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 7305658332095684329492) (lf 2089087) (lf 2089087))) (node (node (lf 1187981) (lf 900814488306286616) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 1144024264971305032) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 1103500669115629636) (lf 761947) (lf 761947)) (node (lf 3211559) (lf 882806693040783396) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 128649974824984) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 9372063010803357253738) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7969687068957837836296) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211601) (lf 972886377069412422) (lf 3211601) (lf 3211601))) (node (node (lf 368677) (lf 864791189785149494) (lf 368677) (lf 368677)) (node (lf 119310502109321) (lf 101165002874900) (lf 119310502109321) (lf 119310502109321)) (node (lf 811091) (lf 666609716033650700) (lf 811091) (lf 811091)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 116553869885451) (lf 155659) (lf 155659)) (node (lf 95668720124038) (lf 981884780365398070) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058124478159274122) (lf 138001058545686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040053) (lf 6272631652368769122316) (lf 2040053) (lf 2040053))) (node (node (lf 221195) (lf 109960223178824) (lf 221195) (lf 221195)) (node (lf 1417361) (lf 8043681241621995257920) (lf 1417361) (lf 1417361)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 972858889278717972) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 5771837464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 8412697198885266473044) (lf 69823216705591) (lf 69823216705591)) (node (lf 1769632) (lf 138004279394384) (lf 1769632) (lf 1769632)) (node (lf 3391797) (lf 972878685722574886) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 8633941012189639344172) (lf 4228128799) (lf 4228128799)) (node (lf 8412670170696942895236) (lf 1130514566271811592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801067) (lf 7231871349203642138632) (lf 61030076801067) (lf 61030076801067)) (lf 3473755))) (node (node (node (lf 1597579) (lf 1026915282100977708) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 1116992771199909942) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1130507970409906202) (lf 7449731143) (lf 7449731143)) (node (lf 17114783927) (lf 7305586274501646270484) (lf 17114783927) (lf 17114783927))) (node (node (lf 385035) (lf 1144030862041055243) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 1053947873035206720) (lf 1499191) (lf 1499191)) (node (lf 12691900403601361141784) (lf 138000118448170) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244301) (lf 882787995705966614) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 981894675969933336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019320927797406) (lf 1117012562409111638) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 59930162520101) (lf 5903624711100845686792) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244351) (lf 1044939579503476798) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 1026915279752052780) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 1130491476795719692) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742821) (lf 7969849198544423469064) (lf 7315742821) (lf 7315742821)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 109960491499578) (lf 11074084997) (lf 11074084997)) (node (lf 1351139264859242508) (lf 1053952271081603130) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 6107603027) (lf 1130507970812559392) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 7305631310497920057364) (lf 1007707) (lf 1007707))) (node (node (lf 1695903) (lf 1053967664244621323) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 954873077937373256) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 138004682702958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162395) (lf 7305649331493499338784) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233365) (lf 128649974693912) (lf 48930482233365) (lf 48930482233365)) (node (lf 5033730115) (lf 1117012562409209946) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 828744803935240200) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 7305793463174249873470) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 864791188308705334) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 1103509461450686476) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718415) (lf 8781623031379431981064) (lf 17114718415) (lf 17114718415)) (lf 3375481))) (node (node (node (lf 1368199) (lf 105562176667712) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 119853613269050) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429731860) (lf 134702523777060) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14093884496544902529118) (lf 882806691967041556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1204243) (lf 94564845453336) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 9371927884122838220872) (lf 16644513974) (lf 16644513974)) (node (lf 12913148743045081579550) (lf 1130514570432561222) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375401) (lf 1071957877390688292) (lf 3375401) (lf 3375401))) (node (node (lf 119857170497674) (lf 1144050653250650136) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042021443) (lf 1130484879457419272) (lf 55531042021443) (lf 55531042021443)) (node (lf 7047274569) (lf 828750301493461000) (lf 7047274569) (lf 7047274569)) (lf 3375445)) (node (node (lf 6778298373) (lf 8633941017687197483062) (lf 6778298373) (lf 6778298373)) (node (lf 972888033719779464) (lf 1103489670777962516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 119852807421963) (lf 548899) (lf 548899)) (node (lf 2617548809) (lf 1116992771199778870) (lf 2617548809) (lf 2617548809)) (node (lf 1654924) (lf 1130514567211335702) (lf 1654924) (lf 1654924)) (node (lf 8523817079) (lf 8781388846397831544844) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 109960223309896) (lf 1269899) (lf 1269899)) (node (lf 450611) (lf 9150485886046581620800) (lf 450611) (lf 450611)) (node (lf 1777753) (lf 1130525563401519142) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7969714098252183502870) (lf 3350935) (lf 3350935))) (node (node (lf 5704458261) (lf 128649974464536) (lf 5704458261) (lf 5704458261)) (node (lf 96114251527134608588390430) (lf 1026937270118940756) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806339) (lf 1130534363252768862) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 7305793449980110340134) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 8043681230626878980140) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 1130525561388253192) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 8560036922513145774088) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 100059450884107) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 900825483422728250) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 137999044706330) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 6051225691885624573972) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 136347495612427) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 981890278728876096) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 134702926594110) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 6125039693076896153626) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 1117002666804314136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475368992) (lf 1117018059967332438) (lf 21475368992) (lf 21475368992)) (node (lf 13134568226422340206660) (lf 7010429355525432049672) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375425) (lf 909835988728627270) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 1144008871808516140) (lf 4362346521) (lf 4362346521)) (node (lf 48933703852103) (lf 1130496974353940492) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 7969876220142187741192) (lf 69826438324327) (lf 69826438324327)) (lf 3457387))) (node (node (node (lf 13221601413) (lf 125351036928011) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 981901273039798330) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1130512368859136032) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 6125057704176870785044) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 136347495743499) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 8634031099575349706824) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 138001460625470) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 972878685319921696) (lf 3375389) (lf 3375389))) (node (node (lf 10330573011789929414664) (lf 119853613269016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 6644359235) (lf 9372063002007264231514) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 675614716265152520) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 7969885257028256448574) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 981884780365168694) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527527676485861384) (lf 1130488178797658132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1958121) (lf 6051198665889813790732) (lf 1958121) (lf 1958121)) (lf 3473785))) (node (node (node (lf 1677860873) (lf 1026926277217255488) (lf 1677860873) (lf 1677860873)) (node (lf 1564847) (lf 125351171489850) (lf 1564847) (lf 1564847)) (node (lf 119311307530437) (lf 1103490771363348516) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388959) (lf 999900282278887444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1812127763) (lf 100059450884120) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 1053952271081848904) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114587355) (lf 972886379418288198) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 891802891542118436) (lf 3522857) (lf 3522857))) (node (node (lf 6241394715) (lf 819749695953223724) (lf 6241394715) (lf 6241394715)) (node (lf 11953940559313576148996) (lf 1103469878763061256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8121032777) (lf 7969714090555602108424) (lf 8121032777) (lf 8121032777)) (lf 3490133)) (node (node (lf 125355869642914) (lf 8412616117599299239990) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 1103500665894404116) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 7010456379322219577356) (lf 2007219) (lf 2007219)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 128649974185995) (lf 1204357) (lf 1204357)) (node (lf 162734700544036) (lf 8634058111277509328950) (lf 162734700544036) (lf 162734700544036)) (node (lf 5436465227) (lf 1130531059885998102) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 8560181039900245147660) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 1144024265575612488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 8412670166292385923136) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 134702523826218) (lf 66526426882121) (lf 66526426882121)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 10000416900) (lf 954868679756480536) (lf 10000416900) (lf 10000416900)) (node (lf 140200686117023) (lf 1117009263874326612) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369789603) (lf 5903588682303826657288) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7969885243834116915238) (lf 3522871) (lf 3522871))) (node (node (lf 10805829787) (lf 9150485875051465343020) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 1130534357481406472) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 909828288926007304) (lf 131407411962059) (lf 131407411962059)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 954863185621057590) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1053947873035026490) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 1130531060154433562) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136904835801273) (lf 7231817312605183361044) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1695889) (lf 119855827959898) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578662) (lf 8634103152771341254720) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189211) (lf 138002266783818) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 7305631313796454940698) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 1026937269984591896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389089) (lf 139646433280086) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134568226422339960868) (lf 666607517010395144) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3522881) (lf 1044943977549987910) (lf 3522881) (lf 3522881))) (node (node (lf 105563922088080) (lf 1026915279886385196) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933166964745) (lf 1103489670241091596) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 7969885227341442498568) (lf 69826438291535) (lf 69826438291535)) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 128649974464523) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992653) (lf 1144030862041055290) (lf 12684992653) (lf 12684992653)) (node (lf 14295916691) (lf 1130522264463933472) (lf 14295916691) (lf 14295916691)) (node (lf 208915397443676) (lf 7969732111551181389844) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5435957257) (lf 1117021359777448042) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 1026930672914841672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331803290) (lf 1130534361105285182) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 3959644179) (lf 125351171489816) (lf 3959644179) (lf 3959644179)) (node (lf 15235326147) (lf 9371999957110039068772) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 6051225685288554807304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 8560181070686570725444) (lf 3244363) (lf 3244363))) (node (node (lf 8338730055520019054755) (lf 1116992771199549494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 1130493676355878932) (lf 128107668906183) (lf 128107668906183)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931)) (lf 3219847))) (node (node (node (lf 79174032212100) (lf 1053947874981527616) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 128649974825018) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109332) (lf 137999715794980) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1148555360443678942) (lf 882786896194338836) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403094675) (lf 981884780365135896) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 9371999941716876279880) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612367) (lf 1130534361642156102) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 1044925280483409956) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888104259596) (lf 981879282807029804) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 15369543875) (lf 1130494775062216712) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899593) (lf 7010501413119470108680) (lf 136904835899593) (lf 136904835899593)) (lf 3424599)) (node (node (lf 125355869642884) (lf 9371846809433940754486) (lf 125355869642884) (lf 125355869642884)) (node (lf 12175328513094792527882) (lf 1130534358286712852) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023603) (lf 6051252709085342334988) (lf 2023603) (lf 2023603)) (lf 9060532235))))) (node (node (node (node (node (lf 155653) (lf 109960223064088) (lf 155653) (lf 155653)) (node (lf 6912663591) (lf 8634031089679745056822) (lf 6912663591) (lf 6912663591)) (node (lf 15772246211) (lf 1130494776001740822) (lf 15772246211) (lf 15772246211)) (node (lf 1859763) (lf 7305631306099873546252) (lf 1859763) (lf 1859763))) (node (node (lf 109960827576452) (lf 1144019866924613643) (lf 109960827576452) (lf 109960827576452)) (node (lf 1581231) (lf 1144050653250650170) (lf 1581231) (lf 1581231)) (node (lf 52232775720983) (lf 1130496976098770982) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 105557411708952) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 1053958868151484500) (lf 35738356244535) (lf 35738356244535)) (node (lf 14899937440) (lf 134704670638160) (lf 14899937440) (lf 14899937440)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 864785692227010604) (lf 1302559) (lf 1302559)) (node (lf 15369674949) (lf 1130507969201946632) (lf 15369674949) (lf 15369674949)) (node (lf 61030211084331) (lf 8560027915313891016712) (lf 61030211084331) (lf 61030211084331)) (lf 3359067))) (node (node (node (lf 1597575) (lf 864785690750451723) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 9150611981338590085174) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130496975293464602) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 828744804740546580) (lf 7986667575) (lf 7986667575))) (node (node (lf 139271) (lf 116555078336523) (lf 139271) (lf 139271)) (node (lf 20669939732) (lf 981890277923536960) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865689) (lf 1130512369530224682) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 972878684648833046) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 1116998268757737496) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656606) (lf 1026940568519524438) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 59930430972003) (lf 8559919828922833928200) (lf 59930430972003) (lf 59930430972003)) (node (lf 3506491) (lf 882809992917844030) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 8634031084182186917932) (lf 12819095707) (lf 12819095707)) (node (lf 113263121064070) (lf 1103466580496564236) (lf 113263121064070) (lf 113263121064070)) (node (lf 1126030764498763946) (lf 1071957875511640072) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3359079))) (node (node (node (lf 4630814725) (lf 105562176487482) (lf 4630814725) (lf 4630814725)) (node (lf 1351139264859291684) (lf 981894675969933370) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 184723389874192) (lf 1130496975696117792) (lf 184723389874192) (lf 184723389874192)) (node (lf 2056315) (lf 828750302298767380) (lf 2056315) (lf 2056315))) (node (node (lf 1433735) (lf 1144034160575987723) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 9150639008433912496192) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 138003608961118) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 8560181047596826542106) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233367) (lf 119852807929880) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526433) (lf 9150612001129799385178) (lf 12953526433) (lf 12953526433)) (node (lf 1099005867797004452) (lf 5903633718300100444168) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260741) (lf 127555697705040) (lf 3260741) (lf 3260741))) (node (node (lf 3422871587) (lf 9150638997438796218412) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745221) (lf 137998105182220) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718443) (lf 1044909887320621064) (lf 17114718443) (lf 17114718443)) (lf 3506547))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 136347495612474) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076869) (lf 747687706351681572) (lf 51133264076869) (lf 51133264076869)) (node (lf 69826975227967) (lf 747678907372978196) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10805715081) (lf 954857684640038936) (lf 10805715081) (lf 10805715081)) (node (lf 12886417590) (lf 8412697192288196706376) (lf 12886417590) (lf 12886417590)) (node (lf 761941) (lf 1130522266879852612) (lf 761941) (lf 761941)) (node (lf 3227943) (lf 891813892295540772) (lf 3227943) (lf 3227943))) (node (node (lf 86871821664394) (lf 136347495743512) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235375299) (lf 1130480481410842632) (lf 15235375299) (lf 15235375299)) (node (lf 7047274597) (lf 8559982879317617229832) (lf 7047274597) (lf 7047274597)) (node (lf 3244369) (lf 1044943972181082182) (lf 3244369) (lf 3244369))) (node (node (lf 6778363941) (lf 8043645207327418089526) (lf 6778363941) (lf 6778363941)) (node (lf 128106595131529) (lf 138001058529300) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 7969660049559096819724) (lf 811059) (lf 811059)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 116557561364504) (lf 286731) (lf 286731)) (node (lf 100066766635142) (lf 1026920777310191670) (lf 100066766635142) (lf 100066766635142)) (node (lf 13624713357) (lf 1130507970141470742) (lf 13624713357) (lf 13624713357)) (node (lf 2007269) (lf 7305649320498383061004) (lf 2007269) (lf 2007269))) (node (node (lf 352267) (lf 109960491614280) (lf 352267) (lf 352267)) (node (lf 1581201) (lf 8412616123096857378880) (lf 1581201) (lf 1581201)) (node (lf 65426780905495) (lf 1130512369261789222) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 1044916484390387732) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 119852807700504) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 981901273845153876) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 138004682096720) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 999900283486847014) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 9150449846254446313516) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 137997836746760) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7305658325498614562824) (lf 61030076604459) (lf 61030076604459)) (lf 3490139))) (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1144014369366786102) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 1130511268944838682) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 675621313334919188) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 9060532310) (lf 647199) (lf 647199)) (node (lf 34638307680295) (lf 1116998268757917760) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 1130525563669954602) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 972859988790345750) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546404981246148614) (lf 1026930672914726936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1581121) (lf 1144034160575987798) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 6051198663690790535176) (lf 59930430971973) (lf 59930430971973)) (node (lf 3277119) (lf 891820490707484740) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 94564845797420) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 1103472078054785036) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 8560145008904202862600) (lf 7315742765) (lf 7315742765)) (lf 3359083))) (node (node (node (lf 13221568645) (lf 116553870163979) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 1117002666804314170) (lf 11611234469) (lf 11611234469)) (node (lf 5704933395) (lf 1103489671583268896) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 720657309608706068) (lf 1007675) (lf 1007675))) (node (node (lf 1695919) (lf 1117018060974129252) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 8043735289215570313288) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 1130511271360757822) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 828753601639006240) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 136347495612440) (lf 48929945329673) (lf 48929945329673)) (node (lf 5570601027) (lf 1144034160576086106) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 7010438362724686807048) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 882809985938522174) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 900819985864540214) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 1130534357749841932) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 5534689831825006821388) (lf 17114718383) (lf 17114718383)) (lf 3408249))) (node (node (node (lf 1630343) (lf 105558888153099) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 1053962166686400570) (lf 7449600047) (lf 7449600047)) (node (lf 12544182333624451366932) (lf 138001058660388) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902529086) (lf 891813891221798932) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 1053936877918584856) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1026930673049174088) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 134703462613062) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408169) (lf 7305793448880598712356) (lf 3408169) (lf 3408169))) (node (node (lf 981871590588432522) (lf 819749694074175532) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042054213) (lf 1130485978969063432) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 7231844327605877866504) (lf 66527500738633) (lf 66527500738633)) (lf 3391829)) (node (node (lf 125905692565667) (lf 7822320307239519846454) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044945627757707400) (lf 1130512368053829652) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056437) (lf 6051225687487578062860) (lf 2056437) (lf 2056437)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 1144014369366655030) (lf 7046750245) (lf 7046750245)) (node (lf 13557596300) (lf 137998776270870) (lf 13557596300) (lf 13557596300)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400971) (lf 109958008471563) (lf 1400971) (lf 1400971)) (node (lf 483379) (lf 9371846814931498893376) (lf 483379) (lf 483379)) (node (lf 48934106603593) (lf 1103509463195516966) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 8560009908611962896406) (lf 3416479) (lf 3416479))) (node (node (lf 5704458261) (lf 136347495383064) (lf 5704458261) (lf 5704458261)) (node (lf 96114251522628260181950494) (lf 8634103163766457532500) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 1130534363923857512) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 882796791798988838) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 8412616112101741101100) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 1103509461182251016) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261412394) (lf 855785093397463048) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342687))) (node (node (node (lf 872488965) (lf 864791193073483830) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438154) (lf 954868679756480570) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972615) (lf 1130522264061280282) (lf 14966972615) (lf 14966972615)) (node (lf 206716307046488) (lf 6125012668180596998164) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187975) (lf 139647037456470) (lf 1187975) (lf 1187975)) (node (lf 65425170161703) (lf 9150566950839874437184) (lf 65425170161703) (lf 65425170161703)) (node (lf 136354006204616) (lf 138001461477438) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260687) (lf 828750302701420570) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1144024264971190296) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691421881) (lf 1144039658134208598) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134568226422340206628) (lf 7231790284410349322248) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408193) (lf 108863999836230) (lf 3408193) (lf 3408193))) (node (node (lf 10625612834976808763408) (lf 8412697176895033917484) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57729796874311) (lf 134702523580428) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076833871) (lf 8560172030501967134728) (lf 61030076833871) (lf 61030076833871)) (lf 3539307))) (node (node (node (lf 11074183301) (lf 6845579275) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 1026937269984591930) (lf 103915460059277) (lf 103915460059277)) (node (lf 102157552558725185994768402) (lf 1130514567882424352) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007725) (lf 828752501322055700) (lf 1007725) (lf 1007725))) (node (node (lf 2214731789) (lf 136348770959462) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 9150539933640156676168) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1130522266477199422) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 8560181050895361425440) (lf 3391773) (lf 3391773))) (node (node (lf 10330573015638421454856) (lf 1053962166686400536) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13356277955) (lf 1117018059967348836) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 7969669054559328321544) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457353) (lf 972881979022901310) (lf 3457353) (lf 3457353))) (node (node (lf 15235080355) (lf 1026920777309962294) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 1103469879568367636) (lf 119310502125765) (lf 119310502125765)) (node (lf 1949928) (lf 6124985642184786214924) (lf 1949928) (lf 1949928)) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 1026926274868150283) (lf 40133852274697) (lf 40133852274697)) (node (lf 1958063) (lf 1053967664244621370) (lf 1958063) (lf 1958063)) (node (lf 117112149942421) (lf 1130512369127571492) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310388927) (lf 1044936278552674324) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3422740499) (lf 900819985864507416) (lf 3422740499) (lf 3422740499)) (node (lf 34638576050203) (lf 1117002666804559944) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 1130525565549002822) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 7969885242734605287460) (lf 3162411) (lf 3162411))) (node (node (lf 1812111373) (lf 8412535047308448284716) (lf 1812111373) (lf 1812111373)) (node (lf 11953940565910847266820) (lf 1130491476527284232) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13282196222757368004680) (lf 8560009900915381501960) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539285)) (node (node (lf 1026915284114751620) (lf 900819987877920822) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1130525562193559572) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 7231817308207136849932) (lf 2056439) (lf 2056439)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 136348502523928) (lf 1335429) (lf 1335429)) (node (lf 1333122666856742920) (lf 9150566945342316298294) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5436465223) (lf 1130534358420930582) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 1044912086343876620) (lf 8523800663) (lf 8523800663))) (node (node (lf 11611021453) (lf 116557292945492) (lf 11611021453) (lf 11611021453)) (node (lf 12282388643) (lf 954868680964603968) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 138001058709546) (lf 48934106505241) (lf 48934106505241)) (node (lf 3383707) (lf 7969741119849947774998) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 105558888153112) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551833775) (lf 1144030862041202772) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442819) (lf 6051162634893771505672) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 8560181054193896308774) (lf 3359035) (lf 3359035))) (node (node (lf 10805829783) (lf 9371846803936382615596) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 1103463281961631756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 101164197216264) (lf 131407411962027) (lf 131407411962027)) (lf 3424613))) (node (node (node (lf 2483134469) (lf 100064618528822) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1116998268757737530) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 1130534358689366042) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933528) (lf 7305604288900155785236) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302667) (lf 119853613269003) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578646) (lf 9150611986836148224064) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 16443179088) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211543) (lf 720660608143589402) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768341) (lf 116555078336536) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575585) (lf 1117021358502264918) (lf 12953575585) (lf 12953575585)) (node (lf 128108474425541) (lf 7969660047360073564168) (lf 128108474425541) (lf 128108474425541)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 8634103141776224976940) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 1103490769752735756) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 8560181037701221892104) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3482023))) (node (node (node (lf 1105927) (lf 128652189450298) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 119852807929914) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1130525562998865952) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 8560027921910960783380) (lf 2056381) (lf 2056381))) (node (node (lf 5436088337) (lf 1144042957273284714) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 109958008586312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020317460381850) (lf 1103490773510832196) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178785) (lf 7969741127546529169444) (lf 3178785) (lf 3178785))) (node (node (lf 6107127827) (lf 1053967664244621336) (lf 6107127827) (lf 6107127827)) (node (lf 13624729795) (lf 9372063007504822370404) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 828747002958528520) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293515) (lf 972885277557784644) (lf 3293515) (lf 3293515))) (node (node (lf 1351717) (lf 1144014369366425654) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 1130494775867523092) (lf 119310502125705) (lf 119310502125705)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899)) (lf 3375485))) (node (node (node (lf 900799099506311300) (lf 1053947873035026443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 136347495743546) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 1130525563267301412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443678910) (lf 8560172037099036901396) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013707411) (lf 1026920777309929496) (lf 12013707411) (lf 12013707411)) (node (lf 11585104749883086422042) (lf 9372062992111659581512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612319) (lf 138002265931850) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 8781695104366632828964) (lf 3309867) (lf 3309867))) (node (node (lf 1279072873855795220) (lf 1026915279751823404) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 125908377182403) (lf 1103475376321282056) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712016073) (lf 7231862342004387381256) (lf 16712016073) (lf 16712016073)) (lf 3490135)) (node (node (lf 1368103) (lf 954863182332723254) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694858) (lf 1130488178931875862) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056419) (lf 6125039685380314759180) (lf 2056419) (lf 2056419)) (lf 94560952975371))))) (node (node (node (node (node (lf 286725) (lf 109955994812427) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 9150539923744552026166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772377291) (lf 1130496975025029142) (lf 15772377291) (lf 15772377291)) (node (lf 1728691) (lf 720652911562194956) (lf 1728691) (lf 1728691))) (node (node (lf 1138699) (lf 954873081225707592) (lf 1138699) (lf 1138699)) (node (lf 12953428113) (lf 7822320312737077985344) (lf 12953428113) (lf 12953428113)) (node (lf 48934106488855) (lf 134702523793446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 8560181044298291658772) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 109955995090968) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 1117009263874195540) (lf 69823350956091) (lf 69823350956091)) (node (lf 1818784) (lf 138003608223824) (lf 1818784) (lf 1818784)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 8043645201829859950636) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 1103490769484300296) (lf 15369543813) (lf 15369543813)) (node (lf 59930564976683) (lf 828753600028393480) (lf 59930564976683) (lf 59930564976683)) (lf 3391835))) (node (node (node (lf 1204363) (lf 900814492534374444) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 9371972910223507357750) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 134702523695130) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 7010438369321756573716) (lf 17114800375) (lf 17114800375))) (node (node (lf 385041) (lf 1117009264881107028) (lf 385041) (lf 385041)) (node (lf 169328146415636) (lf 1026926274868330560) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426767385) (lf 1130514568553513002) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 1044936278686892054) (lf 3326217) (lf 3326217))) (node (node (lf 47832447000599) (lf 954873077803057176) (lf 47832447000599) (lf 47832447000599)) (node (lf 1144019871287591070) (lf 119853613269078) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 57731139264581) (lf 5534689829625983565832) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522875) (lf 891817192172601406) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 9150539918246993887276) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 1130488178260787212) (lf 113263053914246) (lf 113263053914246)) (node (lf 1126030764498567338) (lf 7305766411889671651336) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408231))) (node (node (node (lf 9463472261) (lf 105557411708939) (lf 9463472261) (lf 9463472261)) (node (lf 1351139264859291660) (lf 1026930672914726970) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1728595) (lf 134702523744288) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 7010483405318030360596) (lf 1040507) (lf 1040507))) (node (node (lf 1695879) (lf 1144034161448697946) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 9371999937318829768768) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 134705745166440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490073) (lf 1044919782925271066) (lf 3490073) (lf 3490073))) (node (node (lf 48929945346057) (lf 125351037157400) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 9371972930014716657754) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 6051207670890045292552) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342661) (lf 1071978769453793374) (lf 3342661) (lf 3342661))) (node (node (lf 6644097059) (lf 9371999926323713490988) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 1103503963892465676) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943823) (lf 8191327221019652587528) (lf 16040943823) (lf 16040943823)) (lf 3539315))) (node (node (node (lf 1122439) (lf 954868683179196480) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 139646433148986) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1130494776941264932) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975096895) (lf 7969741118750436147220) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1187977) (lf 94563771711512) (lf 1187977) (lf 1187977)) (node (lf 136352328261814) (lf 981894676775387208) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1103509465208782916) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 101166076264484) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 1117021358502264856) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1613893) (lf 1103463281693196296) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 6051252706886319079432) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342673) (lf 8560262136579375169606) (lf 3342673) (lf 3342673))) (node (node (lf 827429) (lf 8412580088802280210486) (lf 827429) (lf 827429)) (node (lf 128107668906121) (lf 1103486372243030036) (lf 128107668906121) (lf 128107668906121)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987)) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 9060401176) (lf 286739) (lf 286739)) (node (lf 100067236438150) (lf 100062403936310) (lf 100067236438150) (lf 100067236438150)) (node (lf 1654980) (lf 1130511268676403222) (lf 1654980) (lf 1654980)) (node (lf 2007253) (lf 7453223273088327909388) (lf 2007253) (lf 2007253))) (node (node (lf 614411) (lf 981894678989979720) (lf 614411) (lf 614411)) (node (lf 105564794618000) (lf 900825485436059712) (lf 105564794618000) (lf 105564794618000)) (node (lf 103367511432038939215151174) (lf 1130514568285077542) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 1071938082557263892) (lf 3318163) (lf 3318163))) (node (node (lf 172051) (lf 125351036928024) (lf 172051) (lf 172051)) (node (lf 69823216705567) (lf 9150566961834990714964) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913040483) (lf 1130525566756962392) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 1044936279760633894) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 7822320301741961707564) (lf 2080595991) (lf 2080595991)) (node (lf 47833655337027) (lf 1103500665089097736) (lf 47833655337027) (lf 47833655337027)) (node (lf 58830516477995) (lf 747672310303211528) (lf 58830516477995) (lf 58830516477995)) (lf 3539291))) (node (node (node (lf 1597587) (lf 94564845453323) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 9150639002936354357302) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 1130512368456482842) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264484952) (lf 7969669061156398088212) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647215) (lf 6845808651) (lf 647215) (lf 647215)) (node (lf 34638307680279) (lf 1144019866924793920) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 1130531061228175402) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 1044917583902015510) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279848181766) (lf 109958008471576) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 21475369022) (lf 125351171489878) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 6124985639985762959368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 107764488208452) (lf 3309887) (lf 3309887))) (node (node (lf 8191210140627843104918) (lf 1053936877918928940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 1130493675819008012) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 7305793433487435923464) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 119852807700491) (lf 10000375941) (lf 10000375941)) (node (lf 12684992683) (lf 1144024264971190330) (lf 12684992683) (lf 12684992683)) (node (lf 6107619411) (lf 1103490771094913056) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 7969714097152671875092) (lf 2089211) (lf 2089211))) (node (node (lf 7600842271574581133446) (lf 1117018059967332363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 8412670170690432434248) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 1130512370872401982) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244315) (lf 891813892027105312) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 139646433148952) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033746499) (lf 9150639022727563657306) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 7231799291609604079624) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 7969876249829001691198) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 954863182198292534) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 1103464382010146836) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485263) (lf 5682263784414951669772) (lf 140203773485263) (lf 140203773485263)) (lf 3424633))) (node (node (node (lf 1122313) (lf 981890277923356683) (lf 1122313) (lf 1122313)) (node (lf 1433771) (lf 1117012562409111610) (lf 1433771) (lf 1433771)) (node (lf 12544200348022960848916) (lf 1130507971080994852) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14093884496544902398014) (lf 101165002522644) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812111379) (lf 1116987273641295896) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 9150611991234194735176) (lf 16644571321) (lf 16644571321)) (node (lf 105785658223678075989245982) (lf 138001997496390) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424553) (lf 882795692287361060) (lf 3424553) (lf 3424553))) (node (node (lf 2214813717) (lf 7084369473998944649260) (lf 2214813717) (lf 2214813717)) (node (lf 55531042021381) (lf 1103466580228128776) (lf 55531042021381) (lf 55531042021381)) (node (lf 8121032805) (lf 7305631303900850290696) (lf 8121032805) (lf 8121032805)) (lf 3424597)) (node (node (lf 125905692565637) (lf 900819986804178998) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258696) (lf 1130514567077117972) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007267) (lf 6125012663782550487052) (lf 2007267) (lf 2007267)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 9060532248) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 8412697182392592056374) (lf 7046750217) (lf 7046750217)) (node (lf 1605772) (lf 1130525562327777302) (lf 1605772) (lf 1605772)) (node (lf 8121147479) (lf 101164465651724) (lf 8121147479) (lf 8121147479))) (node (node (lf 1663115) (lf 1117002667811340360) (lf 1663115) (lf 1663115)) (node (lf 417827) (lf 954868679890862144) (lf 417827) (lf 417827)) (node (lf 66526426882133) (lf 1130531060959739942) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))) (node (node (lf 696341) (lf 139646432919576) (lf 696341) (lf 696341)) (node (lf 140200686117047) (lf 9150611997831264501844) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 7969876236634862157862) (lf 3408183) (lf 3408183))) (node (node (lf 6375596055) (lf 900814490319781932) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1044909888595886088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 882806691161735176) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 864791188308672523) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 105558888153146) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714439) (lf 1130525562596212762) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 828747003763834900) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302673) (lf 139646433148939) (lf 1302673) (lf 1302673)) (node (lf 65425170161687) (lf 9371927879724791709760) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 134703463465030) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7010483408616565243930) (lf 3293455) (lf 3293455))) (node (node (lf 100065692762246) (lf 116554004594712) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691421857) (lf 128649974825046) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134550210374361710628) (lf 7305577260705321746440) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440961) (lf 972886383511928902) (lf 3440961) (lf 3440961))) (node (node (lf 12953329823) (lf 9150566939844758159404) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453641) (lf 138001058463756) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 7453376393276635529224) (lf 69826438324303) (lf 69826438324303)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 128649974464519) (lf 13221666949) (lf 13221666949)) (node (lf 12684992677) (lf 1053958868151468090) (lf 12684992677) (lf 12684992677)) (node (lf 14698586323) (lf 134700912476192) (lf 14698586323) (lf 14698586323)) (node (lf 1007709) (lf 7305649324896429572116) (lf 1007709) (lf 1007709))) (node (node (lf 5435957261) (lf 139646433280011) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 9371900862525073948744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 1130525565012131902) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3440925) (lf 1044923081460154400) (lf 3440925) (lf 3440925))) (node (node (lf 10330573015638421438472) (lf 1117012562409111576) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 13624713411) (lf 1144039658134224996) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 8559964864919107715080) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 891820483728162884) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 100062403706934) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147973) (lf 1130491477332590612) (lf 128106595147973) (lf 128106595147973)) (node (lf 1007735) (lf 6272559594774731063308) (lf 1007735) (lf 1007735)) (lf 3539321))) (node (node (node (lf 4899151881) (lf 105562176798784) (lf 4899151881) (lf 4899151881)) (node (lf 11745452199) (lf 1117018059967332410) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1130514568150859812) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310257855) (lf 1071957876316946452) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5570224147) (lf 954863182198259736) (lf 5570224147) (lf 5570224147)) (node (lf 11585104751532957909034) (lf 1144024264971436104) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587343) (lf 1103509465343000646) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 8560181053094384680996) (lf 3195179) (lf 3195179))) (node (node (lf 2214764557) (lf 9371765739143089799212) (lf 2214764557) (lf 2214764557)) (node (lf 13490495683) (lf 1103472077786349576) (lf 13490495683) (lf 13490495683)) (node (lf 16712016101) (lf 6125057697579801018376) (lf 16712016101) (lf 16712016101)) (lf 3359063)) (node (node (lf 125355399856260) (lf 8633977046484216512566) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979607107) (lf 1103509461987557396) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 7305604284502109274124) (lf 2023651) (lf 2023651)) (lf 9059893259)))) (node (node (node (node (lf 1597573) (lf 136347495104523) (lf 1597573) (lf 1597573)) (node (lf 162734700544008) (lf 9371927874227233570870) (lf 162734700544008) (lf 162734700544008)) (node (lf 6376005711) (lf 1130491477735243802) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631))) (node (node (lf 11610988677) (lf 116554004594699) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 8634031095177303195712) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 1130507971483648042) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178761) (lf 8560036930209727168534) (lf 3178761) (lf 3178761))) (node (node (lf 14228299922) (lf 981890277923356696) (lf 14228299922) (lf 14228299922)) (node (lf 140200551833759) (lf 9150639019429028773972) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442787) (lf 6124949611188743929864) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 972868784883367974) (lf 3391803) (lf 3391803))) (node (node (lf 12819112095) (lf 954857684774584364) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 666609718919331852) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411765419) (lf 972878683709308936) (lf 131407411765419) (lf 131407411765419)) (lf 3457381))) (node (node (node (lf 4630618117) (lf 100062403674123) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 1144019866924613690) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513254010252492816) (lf 1103472079396962336) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1121531563521933496) (lf 693635711844433940) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1433739) (lf 1117012562409111563) (lf 1433739) (lf 1433739)) (node (lf 11437512780695877238806) (lf 9371972915721065496640) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905995) (lf 16845832272) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 828753601236353050) (lf 3227927) (lf 3227927))) (node (node (lf 13745439023113) (lf 1053958868151468056) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559225) (lf 1144042956669141078) (lf 12953559225) (lf 12953559225)) (node (lf 128108474425509) (lf 8191020976244990836744) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178821) (lf 111063023091786) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 1130512367516958732) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538449985582) (lf 7969903241739952013320) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359091))) (node (node (node (lf 73735) (lf 136347495383051) (lf 73735) (lf 73735)) (node (lf 846771849111306380) (lf 125351037157434) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 1103509462792863776) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 828753600833699860) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 1144042957541720170) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1053952271081717832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1130512371275055172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244321) (lf 8781397866791225835556) (lf 3244321) (lf 3244321))) (node (node (lf 6107389979) (lf 1117018059967332376) (lf 6107389979) (lf 6107389979)) (node (lf 14161600707) (lf 1117021358502264934) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7305604282303086018568) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 1044942872669454404) (lf 3342667) (lf 3342667))) (node (node (lf 303139) (lf 7379562420672666271798) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 1130496974890811412) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007715) (lf 7305577262904345001996) (lf 1007715) (lf 1007715)) (lf 3391869))) (node (node (node (lf 900799099506311300) (lf 1116998269764829248) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 139646433280058) (lf 16040452263) (lf 16040452263)) (node (lf 1098995421161226388) (lf 1103509463061299236) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1148555360443547838) (lf 7453376399873705295892) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161191059) (lf 100062403674136) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 981901273039814740) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530023070) (lf 1130525565817438282) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326251) (lf 828755801064947750) (lf 3326251) (lf 3326251))) (node (node (lf 1279072873855795212) (lf 1144008871808286764) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 14295834821) (lf 1130496974085505032) (lf 14295834821) (lf 14295834821)) (node (lf 136355080077512) (lf 7305649318299359805448) (lf 136355080077512) (lf 136355080077512)) (lf 3178841)) (node (node (lf 6912532515) (lf 8043735279319965663286) (lf 6912532515) (lf 6912532515)) (node (lf 99740291233317385788735498) (lf 1103469879702585366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056403) (lf 828750301761896460) (lf 2056403) (lf 2056403)) (lf 100064618266648))))) (node (node (node (node (node (lf 548869) (lf 116557292929048) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 9371900852629469298742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314800843) (lf 134702523662358) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056518695862450) (lf 6125057699778824273932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 106507) (lf 954873081494143048) (lf 106507) (lf 106507)) (node (lf 1581229) (lf 900825484362317888) (lf 1581229) (lf 1581229)) (node (lf 47834326425623) (lf 138001058676774) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 8781541973183208931348) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 116553870163992) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 1144030862041071700) (lf 69823350956087) (lf 69823350956087)) (node (lf 14899937440) (lf 134705744511056) (lf 14899937440) (lf 14899937440)) (node (lf 3375413) (lf 101166210482214) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 8412580083304722071596) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 1130512367248523272) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076801099) (lf 7010510420318724866056) (lf 61030076801099) (lf 61030076801099)) (lf 3440987))) (node (node (node (lf 1335435) (lf 900814492802809900) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1053942375477198902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 138001058578458) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7231799298206673846292) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 1117009263874179083) (lf 647185) (lf 647185)) (node (lf 20669825044) (lf 105559962075200) (lf 20669825044) (lf 20669825044)) (node (lf 12691760790363645214744) (lf 134701583564842) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178765) (lf 1071957876451164182) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 109956934729752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9371810785588483047582) (lf 1053962166686400598) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 59930162520133) (lf 5682263782215928414216) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211583) (lf 104465953325118) (lf 3211583) (lf 3211583))) (node (node (lf 12819095703) (lf 9371900847131911159852) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1103469879031496716) (lf 1646665) (lf 1646665)) (node (lf 1126029114627145898) (lf 855758701360300040) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3457383))) (node (node (node (lf 10000343173) (lf 109960223064122) (lf 10000343173) (lf 10000343173)) (node (lf 11068532857727317475340) (lf 109958008471610) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 138001058627616) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 7231844334202947633172) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 125351171489803) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 9372062987713613070400) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 134706147819630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522841) (lf 6125057710773940551712) (lf 3522841) (lf 3522841))) (node (node (lf 18143619751945) (lf 6845808664) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 1053962166686498906) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867796758692) (lf 6124994647185017716744) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3162439) (lf 1071984267011932264) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 9372062976718496792620) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1130525561656688652) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 8560262102494514708488) (lf 16040943791) (lf 16040943791)) (lf 3252619))) (node (node (node (lf 1237127) (lf 954868679756480523) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 1026940568519524410) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429731908) (lf 1130496975964553252) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69826438225983) (lf 855785094202769428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319057) (lf 1026915279751708696) (lf 1319057) (lf 1319057)) (node (lf 136352328261814) (lf 9150566955237920948296) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 1130534361507938372) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 1044936279626416164) (lf 3309863) (lf 3309863))) (node (node (lf 119857371897994) (lf 1144042956669141016) (lf 119857371897994) (lf 119857371897994)) (node (lf 55530236715075) (lf 666607519896076296) (lf 55530236715075) (lf 55530236715075)) (node (lf 8121032807) (lf 6125039683181291503624) (lf 8121032807) (lf 8121032807)) (node (lf 3277139) (lf 1044953867785797712) (lf 3277139) (lf 3277139))) (node (node (lf 6778363941) (lf 864791190858891318) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874296258756) (lf 1130507970007253012) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13651140118577370775602) (lf 8559955859918876213260) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 5771558923) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 1053942375477067830) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13557596300) (lf 1130512368188047382) (lf 13557596300) (lf 13557596300)) (node (lf 2023543) (lf 8560027917512914272268) (lf 2023543) (lf 2023543))) (node (node (lf 1155211) (lf 1026930675263766600) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 8633977051981774651456) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 137999850012710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 828750302432985110) (lf 3326211) (lf 3326211))) (node (node (lf 204821) (lf 6845579288) (lf 204821) (lf 204821)) (node (lf 96111964126363120197550110) (lf 9371927890719907987540) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1130531064717836382) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 1071957877524906022) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 900814489246040108) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 1130522262853320712) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261609034) (lf 7969741112153366380552) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3277151))) (node (node (node (lf 1597603) (lf 1116987273641295883) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 9371999931821271629878) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 1130514567479771162) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 8559964871516177481748) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81605370723245044590002182) (lf 136348502523990) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 8412697187890150195264) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026697) (lf 1130534359763107882) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 6051252716781923729434) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 1053952271081603096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028256) (lf 1053967664244621398) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162274341) (lf 828743704423596040) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 972885284000301124) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1116987273641639980) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 119856096297018) (lf 11074117765) (lf 11074117765)) (node (lf 11611234445) (lf 116554004594746) (lf 11611234445) (lf 11611234445)) (node (lf 6107586627) (lf 891800695404544032) (lf 6107586627) (lf 6107586627)) (node (lf 2056427) (lf 8560009907512451268628) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 128649974824971) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 954873079011115080) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 1130514569895690302) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 101165807829024) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454868) (lf 1026940568519524376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5570617411) (lf 9371999951612480929882) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 7305586267904576503816) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 891817185193279550) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 100061329965110) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 1130485979774369812) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712696787118) (lf 5903624713299868942348) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3449251))) (node (node (node (lf 1677795333) (lf 981890281211904064) (lf 1677795333) (lf 1677795333)) (node (lf 1433767) (lf 1144034160575987770) (lf 1433767) (lf 1433767)) (node (lf 12544200349672429617172) (lf 1103489671851704356) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14093884496544365527102) (lf 972878684514615316) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570207763) (lf 1144008871808172056) (lf 5570207763) (lf 5570207763)) (node (lf 34638576115755) (lf 9371972920119112007752) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070927) (lf 1103500669249847366) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 8560172045895129923620) (lf 3457321) (lf 3457321))) (node (node (lf 2214813709) (lf 7379517379178834346028) (lf 2214813709) (lf 2214813709)) (node (lf 11953868501719538221060) (lf 1130488177992351752) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047258185) (lf 720650712538939400) (lf 7047258185) (lf 7047258185)) (lf 3473749)) (node (node (lf 94569074278532) (lf 8043681236124437119030) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296242312) (lf 137998642053140) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007251) (lf 828747003226963980) (lf 2007251) (lf 2007251)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 6845300747) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 981884781170737206) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 1103509462121775126) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 891789697402585100) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1117002668079775816) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 8043735284817523802176) (lf 417811) (lf 417811)) (node (lf 48934106603545) (lf 1130534359494672422) (lf 48934106603545) (lf 48934106603545)) (node (lf 3514795) (lf 7969732112650693017622) (lf 3514795) (lf 3514795))) (node (node (lf 5704425477) (lf 900825483422728216) (lf 5704425477) (lf 5704425477)) (node (lf 140200686117039) (lf 9371972926716181774420) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789635) (lf 5682227753418909384712) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 891803991053746214) (lf 3424567) (lf 3424567))) (node (node (lf 6375858207) (lf 8633977040986658373676) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 1130531058946473992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176132714901618730) (lf 891813890416492552) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 900819990092513334) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 981890277923356730) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040845519) (lf 1103509462390210586) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 7010456383720266088468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433745) (lf 1026940568519524363) (lf 1433745) (lf 1433745)) (node (lf 65424633159703) (lf 1026926275002662976) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189259) (lf 138001998348358) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326223) (lf 7231844337501482516506) (lf 3326223) (lf 3326223))) (node (node (lf 100066162565254) (lf 981901273039798296) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953575609) (lf 136347495743574) (lf 12953575609) (lf 12953575609)) (node (lf 13134568224772871192612) (lf 7453151213295266594824) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473729) (lf 999907981276201030) (lf 3473729) (lf 3473729))) (node (node (lf 12953329809) (lf 9371927868729675431980) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745223) (lf 1130507969470382092) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324271) (lf 891787498379329544) (lf 69826438324271) (lf 69826438324271)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 128651921014842) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 1117009263874179130) (lf 11611185293) (lf 11611185293)) (node (lf 14295916739) (lf 137999447359520) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 738671708118220820) (lf 893021) (lf 893021))) (node (node (lf 2214731785) (lf 1117021358502264843) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 981894675970048072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868826) (lf 1130531062570352702) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490077) (lf 828753601907441700) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 1144034160575987736) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 9150639028225121796196) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 5903651732698609958920) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 7969885260326791331908) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 1053942375476838454) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 1103472078591655956) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 828743704692031500) (lf 974947) (lf 974947)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 105559961894923) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 1144039658134208570) (lf 12819226795) (lf 12819226795)) (node (lf 1098997070630109380) (lf 134701180911652) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140203773386943) (lf 7305793440084505690132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 100061329932312) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 9150639012831959007304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587295) (lf 1103512763877933126) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 972867685371740196) (lf 3244331) (lf 3244331))) (node (node (lf 6241394701) (lf 900814488306401324) (lf 6241394701) (lf 6241394701)) (node (lf 14295802051) (lf 1130493675550572552) (lf 14295802051) (lf 14295802051)) (node (lf 15638241481) (lf 828752500516749320) (lf 15638241481) (lf 15638241481)) (lf 3408215)) (node (node (lf 1026915284114751620) (lf 9150485880549023481910) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 1130531059751780372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023635) (lf 693631313797922828) (lf 2023635) (lf 2023635)) (lf 9060401163)))) (node (node (node (node (lf 1204359) (lf 139646432641035) (lf 1204359) (lf 1204359)) (node (lf 162734700527624) (lf 1026920777444524086) (lf 162734700527624) (lf 162734700527624)) (node (lf 7449747535) (lf 1130493676758532122) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 6051207677487115059220) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 981901273039798283) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3422855189) (lf 9150539929242110165056) (lf 3422855189) (lf 3422855189)) (node (lf 66526426865737) (lf 1130511270018580522) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 855785094336987158) (lf 3211529) (lf 3211529))) (node (node (lf 116558232961156) (lf 1026926274868150296) (lf 116558232961156) (lf 116558232961156)) (node (lf 864796144030826654) (lf 9371999948313946046548) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1053967672365564066) (lf 7305541231908302716936) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3440955) (lf 1044926379995037734) (lf 3440955) (lf 3440955))) (node (node (lf 14966595743) (lf 8043735273822407524396) (lf 14966595743) (lf 14966595743)) (node (lf 927851487757353094) (lf 1130484879725854732) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 999900281473581064) (lf 129207851638955) (lf 129207851638955)) (lf 3506533))) (node (node (node (lf 2483200005) (lf 1053942377423388726) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 954873077803057210) (lf 59926403964941) (lf 59926403964941)) (node (lf 184723389923344) (lf 1130493677161185312) (lf 184723389923344) (lf 184723389923344)) (node (lf 1121531563521802424) (lf 6051252713483388846100) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1695883) (lf 1695883)) (node (lf 105015777091763) (lf 1053947873035337792) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909905947) (lf 134704671424600) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277079) (lf 891813891624452122) (lf 3277079) (lf 3277079))) (node (node (lf 48929945346069) (lf 1117009263874179096) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115557171361) (lf 1144050653250650198) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474179749) (lf 8559955857719852957704) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 118759604551760) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 9371972904725949218860) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1130514566540247052) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 8560199052099731406856) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3391859))) (node (node (node (lf 188423) (lf 139646432919563) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 6845808698) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 1130531060557086752) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16779215036) (lf 7231871355800711905300) (lf 16779215036) (lf 16779215036))) (node (node (lf 10805715085) (lf 94561892663320) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 1117002666804428872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 134703328395332) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 7453250307880231714852) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 1144039658134208536) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 1144050653250650214) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 693629114774667272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178833) (lf 8560262135479863541828) (lf 3178833) (lf 3178833))) (node (node (lf 6778298403) (lf 7822284278442500816950) (lf 6778298403) (lf 6778298403)) (node (lf 128107668906181) (lf 134702523645972) (lf 128107668906181) (lf 128107668906181)) (node (lf 1007667) (lf 7453151215494289850380) (lf 1007667) (lf 1007667)) (lf 3416479))) (node (node (node (lf 109960357789828) (lf 1116998268757737483) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040583343) (lf 1117021358502264890) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070629994644) (lf 1130531060825522212) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1148555359906676926) (lf 891794095449096212) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10403111059) (lf 1053942375476805656) (lf 10403111059) (lf 10403111059)) (node (lf 12886450348) (lf 1026937269984608340) (lf 12886450348) (lf 12886450348)) (node (lf 14967054497) (lf 1130531063375659082) (lf 14967054497) (lf 14967054497)) (node (lf 3391789) (lf 855785095410728998) (lf 3391789) (lf 3391789))) (node (node (lf 1279072873453092876) (lf 7379562415175108132908) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15369576645) (lf 134702523547656) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 738665111048454152) (lf 1925227) (lf 1925227)) (lf 3277145)) (node (node (lf 3691372583) (lf 8412670160794827784246) (lf 3691372583) (lf 3691372583)) (node (lf 14698537163) (lf 1130491477466808342) (lf 14698537163) (lf 14698537163)) (node (lf 2056371) (lf 7010483400919983849484) (lf 2056371) (lf 2056371)) (lf 100059182202891))))))
set_option maxRecDepth 524288 in
private def p34619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc6134ac58c9a193c881830306122b12881c64d0c9e28bc18289e89ffb0cb47fe871aa2030c1c4eb50ff85260a8287ecccf084a336287cc0910c9e43e287dc1a3065143e611a82330056031c80c50f7833241120fcc1a103f143d60488651006a2f9c879c0f902d143c614c830905ed43be06f907e8fd31fac3f4900aa1db308c2c58c2e9f0b3e145b750eb8192173a852c0dd2149415607c9054a06b02d405d9034a1af435c8758b9f02da2e92875c17502de2f42874c0b90b9d411e03381a7208d432614990c8a16f42dc5fd818517fd439e0c18c43030a061c61181f91809420e84185b8a1cb049c07880eb17a116e603086b30dca02bc2dc8204a1c7089c870c0af20c21bd203fc04900fd437e328864f194a3f0c65150dd8382154c10250db8f8e1b8a5eecc0517ba2df486cc13d024d435e5d48bd502e6307286ac1a7058a4342869c7c70d4143460338136a19f162c64650cd883e323a865c05f015e421c09750c985423fcc17b50c78fd61c6a862c3550829430e0648328a183194432790bf9f8633b285ec2a12177401c31750b989fa32aa85bc187031a307285ac0471f6542ce32685ff0be6067482c82db065142c6646855319d142be328864f184230bc2a98fc318593e062f386591f021ef2379c6ad0de602bc0af822aa15b33b48548d04a1571f6437a50a98866425a853c6ad0fae1a9a852c08f008a027a851c425085233a2348c751015e1a4435b50a18d6202ba84fc7c70e95427637387910e9d426e0308063191542661a684890735425e328864d09f942560158236a127162c1a684c107f907e604881f8a1233f0c679508fa08a309a846c04700f1422e84380aea10b421405750898f8e1af2843c6bd0f8e1ac2842c6b321073ec409350818112022c611507f811e40d283ec7d70d7141ee0348078a0f302bc81dd03b0d3941de13d80690586081a367c7b50d9d41c632781cf046d40b68168cc92073193419b82c3064140b681c8c81205a41c464b8211173201147cc5039a05a095c81c5073831a049a816cbcb20be318481681a320e540b6138864d205a0c9283ac7d90d9541ce0b78c3aa0e340e432680b5016e0a14192506f8ca2193c3268fc3081633e46738d0b075241a4688906d885e13f2835c7d70e8d41a620d806320cf0644832c0af20c71a0c35650618fb21aba82fc19d0c9a09c482ec33b064940de81b816f011e2f2a817c5ff0be6019c03482db205d416e05a828ca0b319340ce83390649415e06e8078a0ab068c80c5053809e027a828c6bf0f6a1b92827c6b90fae1a7281cd02d20721934826c27106493e9e04a8fa68d1b1a343735039816a02ec0d1819d2071412e0228078a0931fb43d6c7df0f59411e1628130a07b1b9c057868d0d6907e6328903c83e307c400d81f8a08b1944821c09102cd41061f08f8ca07f024481ec0ff02d540ee3eb86aca07330ec630903782da05bc5fc8bcb206b013404f50338ca2193c2138423206333e47e18d00a05f193406080c3065140b619b8cc8a05702d405b8328a053071c103502788ea047a812c1c70411408e2fd85eb0092012c2a2502181ca012c03e501f80d60d4c1d0501d803a00bc0f747db8fb6196280dc0e300f140663289017812205aa7bac43309f90c8e3088f7486430c8c0638320a02b193c326827f0b9e1c6606483248d3718341be84768d331a6438c469385ee1c6c38e869b0d261c1c3e48715054218bc10982b89fe73fcc38d501383a2074c303501188d21dc431886978d2e1f4a807c60d0cbd40360ae817aa01718447fb4fe59fca1c6a804c2a3200f1f2c802c7df0e111a563e686950e6a0cb2341c68320071d7c21e50018c4e1824170863e9fff072c0184ffd8d361cc2336c61d0cd93fee34d8731065d1c4e3f587129ff315ec2e94ff78c8a19b2385c70b065e1a5439a4ff58fd23fce3f587069fe30a8c0e6c659039a1c2a7f7c12505753fb6148820305711f063e085e68edb1f3c3b647838f061fac3684feb8c9a189433d4fe98e1e0554362c6970d893f9e3f587829fcb1fac3e44fe381ce0a327f0c6090af618ea7efc4c70bce1e1c3e787c09fbb12347edc7690eeb1fac3ba4fd98daa3f5e3e7870a9fab0a2c14180cc9fa700ac016851e9fa304942474fcf84ee08ba7e6c38308191146224845106de004c39e87d70d013f2e202840c8a83182c2a04fc9888e119a7e3c0651f8b039403c407f80ca0f9403f4fc3812a10b41ad84089f8303dc08c4fbf9f7e37041d98db89f7f3edc6e183b71b6d3ef608c802b03e93eee3268fb985fa197a7dbc3c9076236ea7dac06b07393ece03280e300f53ec63da86be9f5f14e47d6c6590f3607363e787e08397072c0e686069f5701ac216839c9f5302543278b911f4f10bc2044fa581c63e8e0cd81b89f43174c1398f9f886e03327cec419087d3e6e0718f9980ca01e27cbc0e300ca0f8403d4f9581ee046a320c4b10c813e4e30486409f231824312863e9f1f19343278a809f1b0194072807c9f1701947c4c3e300f93e1e21d87470fae1d7a7c2cb8909822e427c1c4c50cb21e0c7c0c7eb0fb53dfe13c82329efb073c1174f7b8c5e14cc7bcc7cb0f331f7c3cc4f778bfa17bc32f4f758c5e19ac7b9c7c91ee31fac3f44f6f8c2a12743184165820e05927b6c6170c613dae22b845900613da60e78275041d) (ReplayFast.packedGroup 6 0x92c11a513d866e0b7a83bc1c720ed44ee0e3913984de44de0348208a26b00cc01a8bd912c22e7a899c16f175d44c686986a8a25f03c4093512d85e60892895c64d03464132894c2190dde1f420b3c0910ca209bc14680b502cd448604886512241449e182832ca0e30c3487b9070a23b09b411b48198c9e2062838c30d222641c2881c6b90fae1b6c0d95071a08a0c3238ec7df0e394086248850297a30194023901a92cf2c7c4a9c29320110c361868bd122362dbc4a9910312cd30ce3a5839692cf254c1868bd10d2617fc2f9864d0c9e30cc5fd82d905be0b841a18c1d0282259c488896505260a8c388873b0faa2c7c10b8c1f00a6071c14381ee98670c345e880f720e23084108911c92a71a4c6198953204241c42ff85f305ae308410a8c39220b18e417650718d260b1c613502192a640840388c2900ba2fec882814104de3074073828d047241c40dc51258eca446639786aaa0e32fec0c9864d0c9e02ec0cf9071186a308c8408263223230b42448aa914c20c1459e511980d219443278fc3185e108c05786af0fb21bd4113908f837608224a9c95300ba1a4c15486510c9a193c82f8271183a0c9484780d70306069c0d58bfb186a050403b869d0fae1ae43aa812d024e1224004800f185a3f0c617842307fa139c4b349538c9a01d48108271064a06ac4a98c34a04330a446dc64d0c9e236a619cc33223240841e58c30a23f0d4c1ce51198c9a417c13883250356140a810d021187230cc1868bd122323084882821101ee447660f80530231446602e869304de423c872911900ee051461382c717f5446635087c70ec617446188c3b222b107c22050e581b230c2847c033006e2e94829cc1f2047038412b828ca04317ac2f9855d0c760bb46134961811e038412b90528e131f3439a430d861a309c17689610e122dba4b0c961061a1a4c1769021027a052c5fd8c33058e18e4610821518714086321864d0c9e259c4888921060a43224b0c30d0d2619343278c2705da1c245b78211184240e41638c2917f604f446dc96712220c144904709821617ac32785fd00ca1c6c23c847d095e4082186c10f061a2dbc46d8709183d236e032864f03ca256c8118fc49033073c13a82368e13236c7e3430d8d26309c170810b0c9a193c8478967122220644b2830d0fbe1f2c58f856712c10c36149805d0d260aa432187090e3a0a8417b82fb03ba0784108830b061a089c61086f7058e1f1c5fd86bd21c9423e0a3911491b7042c2f5864f0bfa015c23e871b821e045449e46938d261c6c88c88db17a2043c84748db91b606bc8229113834a1412345c7910d15441e60a86671835081e1378206a05318bc4e2c6590f961f7c3ee48dd8e1a1bbe3dd86ee91b71a4c38d88db158a441c326864f223e0c2446e8c1d03f22ffc1588c41205230fc0f0828713892376326864f0e361a4c18488dd0ca2444c38d8693211e4474892812503362fea892c6930e36423c46d8137223a04945fd511fa24a447a81dc0af207601da892c64f1082194488c912522262f42892c6930e36423c89288db027a449c5fd819b026d449e32788410ca2444a892d1250c9e2104328911316dd449688c871b0d26038c46d85eb0c9e17f484780790092012c811847d1442280c0f2811317b1447e327884122321a4c38d88db0ca230745ea81f917fe447c5b980e5224701e4890c01902d1447e327813d11fd4466328911921e70244879511d8c9a193c50783091679236e326864f11b60c2441f51198e361a4c562910710b62fec847911916de446e03280471f8944660a08c27222b0d0c60e508f8c9a193c47f830912cd334e05a80c12119216e03380f702691c6e669885b17f61c6c61a81a90c9e215c09b471b8ca2193c535871b1f1d216e669864f10b61a4c56291070ca207e40b38169016a066400c80f917fe2f3c0ba8ba1050e027a82ac4490946137c80846978d2e1dc2814c26f2051334e32789d71222049453046938c9e1a4c669910f185232cc82a8be712220b8c09d834318914156328864f14d63e3c07c9019034a1c6c66a4cd38d26193c42d8cd32232193c5e8810f1221334e82a8c27166b193419b83208e37139c53046938e3644543498b350c9e0cdc4f44b358e36309c0d1908e8e3732cc887864f0d26193451785eb0bf6190c14982f70e361fac38387c905420a8c0ed81e51442150c2ae8b1f145a18e447f813f19a52c7e308862e8f0b1fb438bc7df0f091a4e349861d0532190c17b871f0e4a1f3c39d87170fe60ae410186430cda19443278b4709ce2cd2349c2990c8619343278b1f16c2185c34951198ca2068c0b34b1f8532193432182f70e361fac3838b1f1966309c88bc1a304e20ca258fc5eb0bf6193432785fd12ce0a8415181db03ca042c0898b59163e150c31c8478a22b190c88a82991ffa0bda4a9c6510c9a193c4b3895309ce252288ac64d06560c846148091221e194432788ff222a33540d2816b003203e45f3813b027a31247cd8b82a22b19443278a190c9a28bc2738a0e9ff73fec38d51138332059a3e6c7cf0f99444635a80aea21f30a40fc8c0aa21b07e4613477b8ef61e543f8476b8fbe1daa885c293054544262048ccea20308dc64e4ac58656193c56291011f1d441e3278ac5147144166108c290bfe17cc3278bfb05be0ac456289d6a207)) (q (ReplayFast.packedGroup 6 0x308a2dcc2110562099c0c180c9018e19343278089120645ec8be81c105e6276c187872b0f6a16e42e78c6092070844158819f12062f6c1a18cc29207240c1798a3d068605743724a3d993644fc63549038ca228f44e843f38d7216cc0919113018e414c48183f3189230a40448211042a32cc1a18c9487e7031c09185b320a6240c35c90b32226307407880890306084410a8c4722fa317c62c8b34864316cc0919113018e0fcc8298321185242cc60e5053833e06ac624432181e202241f9832b0d7216cc0918183018e19344818211042a32548598321188e45f462f8c59855245ec13091790856432c2418c590c72459a64ac183016a031c02e8c7f18da335c146913f204617448bb8239193a2edc66c826101a210ac87147bf8fbe1efc2f3490399aa42cc62d43f386561ae42d98123222617fc2f9830105620b7c8c18ac512062ad41f98bdb8112099c0c180b5018e0174108821518f6343c146913f2046174411c8cab178e344468281c105e6034420f90e104490fce158826707e52ed611c822487e7067c04483f318a2315c0c1805d01b20ed420d906487e7067c044818300ba19443278fc318a60fcc62b80d9015e1ab435887d70f8e1d7c35e843b00ea44ba55acc35033e3072481c2b123060cac55a8bb5060a240a5dad1130ca2193c5da8489185a3f0c8298410976b19345094ab5a306057451ec64d13b6240e27389ce8d7316cc09191130192031c05d86510bfe17cc326864f18423104859819f05be322464886b90e5213046468fc30812322c0178489046e320c17989cf060e2992394c6510c9a460c181830714dd1ae62d98c41033e32440638123216632242ff85f305be444c61080c90176194432786b9190608dc119802f0812323426082870dcb194432689e3156a0c2451b46b98b6631040cf8c91018e048c8598c8922263084328864d05e61ae451e8a3709ce28d235cc5b318820d0c64345b38d7216cc37282a9166a321a372c6e50d7216cc8898c210282035c0c1805d220644ba37cc239206916ce2d982a9166a1be41088c6a8df3444c8a08c268b67444c37c8c27066e16ca37cc16f0b66084419b8bb512c231aa35cc14101ae444c0c1805d0df21ca4614912f0d7205bc3eb8c65176e1a7403b8961006e31b2394c1830df2240c372814101ae031c05d805d0c9e099c108821517b608cc64a912f0d7a05bc3e38729061e0bcc5d8896118cd3256889864f018e02ec1199081030601748388c39184607042e88c311876107c2c580af215e1ac486d820497b7240c37c82870b65240e37c91130dca05040c180c700ba3084644912f17b61af45d787c70e52455c641826305e60c3a37cd1130dca05040638c95184232245ed8baf22ae320c17986f912052f6e889816f18411be60b68bdb050e40d2372c64d06561b9415483210df232561588c6518fe32540198037176e25846364c95a22630a40788089035e050406b80c9018202ec02e86510c9e01dc34e87d70d02004c1a28409199e14241a4834d199633341e9839c98ff031c05d864f037607048804c6599a20e9c06480c1076a0f04666911f19951be6195864d0dca0aa4190814119120c0c18389148dcb0cac0a080d72226060c02e85b31842022489786bf0f6a1acc37280af0df2319410b8c9522aa44ca37cd1131842258489946e58192031c326864f219a46422d9d113019202ec328864f233216cc8388211183e44fc10a8c390ba230ec8ba90ec8b6701740a08183225e1afc3da91990df2035c02e8211042a1b942d9826922da1744656913f18fd1b9606380bb0c9e06ec11b816f176116ce3598089030602bc37280c9018e1944326864f040a173c8b685b30b722d3c0ae8a80a2db32bc89f8c808df301740a08183225e1afc3da86f90dca1acc04480d7019202d4063864d0c9e070413080af040a0a342e78239044e08948b685b305e606ac66c51998282035c0c180b5018e01748298089225e1afc3da86b30dca1be4108821522ae0a34811823918ce31fc0e082610ba2089c05782050b663202829d113018e08448295197805608228cac0c9018e193432784250b9e34428c9c58b19f946462e78c96a31f09ac657518d8192031c06080bb0ca2193c6678409231700bc1075189875e0e5a8c3c0c9018e4616326864f0b9d40ce2159032a2f345e462f51838ca2193450e830513a146066298fc318a1444e0cc9112a2ff1ed4395517d988644fc61f517b81ae036462b51798ba231828bbd13f193a032406380bb0ca2193c81185d119b2162c6679175a18a10228b9c32b22e308e4146516f8ca2193c211842718223f0c607516d84c20704045864d0c9e1acc37280af040a16cc2e790331a21445e3269116a0c3004c05790610d0945ae3c886faa2d30b1459a516798920cdc176516581ee4582396c72d061e0c4417986671872174461d472d8c9a193c39687910d6a02bc215903322c709cc2e7515fa2be30ea89fc1c9227d04d60338134a2c3019c0d48132a2bf0bcc657515b80ce03dc8ad47418f8e1d028aec06722b7066c09951598e5e1d428aac25f22ae320c1329154a2af023c327824f046545562e88c96a2a7429c0575151839207ba8a7c7d9229b1abc057514b86860bb28a4c2730ba5451e0498818a28b1c24198514381c20a328a0c16f12c22ed289fc64f0126) (q (ReplayFast.packedGroup 6 0x3b48a390810306017405786b10f8e1af406380c1188630140a0912f204b0aa41064c0d8192031c328864f230a40cc679919521991afe328864f206113b6328864f199a33547e184c1199d06b686f84c11955056681284ed230e03b48a386510c9e056435f8a6b035a06ac64e8cd9181a42462c58cce835b194488381590c9e1afc535864d14de424c8c39113035a40b437cc5b114d11afe88390932266461c0ad86f903561afc8485107a12613b48c380ed228e194432781af033a316c64e8cd9181a302c2448ccf0b1613045934c9f993a099466c46bf81da451c8898183019202ec02e86510c9e06b481682651886301465584890982460465286bf08121ed41a283550e9a0e541d78c9ea12713b48999187222603b48a390810306017409181a718be327466c8265015e1abc3ec8757181a424c6674c0d81da032406380c1017619443278c3e82b313b48c3911301da451c84086510c9e05740ac9107035e066c0ce8c5b1816327466c848904ca2c9c2c58c0ca20f1be40d591870df240b40d380ed228e1944326864f212209946028cab09122c9c2db8b2aa1231be40d380ed207244cc88991472102060c02e80af0d621f1c35e8c47181246042448cc28df313b48999187222603b48a390810306017464e8cd9189209940b6816f015e2f9c5db86af12c240d43ec8c6d04721a1437a909089db44cc8c3911301da451c840818300ba459c05786af0d661f643da86cb0f1e409437c819b033e44d484086510c9a13b4537816101e2441a276d15f05e630146558667091213b289ad02502ba030406380b5030603b48899147210244cc8c39167204a1be40cd819f22e619346578c050e5a32aa812d18701da032406380c1017619443279177187f45542044bff85e645ca37cc6f9222603b48a390812266060c02e918722ce02bc35787d90dea1b2c5ff82f302c20034112823922f12ffe88980ed228e4204899818300ba461c8b380af0d5a1f5c3af8bd58e8e32a237cd11301da451c8409133030601748c39167015e1abc3ec86f502ba40948be8bd5000a00dc89a8c67175a1be41124bd5a22603b48a390812266060c02e918722ce02bc35687d70d3a14140d48c3f2306315c5ff8bd5076a04f403b518389c2056c88980ed228e4204899818300ba461c8b380af0d621f1c35e816d23062f3c226918e987f14140d480ed228e444c840918722ce44cc0c1805d015e1abc3ec86f502ba1ac43e3902522fa13840ad86bd0d5a1f5c3af8c01187e121c8c7874718ad463e88980ed228e4204899818300ba461c8b380af0d621f1c35e86ad0fae1b6c34e8643028244bc03b81b305520ed45628d0b195246362c185890559462609e8128a30705b48c08bce987f444c07691472102060c60091811752310c8c18c3e980330145d08c01230740d45dac1bf1769460602e8141025145f60b78c43187e06fc11d8224a04b03b406380c1204945e688980ed228e4204899818300ba461c8b380af0d661ed439580b5018e0304187c20d051a0aa4195830ea2e7017405786b30f6a1cac35787d90dea082410681bb055208948b9830ea2ef03b48a3911322eb41c48768c3aa2df162c1fe516784c6463a8aac02f041144ce8c384290836342a62dd05319aa067462d511fa1a61d8a884c58b07f1439613182f3001e00440b083f504551cb6244866714c90ad621286510c9e1cb421590e4855b0ad41568f80a203199c26084eaa1cb10a40cf8ab4a19b3f0c67e50b380220fe2606c183181a19443278ccf231a3f0c1548ccd21471224865509181da451c64e91132102032405d805d0ca2193c01b81bf0026089c1a2858b221132560a0912e98f7428c67c84211a01317e66a81a91815316635680ae987317446844c338ba230e260ec5d119ad3036328864f0846109c6678fc319992f6e5ed826904d632225edcc9704ce336259ac225047240da55ad09119f92a060e4821118f528f689f8211183d240e1088bac906b19443268c9d194a199c2608b4a8b67154c8c440ed8b6603b40cd85048e8f0ed421d43fb8b160fea35cc6510c861934327866705e629bc1898a81098212fc25c85890b0632341f9c2b305563e02190c58b14d503b619080c70176193c60180ed180a08dc0e48211180103b61908c0301da306c10a85d1183103b61908c0304c216cc60a916f22262fec0448183018e0174328864d0c9e03b460884c10b162d3c3338c0b21662ffc06b80af0d5e1f643ab83fa81db0fcc8898bfb0112032405d805d0ca2193c7e18409181e00b400e834506aa154c6068039075e0e5c3a387490fae1f6439e868506de004c23080ed02362f3a2d9c321222617fc2f9864d0c9e06ac0d482df18162fec6018211042a300460c913f180a0bcc2e88c1b0b66080c4ed85b113ad16ce19081a91806444c5fd81ab18160844600913f180a0bcc32685b90b6629f22dcc64f14f116ce0d483211806085460c85d11836444c5fd81ab18160844600913f180a0224133819f17fe035c0c180c901760174328864f0b1616d460880af1f8610243588c13181e0d143e383b518650fce06380bb0c9e06ec0e0823718090c862ff85f3024616cc35c832107e60c0416f85b88e5b19443278425085246022dcc2b104ce444c0c180c900ba084410a85b9183a2ad46138c1f068644fc87288350e5a) (ReplayFast.packedGroup 6 0x1ab43eb86a707e610e411982370472072425cd157097212fe01980988973240c5d744398cce2ed4819808903220c045ed805d015e1ad43c887b7035a320c2a985be87e7025404480050c9e32bc119823704720724640906f006e02645e54159976a130481981910112017467d80d902b2097c05786b30f6a1cac1368ca507e609c466743f384de130435c8d0082b3130467d80d9176a340425c84bf20660644044800500ba19340ac8439194a099405786af0d621acc3ec87c70f6a1bd435e872b07e601a44308ccf06520aa4166905f193e325462948619a021934179866710c20334073850487e7001432683f30b13442466743f3991a070413281910112190c1798667044a08ac18985ab0b120fca21cc64f188505662608cfb01b22ed4680903303220224002805d0c9a031421c838b02b2329413280af0d661ed4395910709da442619283371971441e2608d0104ca0644179866706260aa410686b98322099435c4159817e13043278158976b2ed421890fd84e646125dac273176a461266ec41900ba0d3466e509180ba33761da8396976b2ed467e8d0519ba3354002864d064a2ed4834c337198533765da843519e60ed405f841901b2022402e818f150232ac13190649503193c40c8237150232425dac273176931960c8808900ba036420e8c01015e337435683c10d052ed6326864f0b9e2ed42608431199e303682f8504976b19343279037176a098c260819102ba022402e864d0c9e33ec06c841d015e1abc3ec86f50b9e02fc0628c0c976b1304328864f18ca2ed404a84310046102281bc4310b9d3e3e20e80d90e8d303605c8f8f181a08927c7c1bb038208246464c0d8472104404f805108192ed62608c65181a2ed486f4c658c9e3294621c09302b320640ac4c0d8126193c13c8237005e19442188408976b130400286510c9e1cb404a8431081200bc1aa8415176a30046548279046d300604480d9076a41a25dac25f01c20332396c64f194a024c40c827902b308dc64681c901db084463a4005a226001406c8c31000a036406480c70ca2193c0ac819d033e1cb48608bb5230a03b46008cd519fa34441798320980303b45da800501b21cb48608159033a1944326864f180229ac5378c0d0cce4242606c0c70192001406c91851a1530060ac819d000a036407682f319a103b6076800501b22f3e8a38ca8976b1cb400280d9218233ec0ac84c1000a03640cf8d048e5b461c0ac819f0336067400280d901da451c6548c1319a20bcc6858d050c9a1cb20acd17b000b444c06480c70ca2193c0ac8005185a3f0c8c29176800b056488980ed228e42040c180c9018e01740028bb5033606740cf82b5181a02bc35786b30fb21ed436586f50eae1e3c8c2864f0ca22f3c7e18c01177e310c078816105e640da5dfcc1b177e3362600cc9d21be32ac8808cae979f303c6518ccd177f03c41798160976b461c5df81ab000a0564328864d0c9e2f3c5da8c651f8643f41798a6f14d616d46004c6599f231ec20f90c0976b2f3c8c380c7019203b40ac8bbf03560ad40d480052226451c8408183016a0174328864f015e1ab435787d70fb21a7436586f50eae3e3c5da8fc3188603c40b082f31892333c632814122de001c03b4c4398163044872916e976b33341798bb4979f461c06380c901da05645df81ab056a06a48a38bcf18852efe0769147177e461c06380c9056a40b41329093a072326a5dfd18701da056460680052226451c840818300ba02bc5df9039034e40b48839093188e193c3288fc3222603b48a390810306017405786af0fb21d5c35687d70d3a00146048141221245bc65c51098192030402e8345000e0e741d38076a20f056465b509381da40d68a38c9a977f1acc3da878f0d5e1f643ab86f50d9642040c180b50ca2193c5df8f8f206a3334829cfc3206f0fec66750358ca2193432782f3176a29bc5358fc32063199c8c94f8f98c2336481b82f3047205840068224977f32746558caf0d6f199c27546a18d6e02ba002c159222603b48a390810306032406380c101760174328864f000a066c0ce819f09da0ad40d68c0d015e1abc35987d90f6a1b2c37a87570e56461c3508fc3177e327c179864309c20ab467e84bf0cce3e3c8c68312993f30542608c10977f344426086be8d43451c0d682f30ca2193c67c8cf30982199c674831308120aa48c542b5856a098c132918519b10ad68a38c9d230a459a002c505035200148c386a1056a3182350c0ed228e05645e780ad02b6057488990810192030402e816d02de300420f8425218230445f68bbf19d205044b0903518ea08e401b81bf044a1bdc3e386870d42004c03b8345074e0e72600c6bf0832342a5e7d0df084a32ba002c505035603b48a39187000a2e868b38c9e800b14140d4918702ba056488980ed228e42040c1805d0ca2193c05786ad0d5e1ac43eb87d90f8e1a7436d86cb0dea1d5c35e8c43176a3f0c0028c6120a6314c156d0e5221100160ad84e102ba06a40d58159222603b48a3908103060174321816d02de2e840a09181225e113415481b3179e00142c185890b160ab466740058282444c0769147210201741158ac5000a319403b4bcf8552190c66c86bf158a16342c282ac97432f3c5d0896118012ed6628816d02de2fac5de8961206a2ed46394c43a226)))) (q (q (ReplayFast.packedGroup 6 0x218406580050c9a193c2c58a790aa62f2a481c0a702b210dc430815b04ca10bc20b80cb0112001402e864d02be02bc35887c70e961b8c62181c10aa633741028903199d056e053815b228e424c64e415b814e056421b8861085e105c06580bf0112001402e8a8122ae056c25c8c9d1906417c1348f8f21ce1a420adc0a7176e056c82f81851751455e04b8410950319343278ca5199e08cc143832482b7029c0ac843710c210bc20b8bb1175e09a40ad40a782b2001454080d9014e338a8aac2b12267162c4eb4ce389ca42b25e1c43319d9029e0ac8a8101ae034406c8bc3011e1c9c17980cf000a01b41c580a7226a43f48998d0b18ae323c20584ff0aa6338c1f48a46a26b01a413780cc814f056421780a6a26743f446dccfb1a16162c8994727978612e465440a79502036406880a7014a033c0c78159018a032c66c8cfb178612e465482f30b1644cc15687d90e4e0c3c143807111b50ab636586f50eae0ab2899c64f178e323a671c3b9075e338a540c65102b21934002906d1501444e1e0843a99cf0254328864f175b10241aa802304de30040664a8182b20014328864d1502105c27e4a819502098c0c781590112001402e86510c9a02bc35787d90d961bd43ab8ce722260ab45d6511399ce056400286510c9a44267c184fca18309bc8c243f3831e02241f94d098ba208546844f83886610dc67c45838dea0224008834f045613842c18f8299cf2a041318089031e017405786af0fb21b2c37a875719ce0ab467d9025876a02240c7805d20c90ab60c780890559339e54082630112063c02e80af0d5a1f5c3af81590e8e0014328864d09fa336621b8d0a9503056454086510c9a00148364a8182b200145408cd919ce09ac0c781590112001402e86510c9a02bc35687d70ebe43048a3902517ab451c5ea5107800a425a860cce704d6063c0ac815b20d12eb67ba8ce882b7024c044805d015e0564002864f04da44fc25c8233046e08e40dd815b21521ab43eb86a7011212fc5de415b8112017405786af0fb21a145d68037042232341a6815a975b1abc3ec86850112017463a8bad069a00cc0ad506984d602240c7805d015e1ac43e3874b000a19443268ca519063e3c812cf7519453e3e2a98cdd1951339e0ac8a81103133668548c7a903332bc0498819192e08448b64bb5883233b2540c6510c9a001421b84fc87e703c415890ca82b32ed40ac83f31502332c21c8cd49997332c044818f0c9e19447e18cd91a2233cc214826500ba02bc35687d70ebe10f46824a8182b20fcc5408caa99b3193c3288fc319b233ca540c09504da2a0266cc3b51a090fce0ac83f3199703646824c65992234443278cf3178f154c53c44b984da455a1f9c15919fa0fcc66a815908730014326827120d20c921f9cbb502b23444212808900ba063c13580af0d5e1f6436586f50eae0fcc8a382ad19550fce5da81591a221094044818f00ba09ac05786af0fb21bd464883f31956162c17981c104550fce0ac8bb51a221094044818f00ba09ac05780930d5a1f5c35381590112193c136915704662f1c11c84be82b7056c0094159976a05641f98439097241bc5da9033011206441f98159087212e4430826500ba02bc35687d70ebe319432786511f863362632ccd114fb40e465e46b980ba16de05785b38d5a1f5c3af87468973064404482f304de12e406c8d0b0cce193403889148973098c819805d015e1acc3da872b00d212e43339025062513b605786ad0fae1d7c7c7443987e605645da85b7087213b406c827119a113b65da815907e616dc21c80950ca2193c065840906aa0d1412f90330322022402e80af0d621f1c3a58271176a218402e84ed191216cc6654439812a194432780cb08120d541a2825f1f8640cc0c8808900ba19341798439015e03648608d0b0cce29f42a98c8e8873097c0c8864d0d661ed439584390cce0c4c53e8c650406323a21cc6b30f6a1cac35887c70e9640cc02e8c9719f2339c21c83af09ce0e522dbc5b70d7241be06b80d919a2417c62b46b9976a40cc044819107e616dc430826500ba02bc35887c70dc61ab43eb875f0c9e19440ac8fc30d7233663a38c0d199932066668325066e32da35cc6b919d9310e002864d17972f2c644490385520ca235cc265000a01743268c8f19a207042a98329055208122dbcbb50c9e19440ac8fc307e60644044864d05e6098c2db866714fa1ae406c89028d73199c819805d015e1ab435987d70f6a1d7c39586b90625300607084148d73199c326864f0ca23f0c53e90330d72154c3a38c8e8d73080c64545b78b6e036468545b784c612e6819805d015e1ab43eb875f0c9e19447e18cf920661d1c68544398c9a29f4101831287e7193c5da903303220224002864d07e6218425c9147035a327413d832908720aa41668c0501e21224865815d14c216dc53244b98d7209b435c8bb507e621840ac80050c9a10e425c8bdb04d22f2e1928337190d12e63278095046e0724119823920660644044805d015e1ab43eb86a70971240e647855319d921868168cd88d732ed46578c8304d21ae21f9c3f304da0fcc12f86b9835a300465443f3976a10e41f99147035a1ad68a38ca9076a40cc044819100ba459c832443981a20364654915717850fce5da830117b6193c0ac809520660644044805d015e) (ReplayFast.packedGroup 6 0x30440a081b297ab0d348b74ab181da40e481a46b789ca14122d9c225086e3032112c2250b66063c4608433199916ce11280ed228e16cc5d080a701120174328864f015e1abc3ec87570d6e1be664e8ccd20a6218235bc0ed228e16cc5d0808900ba02bc35987b50f1e089405386510c9a193c68786b70d6a0bcc53586f914dd1ad66558433194508960768005044a063c0c68ab11815089607691470b662e84053808900ba02bc35a86af0fb21d5c1128cd5085e333c5dfc34d07ed089607691470b662e84044805d015e1acc3da872b0d5e1f6437a86cb017209bc03480a7164e0bcc0b0800d044a08e41874b278d5a1f5c3af8bd48d6b0ed42d980ed014e0224002805d015e1ac43e3874b0d6a21845938ab1956232ca593c6510c9a193c6058489164e0e642d88b2a8d6b022405c80ed04de01a45ff86b501d92ac603482c7040e00ac09c45b381da451c053808900ba10dc2188435118216cc6668ca319d2098c05786af0fb21b2c37a8757156923060c7819119a916ce076826f228e01a4044805d0b6602bc2e88209038e23041318cd7042e31b2460ccad042e319a45cc1af0a091d1e002864d04e20c9419b905f188d03b60768271000a19341928337190e001432680ed04e20c9419b905f0422311c8a08c6a81db03b466880a7000a19443268747082e13f420b86510c9e22e48198d110852109486688c09173105c87e47478e8e03b488380a70ca2193432780bf019610bc66c8bc3191e33ec2a98b4714d22d2c2c5830520d22ac440cc28704651d1e0768c8f01da1d1c5df8bdb014e1944326864f11720e2c7e18819183a0bcc535903114dd3076682806b014e0014328864d0cce231460e80cd04da32a260ec0e70e4e05bc62b4819831e022402e80af0d5e1f643ab86f50d96029c40c8ab50d7d22e607680a7000a194432688c11a16154c45c8a6916960bcc3338bbd19552efe6848c8e8e8f03b405386510c9a1d1c6828c8f1a16199c53782f3195244fc1088c78956b43941fb4747831e03b4044805d086210d467d8c8f19da0d3413380af0d621f1c3a58159072e0eec61c41598a9a30e2076c15901da105c88340ed81da32240ac80050ca2193427e80a7011210cc21b842f199a21846678553069a310c66e43fb8fb21d5a076c0ed082e106c20f841921fa1afa076c159000a194432680ed09f90e76049826d019903b60c7815901120174219843717b602bc35687d70ebe03b43a38c8a81db02240c7805d015e1abc3ec87570dea1b2c21b8433085e031405380ed19d231cc1fb40ed8112063c02e80af0d5e1f6436580a7000a194407682f302c229a407480f10aa604cc60d40ed8112063c02e80af0d621f1c3a5881920d2154c89f8cdd01d905660ac83fb073a322460e8ccc87f71944327841d08322ad21cec3fb02b2029c00290fd17b6230432786511f8602240c7805d015e1abc3ec8757014e1934831839d1f1e0bcc5378c81031e022405386af0fb21b2c179816101d201ac0028133177d3e3e35787d90eae029c0449024873b0e9c0358345073932068b79066918319443268cf319f2199c53788c105e6328c5dec26d0c9e024c1198bb7851203321fdc159014e022402e86510c9e02fc0658417177a335466681911f8610d46678bdb10c202bc35686af0fae1f64353875707ee001c5db83fb19392ede32784b9046632045db4c1d8c9e19447e1821118da25842084bbd882e0564053808900ba1944326864f031e2ef45ed80af0d5e1f643ab8c1d1f86343c7c7902505e645bc53790678cce33f2812c3f71796437a7c7c15900ba029c5de84170112063c5ed80af183a3e3c1d380c5068a0e82687c6af0fb21bd4365818f01121afc40c90e51a1d3e3e35687d70ebe105c21e4d0f8d5e1f643ab8417014e02241fb86be99730d0c0dc4c1d814e19443268cf3191633e43338a6f05e630725dec18f082e032c05f80890c9e10c421a8ce91916099c05786ad0d5e1f5c3ec86a70d961bd43ab83f7000e439465184b904662ef4640c239013131ce0c7808921ca30766518211227e31ca0acc08900ba106c1da815921fa2f6c60e906719a930760ac90fd17b6106c8124baf990612e45d74159876a106c044805d02b233546448191183a2f6c8324c1d8836029c0448431199e0d346218cdd0a9a3072621c74918331f643ab83f68ea32edc25c8c9c82b3106c044805d031e05645ed85b68e5b106c21d4159831e032c06280bf08360224002805d0c9e056439680af04c6099c6488c83091208dc601802b02651cb61da841b20c50566218818f019602fc1da841b011201743278159015e098c133872d19060d3425c8233072a2ebc11c8751223212fa0acc05d0d5e1ac43ec87c70d961d2c0ac8394979712e42084ba997521534648848918052ea66878489183105660c780a70112003c1a6816105e61cb2053c0a720de05620adc0af210e04a20acc1590ca21934002815b09f92a060ab864d030a42dc6248903859a0ca2379d05f19a11a0e328864f0b130254204415b800a193406580a702b210cc64080050c9a032c053815b19a20c9419b8cbc82b7029c0ac842f0b12056c66790391971056e2c480a702b210dc430815b04ca0ed420b80cb018a022402e858b041206ec34186f28b13029c0ac815b085e032c002864d120616240ac8437014e)) (q (ReplayFast.packedGroup 6 0x22c05786b10f8e1af4356805d0aa6306c5fc86f9856243622dbc0d9082e032c05f805d0c9a03b46808c8d0e8e30445f681c1011616da276c1f90bfe17cc16f80cb0c9e02fc328800502d600ac11b80f901d2036420b80a70de613b405386f322ce01743268d111956324460a8bf30116154c0e085b7856204f48418a2a89db459c06c805d09da1ae404585b68d7332bc2a98c8289db459c06c805d0d72022c27646b98c9a32bc6418c050cce0ac4515430b876a036420b80a720e2017461d826b0616451c84090ed085e1c9a185c0a7187641c461086b921da10bc18546b9814e28f2185c0a7187630842a9826b01b2105c02e864d0de630d433388d509d905660538005179e43f40ac83f5014e0014328864d017e105c21884370de62d1c35c8c310df233ec0fc816b011a304c07484891656296c1858b26968f029c21b86f3086a105c06280bf07ea09cc002805d0ca22ac4616808b04c607e40b580af181e03a407c86b117d61f1c09e86bd024e2d1c1588c8a8d73029c21b86f30862105c05f815907ea09cc00286510c9a1ae43a38c2f19fa022c13181f902d6304407484891656296c593c30921951ae659380c5017e09cc00286510d722ea68cb816a8d732c9c8a380a7086e1bcc20b83f51846098c35c4b27814e10dc3798431082e02fc1fa8273000a19445d48c8d0e8e30bc67e826701162c9a5d4c0a7086e1bcc20b80bf04e60014328864f17aa07e40b5802b046e2ea41318bef84ce320a5d4c34d011a0ed41fa805d01da02bc35887c70ba21d2c5d4839497ab029c21b86f3082e0fd4610826701da15346194159814e00140ac8bcfa08a30a25e1c08f082105661fa815921f91c9e379906487eb029c00280d9208a30c20acc0a7086e1bcc21a8431082e031405f872704c6022c002805d0ca202bc35887c70d7a05645a383f518621be40fc816b182603a407c848923122fba5a3c0a7000a01743288c2d03f205ac607802b01d203e45f5813d024e0aa410343f5814e001402e86510d7230bc67e81f902d6304407480f9091246245f641598e4e022c13180a7086e1bcc20b805d015e1abc3ec8685086a10c405f83f5168e323c0ac8cfa87eb022c0539071000a01743288c2d191633a40b581c107ea03a407c8013006a2faa5a3c0a7086e1bcc2188417017e001432886b9185e33f46468b2783f205ac60880e90562428a393c0a7000a1c9c8a3904518452a06835869c8e53029c00286510c9e30a464e80910e511c9e87e872704e6029c05f8431086e10d45408ab10e8e1bcc13381588e4f034406c872682b3023420b80a700ba02bc35887c70e961ae461886f902b207e484c8c129563029c00286510c9e30b43948ca29503029c00286510c9e30843948c828e8f029c00286510c9e30bc6528729a12a05aa379c193032e30540fc8c348d73023435c4691994a44fc63a40ed80ba02343488cdc814f029c07680d70e8d1b9664488610ca2193c6668553168d029e07680d901a2334439382f301da029c328807112151afe39486e48d6f33b47e18cfa8d5b433c64b443985e60ac44e842258f7e1e92076c00501da451c1378225082e10e435b91850d7e218421286ac8d7f40cc053800519c60c8235bc439082e1084356cce719f510e620b841b083e106486086be844b03b41378005044a10e40c786f3150110e611280ed04de451c044800500ba1934356843920be0ca415482cd1562461481686b719512ac6044805d1952213c35bc265015e1ac43e386bd00ba315c64a8c1288731ab411280ed04de451c05386b7230a334421c8ca914fa342a35bcbc30d6e32a44278cd1064229f6328864d05e6199c537484f9a161ade21a8cec8d5b08940768a7d044a03b41379147011201743569185174202bc6688c1d01da09bc11286ad230a1ada356c22501da451c044805d0d5a1be45d080af19a21abc3ec8757044a1be40769147014e02245938bff085e33645ea8cfa8df310dc68246ad844a03b48a380a700ba1ab466882250d6f029c328864d0d6e0bcc53786671a151ade1128bcf01d91ab6044843119f63344654834d04c602bc15acc190d5d0896076826f000a19443268225056a063c540905f09fa230215ac2b501da08943569039220e330a356c2b520be1ada15ac22501da001442782b5218210e466a90a9199910e68a380a7000a194432684fd064319443278cf3195634447e182f3064233f215ac08900ba0894076826f109e0ad405786af0fb21d5c8a380a70ca2193c21c86ad0df1213e11280ed228e029c044800500ba213c5588ba1015e1abc3ec8757183a32744308bd519ce333a60ec6af0fb21d5c0769147000a194432684fd17ff029c0448d111956332c5ea8cfc95634304076484f844a03b4137914700d2029c044805d0ca2193c21c8ba1015e1abc3ec87570d5a32744308bd5199e025461f46ad844a03b4137914700d2029c0ab80050ca2193435b80e7019a213c462866722bd16ce0478095082110e6076826f230a0896076826f228e001432682250602417c194903915020aa416684390b6640b4044805d1936099405786b10f8e1af4604912f0282311a2d9c435196d10e611280ed000a19341378329059a0c94195830120be2a04053808900ba16cc81686b7087210bc5588265015e1ab435787d70fb21b6c3ab8bd518a6) (q (ReplayFast.packedGroup 6 0x31ec84d82f1061a325c21ccc8f0d963102186c2b1181e306c18585530b710bc605c80c50c9e275c4ea858b192e33e42a68411081a344c0228f8885df00143278b7916d645545cc41ad85e617fc2f982df0a0a1ad426086b71a21056607691750bfe17cc03d82df0ca2193464e8ca51906301465782b1026e0e2c7ba86510c9a32ac0d68667143904de65786510c8619343278ca30d72275450b8a2b144e0bc426184bb0cc6161c2c08f8081db17fc2f9807b05be001413980ed185230bc5b78c2300ca039409b84350d5904de6108bfb05620c342c685850ca2190c32680a7185a30d42448a13139e282433282ef02b103b603d80ed0b6e01ac21a90a904e610e407281368b6f17fc2f982df0ca2029c21c85b7199e32246668cd5181612242608a0904062c922dbc0a705e6141435a8c9f0b6e32346748cfd056212244e746b58ca21afc4e88a5b0686242c0928c088b6f327c2608c9119e60ac44e784851a1a104420680451f2d10e62ff85f305be00143288b7916d62e0c7c2843881db09cc2ff85f305be00145be8c9d194a320c602806501ca0ac40768435026f2f0c06640ed980a19440538ca3195612242608a0880f701ec09b917501da16dc35e8fa500ce17fc2f986b48d7b1944326858389fa1412076c13700f616dc35e807b026e16dc20b80b900ce0fd484086510c86141427290a921361b846678c8d19d212f468082f30aa602bc53486af0d621f643e385830e9603b41cb46e1826e420403d8505215213941fa864f0dc21ca66448ccd10c2154c2c587278dca057453c46e185e61b8446d90ac8dc30bcc84d84170c9e1b842c582ad14f21f6435780af01b631042a98c508dc3105c05c8c9718c2070406d80af0d5e1f6437a8b348d97036c8a782ac8d6f162c63245b7800a19443278b7917062e245cc82f30b1629ac7c290a9178e2e1a09bd0fd0b6e001409b86bd16dd1ad61a182d702631adc0984137886e16dc00286b5026e1af45c846b5800a1af45c441378b6e01ec1fa90810d6a1f6437081370d7b019c09986b78032406a09bc4352136019c0028b79170e070409b82a9040a15342e88b968d6b130421a84170eae1ad45df8ccc8d6b105c3ab86f50d96130455a46ad8b6603322dbd0fd086e141225eccfb01b6314a15ac00516e6036c5c5407b80ce0fd4840800516fa32946118c8300c20ad4657842500f612f4328864d0d661ed43c790b9194a32bc2128c232202327203dc00516fa329465784251906018403383f500f612f605784bd195113b66578ca30d7220d203dc00516fa32bc2128c8300c2039464e80670d621acc3e387b50e961e3c27686b5069a1ae41cb83a700f6006409944ed884a4402041c04b01050ad60028b7d01ca019c13982b5019a009409942b5994a32a420c8c8300c200145be83f5210210dc21a82b5015e12f606a8bb1096f011482b42b5994a328c1a68c231956130420c908105690fd61fa826304c232221facbef193903b61d38080814f10dc87e4005800a411407683f5000a193413d83290586029c6134409a256445c19b82da87eb03b405380050bfe17cc3268271064a0ca419b910d05b50c2e3568c1a82b312f425b8f8081db029c838800500ba1944327815901da30a48878861012205ac87a802d01f22f9c09e830b011609942c58ccf1f8610246668417085e0fd46688cd5076a065481d430b81da1ca41368c9c81db056400286510c9e0c2c0769147208a13b404a8bac81db0c2c05380050ca2193c07685b7012a3f0c2048c2d005a05aa2dbc0ed02b20c2c0029045014e001461684ed00d62ef2076c30b000a194432684fd02b22f6c18580a7000a0174328864d0c9e1bcc07683f1012a1024016834506aa40646158c3b186a42bc1d784290cce0e5c46a874b0f8e1ac41fa80ae81db001407690450b6d03b60ac80a70de62f6c002904501b20e2c63d80a718763084617855301d913b605391748617056405390710ca2193c18586bd0de613b48a391670e4e213c654858b0d6d1c9e06291470b6e07e432880bf000a05ac01580e90d7a105c10382a907ea34146098ca909121be604590ca8b6f029c61844ed814e0c2c35e86f3019602fc0ac80050ca2193c5ed84ed186207e40b5802b01d203e411b90bf07ea16da35ec0cb017e029c83880050ca2193c66c842f186233ec0b5858b005608dc65444ed82b20c2c053864d1a1630c46478d050aa607e43338c1309122ce2185c0cb018a02fc0ac80a7000a194418586f90de61af48a39167175213b235ec0a706161be4379815917b61af237cc0cb017e029c83880051f0642a42178ab10b1633a235ec0d9082e032c05f800500ba194432784ed03f205ac01580e901f208dc2db83f11f86437c6458c0f17d6022c158813d210916de20b80a720e201742db808b015e1ac43e386bd0e4e162c6468c110df22fb2393c05d18362fe437c8c968b6f105c06580bf00ba01b43a38c83180a023415880af210e2f72276c0d9082e032c05f80a720e20174328864f185a30ec7e190ed185e44fc25c8233011a307c5d28239015e00dc85380988617032c06280bf02b20014328830b02d600ac10480cb0c9e02fc328800502d600ac11b80f901d207e405390710bfe17cc16f84ed085e16dc0c98c1b18221ab62c58c048b6f459c06c8417014e41c402e85b70d72) (ReplayFast.packedGroup 6 0x417c8b490b70176034c14680c12096196c0af825c81a700145bc8b7d04c2162c1148b98815f004c34586e680f703ac09d812680f301ec87b80d300f601e40028b83224201a47e2407980f6034c03480af040e00ac80c81570d26059c00d80b500f1059e069914700f600145c48b7d02d6162c5cc40af81a601a403d80af01ca12e2057c0d300f600145c4816b173200148a38b7d0b16109413181f916d6017c5b98189011a0ad405786af0fb21bd43ab820902ce08e4859822684131acc3da872b04c600145b9818905520cac188866717220694822416b84de01a404886510c9a193c2e78209019200ac0b545858c9e4472069c07b21ee034a261c0051701034e03d80d3000a130c5c140d380f607e42ff85f305be034c261c0e500ca12e6048865122450ab602f80611805034e0ab869303f202440028b7917122dcc5b5806104ce02340c482b104522e64212858b16fa43e489f84b904722ddc5b180d30076029a114c08d00c20014327827317160ad420c80af0d621f1c3718229040a06ec0e0823716f908a613980050c9a193c2e785d1086a2e5c2a68b8680f708a403d800516de01a4072858c845308a403d82ad000a2e0c07180690b1912f60cf8500861f09f489b4229855a01ec8a384c317420c3c114826f061701a425e801b041108a61799147210200145c48b990616067c8548b87069a00145cc858b084a039c1378585051a08e411486fb0f221d6c1fc44c3855a039c03d8069000a130c2c68b88898701ec15680e700d20c3c261858da09610422c1c19b0199130e2618583000a2e1c208834d098600145c38b8b0ba22e5c1d9806305e6098c073826f228e42042f586510bf619343278585051a408c11c8b770a8606fc89686f70f8e1d2c1cb85cf086e3e142b18a668b0b00141a18b80861f01ec1569147000a2df41878005228e2df425ec0e720f512ee20c84251a150c8605a80b909f90c3e022804b08250ab6156807b0b0a00145c180e500d210442e98045064201f2156c505055a12ec0028b8900f616146809147194a063c5d0826f210233ec25e841f015e163418744bb80be018c60884bb19d10c3e072826f0d5e1acc3ec87b50dea1cac896830f22e11636034908e855b161403d914721020ab4072826f00d2174c104801b00fa0f94284430f85e603940c7826f00d20a1c18742ad831e451c5d080050c9e2e645be84250b160bcc42a82ad0b0f1f6435782b5015d1616282807b04de193432784370b9d160e2108bb489db438411544c3886a430225dc1a9215110e60498f7e87eb0194024807c873f130c25d8f80861b037c0dc430b800a2df47c28a7d17210bc684690d685df031c87541ad8d6602ba09bc04500ca415a076c0491f3501ee327807b0176031c0c180ed185230bc610808d00c2099c09b9175187644fc25c8233084a307c5d282390076029c06a8c30826f30cc610800516de084c0af8c1e81db01ec0768137000a2e0c06480c1081a0d4c1eb839e82bf01247e340ed826e01ec06380bb000a17fc2f9864f061a2f6c0768b89191a13b416f8c110562057c652823705e206b467f415f991a018468080890306193432782f30382276c4eb86670b6a16c467e8205033e1b9c3c884bd222103b603d80c70c9e02ec0af8237046608e425c913f061a04dc044818301d9057e03d85ff0be613b416f830d026e0bbc05a80c1082201140af85d281db0c2c076430da30e01ea0d6c2130d2104de044807b0306032484d90fd18f62f6c09b8ccf191221846668c7f069a154c0d68c0b01e20c342c58c9d0ea244fc636803b00261a143ec86af0e9202bc84c80d318b50c3664480c921fa218466685530c9e1c9a0d6c0c921fa2184091819b18be312426086e50b1605bc3a841378be601ec06490fd018e02ec2ff864d0c9e04dc6468d0121620fd416f8c110562275451582f3060a329440c89e6826f01ec06490fd17b617cc63d909b0112060c2ff84ed05be06b40cf8411012e12e42c18137061a10e45d7430d85620c341798c04826f193c09b82f322650bbe0028b7d05e60bba2c1cc7b011200145cc8c971836342c67c8c6122be0ac407880db13aa432c2a683911a26272c190c3e3081906b6276807b019243f40d68bcb064113b603d83f5833606a4282432189da32aa185c5d305e30394010801b02bf0f7403e40ed800a2e642128b7900c203b203dcbcb00f50566010801b00f103b60028b7917162ddc5b1826700760354053d153013101ee327807b014e45d40c788c1199e322464e88612152162c66686e50aa6057c53c40a781da30a405386f281db029c460407b800a1944326807b01da45d40ac82f106162e0c65983210b0610cc282432181ca32e2185c5ff0be60b7c328864d05e60c2c6468c111a020ac44ed86671eea33f2185c2f3071617fc2f982df0ca2193c1fa83210b0a29ac185858b0562325a2c2c38b07ea194432684fd0b090c862ff85f305be0e2c21985050b0a0c8435f8a7d068633222c2c4c1193e0ac464843f585e61944326864f13a2275c260858b22123442178c15901da45d432782f10e52333a178c5f301da05648ba85ff00f60b7c17982f1191a304468090b105622752178c15901da45d42ff85f300f60b7c1fa9081035a425c17982ef0b0a0bc4327830d192e162c5628c87068628e22c2c2f305de))))) (q (q (q (ReplayFast.packedGroup 6 0x141428081af09222f3c0be4c0b98121894468860f0f5e1f3428084910c613026044808d09ca13c445d88ad089a1332602c7230dae300e08a817e97ff431c3684bfb8a2a150a5fcc293218e0bea5f9c9c50c592fbe2e1867a97db214c5f5c29305f52f9e2578fe097bb0234045859497b7078c1234bd5938a18c25e7c6d50f9a18c25e5c08d011616bc2e18bca8b2b143c2ca4bcb8b26233a5e3c44909952f0e13b90fa977f023c06f80cc977b00640f74bb586a60f4c7da4225844a1562189c2f306252ec68628588975f014c0fa4bad8c1607d25d4c039075e0e5c540ca8100ed2e9604884f509e203345d0c01f202d2e660d080ff02c513462688164972f03940258f8a9723064c1588126971f03e40cc8162807b035401e80989717058c821810709a92e260168228970f039c0dc4b838c5219e21afc35f06ba181a276c08b04c60bcc2764b818682197a5bec75b0f0e13125bccf9b033600640994b778b9219e25b9c27101ce0cec14647ab81ce1eaa5b7c04d1f812dae0e682a496d300ac08c4b63867a197a5a3c2a921a12cd61e58b2780ee2b1635286f708812ad682380191f312ac628a854094fb170c2d24a7984e60a322c1c0670b0529ae06381b894b7039c50b4a3d883e1d4a50bc33b0f55279e12c865e909f06ac42749d5868e0e5246dc5c5019923061ab838890ab10cc114484f84fe3e7a41ac4330745206628a85a68fd70d4c3f3c4331f691f9614982f488871bdc22147e3805e07d23f0c2a1200a1ccc19647df87aa3ed23eecfb10d111f6612d865e8faf447c22147cf8c12197a3e3c489025d1ee63dc831e8f8b0d4c11447c3804207ba3e0c4350f7b0d4c7da47bb8d1e1c1a3dcc27f0cf11ede2a68347072d1ed602780df04b6027a3d8c67704fe0c9a1acc35307110d5e1ac83570c0d1eae0ce81b88f530ae43d3c7130e0d1e8e0238f988f3b03dc66981328d6f03dc09945f987b20e8a16ec1410d6d0b5616a85f905b9114684e8396814f021c053444f889e11423cdc08b22591e5606c91128f27107422043f384ce0fca3c8c06321b90c8e32283228f1f15747df478b80a63ef203dc18700f51e060c391808eff106c84844bf810e12fa3bcc64b21911dc632590f08cdb1914336476787963eda3b2c6511f511906304864080ef017403b45978c8e165a2c9c6470b25165632385948b23191c2c8458f8c8e163a266c6490999132632484c8898b19242624099810e0262113c08b044d05860448160872f018c1cb43f9811a0fe21cac06307290e6e031839a8733018c1cc420580c20812097c05f025d04a602f81288257017c095412d80be04b2093c05f024d0fde04683f68457022c11543fd811a0ff2334c6450cd10bd632582f48997192426544c78c92131a17dc64b05f50be632582f885ef192c17b466b8c8a19aa337c6450cdd05ae326816a8ebb019c846475b8f9e1f023abc7cf0ef11bb63e786ec8eab1f3c3cd46c98fbe1b2237fc7df0dfd1b4e3ef86d28d0f1f1c34347538fae3162340c7d70d011cee3eb87548e731cec39c47258e761c92388c73b0e211c1639d87048de31cec37846d98e761b62363c73b0d8d1d463ca878a8e971e543b846d78f2a1b5a3a3c7bb0f611d163dd87a68e7f1eec3a9472f8f761e72347c7eb0d1d1cae3f587aa8e531fac3d147278e5e1ee2381c72f0f251bee39787808def1cbc3b246f58e5e1d12379c7910f6d1b9e3c887a888a71ed422946e58f6a1e3a371c7b50efd1b7e3da86de8d0b1f6434246e18fb21cfa32cc7e70cb11b2e3f286588d931f7432c46bf8fc6196235ec7e10cb1179e3e285e68d731f0c2f3468f8f7a179a229c76708a5004e34780128d131a2400946878d0e004a342c68500251a0634080128d6f03c402f90728d6b024c7e745438c16150a2d1c64f0b45083e034820e841701a4105420d80d2083211bc093046d08be049822e8463024c1184233812608ca359c0931ef908d604982348cff193433f467b8c9a19ea33cc64d0cf119f6326867c8c77182431d44798c1a11e226bc65109ad169e32785a689b3194426c44db8ca2136a26ac65109a904e6033813881030194040409f811e027a099c0670265151e30585468a8b182c2a2447f8c1a11fa23dc60d08f511de306847688fb183423e45a58c9e16922d0c64f0b4101f6032807c8c7b182431e463f8c1218fa0b2c09102c9058e048816282d302440b444dd8ca213721d0c06b07410e8e03583a281a70fc4069458581261612358c35b1f551abe0248f8c8d5b012c7cb469380d23da2348c00517311a2e0028b8e8ccb00145c54663800a2e22321c005170d17fe0028b7c8bd700145bc45b9800a2dda2dbc00516e516d60028b6a8b1b00145b44587800a2d8a25cc00516dd12de0028b9688131c341d2c7bb0e050c460cd90d08263019c0cd813085e3067c0dc42ad8ebe10fa114c06b074908260cf84fc82d7170c33f40d380f217fc2f980d303f21022069c0d300f209c4326832903563032069c16b00f2034c104905f01ca40bc178420980f240bc25b42078e5e1d720b5c4c301a72f2c03c82710c9a0cdc19280b50182163415480d300f209c43268337064a06ac05a905f22d242dc156808d000a2de45c88b7d084609840e0828d0472089c2c386f481a72f2c06941678fae1b22069c07904e2193419b8325016a) (ReplayFast.packedGroup 6 0x224280dc015004207d280cc3e5010140467cc801b041d3f7e351874d076a0e5400380769fb7180430281d89f9f0d1c1d583949f3f01147cf4fc5809641027e0c01d004600a40178f6b08f53efe21a8fb4920709ec4814fbd8c5219ea7dbc4c102c13eae06f809e9f53006c08c4fa584c208127cfc0dd00f93e5e11386fd0e4e16ea676cced0b753e3e1c380530a893e2e5d884108e571cac3834f8987e2163a7c2c10f022a24e27c1c115100d387e72a8e59090a387a013c069226e009c0664f7f89c2192414c815d1fbd1e0e3c1817c9efb011c7c64f79895e1a6a40bc36b102e11ac2f085e50a6e33ec15148178ede1dcc3978711102d3da62f182a49993143c29845d98bb2176c6644eb58c520c5433e4e45833a311a71bc6110c5937fe183832e9bef3bf4782858b1e1d37c61018f0c9a1f02540498d0e9a27138c666c111199934460f185388d731ae43a584669a1f17d42d34d0d8b5e19aa685c37f0a8134267218e3502de375a682c2a31a031c443ea863099ff12ac23b4cfd8a6633ee397870c99f30a4408782a299e70a441514ced8de64442674cfd721fd339e71f816f1ba1303e607865899c70cfc32f41cd839a43fa66cc60b0cbd335e3e5900521fd3356287853299a7025404884f109b133462248468996702540488cb2999f188c7f74ccd888e125c2344ccb89c6188c09284970222123c7ed8468999311a4661c2a319731c443b94cb388aa136a657c6bf0e5e14c2656c25d1957005c01381f4992b02540498a7c9923324464a4ca58c2e3292648cc911c8a05cc6ff4c95992a3ad2654c6990575329615d86310d331a643ea4ca385263fc264fc03300ee44c425f4c9d8f4e0aea64dc17502da37da365c6cb08cd325e2708658992b38dc0ba8df0992305b40b78dd8991f09d40e79136991b175c2f0848c83ab07540eb86069917071c89b468180c206f434047df86a61f7a644c0e706860a32641c55307313206078815a98ff0234211875298f718643354c7981ce31d60ce80cc98e7039c0cf80cc98db39b41e08e6898d710d41d14c6784da092c0e4822e98cb0674138833b063d1fa63f487c898c33de43174c5f8a1e14da540ca810729316e6f181451b951e163c284c698b30b8c31f4c5780a6047a629c271063d3146138828c9893162c2de4c47812609dc0664c4381d603c46e6415b80be056a620c53f03e930fe2148549072d30ee0d080ff027130ae0c3908b0259308e0d18277063d30167eb873497f30c247b68f731fed23561018efe91a3143429948a3890211a2394c7290f2d1e263b687ee8243189c2ba863c823b048400c811c82471e2409186d7010e02240be81af0a12048c36b8087011205fc5fc88d1095a045445147898e461e2245dc37d08fd048e5fc88d109c6138445188bb095a115434d8122918f11dc3008540915b115434d489388aa11da429c4ad1861048e091810b0f121c7c6118852907b1d543d74817854a178c29b47f1810e022c5ed46ed8c7617d42a141239126048c45184e30112021c60287888d971d2c3654245835e1422091cc311176091446a8479088a30ac45687870ea2186c27386ed0eae1fc461d848f1fee17dc5fc88d10c76157409186050bee2fe44688301102e049441e82df03f601d410d81e50aea231a61dc49b102d30c622a847897f330c43e5824511aa2c7c5fc856d118d2f762d48bdc9857091446a8089011a111422a8c2b117530ce27384cc97f330cc5fc4c3988aa11f217cc30505f130d6327865e985315dc2a04c0b88aa0e0c23e4bf997f2302c2488c291126127c451838308fd30a6605849117f20dfc23f8c3497f32fe461484e3114530d64518495115930a661488bb08aa091446a8611186618bc318849108ee1a6c1c188930ad6231a619c7cb18631c743c44c2f87061512616c4d509b613cc07c81629853042c12288d50112023440b8c290f96401438b82a30bca30ae26684e7115930a67b788ac984f1c7c611cfd7221530862f282a2983f12442804c1d892a4042607c6d902fd2fe608580890116214c6078bf90da1306e04d8410983314542d04c15880a1352609c6d70d9530462d785d2981f0224043817e981b1e1c3b684689817091446a8bed8c2218c2467c277064921de3e58630905b146428b80308ff3115426a42458ff2233c12288bb09e221dc3c687250112022c6068c0b0cfd1fe612288bb09e221dc3c687250112022c605816a8f1302240458bec848b304460788ad09ea13dc43b8789074a1fe404280870116174c6098bb7048a20b25dbc281176d304e3fc808510ee1e1c3e68c1311a215d47f588c704e216b406682891059304e2ae86150c5d303e6078c118b8630344674c0f90ee1e3436c87870f9a022404386790c52189441e88d109c205f47b681af2041303643b87890e8e1e343928089011a022c2d785970bc60bec4294c0b86020be44294c098346058a5e3c4df178d2f2e2e580cc90ef302443b88a309c6022404385050a0206bc248817d17961b5433e87cd0c52189441e8f6d11a12f2e18088771146138c0448087011605f43688853218e0be243bcc090c9a18345e5867d0602197c2828501035e0cd424884ad10ee22b446886150c622f3e384832e97971834604864d0cbe302c5e78bcb0cfe14140ce8335170d2f3e604862511a2183c04480870cae)) (q (ReplayFast.packedGroup 6 0x31060ca8b85891204a20b1c06b170a058c62090711e6531065c2806b02c6310479c83cd1e6531060358163170a01a47818015004208446208ee282c731340b14cdb99b60f041e38f6299b73d541e68f588f8709543e14c4d868638aa0b1c0f300d6336c766816300d6313403286431a6d058e03580c1003e058c6fa4cdb81e605d473e806b00ca190c66d8bbb0cbd336e73e8b851d0e01ac03286430816336c32f4e8780d6019432183a7081a2d9c32f4e7d81e601ac03286430cba05b47148df51a6e3afa3e1c0150f8539de33083269c770cfc715c0c1016606e2714c0c1003e058a713c0c101663236713865e970b01940358d97018202cc6468b851c4f0cfc0dc4c8d80ca01ac0798c8d1ad92e16032806b170a190c32f4c8d818201ac032801f02da32326b5c5411a9b180423e473f80d601946b58d6f075235b215bc8af1b660ea46e140f381e60adc84a873e981330246ad4c7f80ce01946a683a91aa122be1d990c88e7f01948398d3881e71cfc1e080f300d6425473f473f81e60adc03590951ced0f463e8863281e701d407982b7075e0f44363c4891019154627487030d810f4603390951c4d0ade71d801f002a409c2a882b707a242c436343d181e6154471d8f65056e38a424483650922157431c8c7f07a21cfc3e88633115d31fe7b280f30aa20adc1d38b67084e38a40ca80650b1a34dc5b18de10066034463f4e2980ce38aa69bc0c301662d8c4f3828c98ff01a473180c30166016c14685d104723a3413480a68d8f019469c42b78aa20ed47b283b300ca38ec07980671a4a122421380651a7e0adc31c80671a4a065402d86c71a52036c21f875f18fe1d4c69b808708163452363c491035e203445781550d8e1f54319455181e601ac2a88e7f00d6019469a83cd1d0a3a1c0338e29032a107406c805b1cfa232a743c06900d6398413485d11d0d39f60358087011a37742058e7c8aa3154471d508b8e220a9a82ccd2f1cd60ed47364f659c763d942a88e6c9ecb3d940328e3b076a15446974f659c7601ac2a88e6a9d0718543184e81a01218ba72bc0c50186008c341905900f138ee84a806b1c76395c74083cb1cfd395e1dc83b51d1138ee0358065219a34d2668c06b19a238ec1dc83b51e7d38ee79a83cb1e65350603580651a7a1e3c6a083b11b85336e67583c119b534f61dc8d3c9a8301ac032878f1b8d34f61da83bb1ecd34062d681e7054e14e667d853899c32d9c6704cd180d601946cb8d9d0762366a646c1631ab92d9e01180150c1a182c1c448cb8ea60ab2459c0c500d20194011868301a7034c33147f789be3342079d09501e51556680910a8aa311d4823439b8bb60a8a1a8c7cb200a33ca157c2af07960f347b242af9ec20f3c7b140f381e601ac0328d351cfe0f341e583c120e60e9c032806b1a6a019c7148e831d0213fc72481411d0a39ac31c80691cc2206c2598383101a204c30a862d0f961f243cc8775191a084429a41c59c7639240b78ddc81e703cc1da83bb1d1603cc1d783b51cf242b475c8e5681e7019469e806500d234b40338d251a5e016c8678d29030e436469d8d3920e6422c20d83b30752036c31c80f30722121c24581c5056e0abc043808d1a2a102c69b42b780ca01a469682690ba23502157c187035a444436f868d055d07160328d3b1a5e18e45b380691a5a06f40e280f51a561e5c3e4853f0a6a18b446542af830e0814154812505d60cac0d940f5838a070c34740f380ca2d9c0348d2d00ce349402d87f7115e0abc15b826705624284865909f001e03cc07a839b0aaa154486e42b780ca22cc6a042af8aa609a4850909f0736003c1a8834f21960adc15790dd8c5a1a3c3e450d98286435e242880ca19f13fc866cd3b076234e2459cd31064619dc45950c9875a36ba862c50f0b5214ca860c65f067a0bb285fc50d0a6142e629f8baea16f3bdc1088f1ca1670ebc7ae50b187763a2a857d005054d42b603482111cc542a6799901b875e3cb275cc53f2035380e26984109beb37d475c81731c0537d60ba816d1be9429e2f285db0919428e3088668a13b10142d0509b84b20a325d0c4d317414266182900aa12f0d341fb4c81831a32025d0c0c11741425600f80150231424e3e59091a00a0a826abc1e521fd254e4a986329a4f345c6948d1502de349a68bcd171a3205cc6ab4d1782ea05b468b508fa0e2365a846c70b2215422e03580651a7e0ecc69a508780d6019c0328d550766353a841c3911b7542061088ef4a0f7189431e4d118b5a3442839c06b20e60ed41e08e76a0e701ac0328d35075234ca829c06700ca414a838c3b507823caa837c62705c218f23f0c2910fc12ea61a38ba890e30794438506999f60a82833c30105bd22ae0348015004207d440981e51db52286034806700ca22846a3814b1c4122860348065028a04fc69648159142080c41c47fd902a1ff241dc8ab040620ea831cd9d02863522829d04b20a634bc033806520af04ec6a4505380ce412c0328d68a097412c0a081471c45412e721813d1d1d04be1029051025d411e00f8015023d4116328865ea083189c31e503b860e19b481cc32d206b1ce43f95033a00a0a8a40ac203102940c6125828c9f07043c7c1482983c20794414502f80d201947278e41042a34a2816ccb92215409640a880307222032810c8370406) (q (ReplayFast.packedGroup 6 0x453e3058fb8a28f008c41b50ed8bb243b2872c30721c94506803862ca27f0794468513383ca435a898c55f0c5d44be314867c98433084236512d87ce012c1f6512b83ca448e32391218a1e16a488ecfad0a65424e1489092a233442c151829113a5445e27384c484a3094420a51078362441a889c2fd0f9d443e07c8118a21b008c44c489580462252884c02310c5441e1838bcea203042c15150fda28a18c22cac5a90b2943ee1768c68a1f300b400e811ea1bf191c28986130f7e437a87bcff30fc9328e3258ca29fcb0c1458f8fe50fc943d62188279046e00bc2c45061a0c21fba878c495093e2b723ddc2910f7633ca7facff50cd540fe0d0903ea1db18c4875c7cb200a1dac75c50e78bca11a2872c70b19e543863229026a1bf1f2c317439b8d921af43e58fd7073618ba86cc6391ad1435e7eb82a6a19f1c1c15050cda15e1f2a3b3c1b90a090abe1578766a19330141984c1d888e307282ac11120a943065f58ff321fd1fa63f48630a16f0e442ab50b18aea150a2cbc5130b62165a856c30514e942a62588500983b045430a8c1ca1371c441515009892a40221a8c3511ed94026148811520123db25e7cbcf1ed9421e0f68544a0e715dc1bf83eaa0c31f3458f504f83320332813c6c90f962c7a615c05f1855409639282faa0230c143bc500d8c8a1b243e58e369fbf18447bd4fb788de3e9665c82a69ecb008c4424275839e09d411b4ecd8c4a19f275ccc2108d1303e08a8c0e938b27143194ead85ca32fa5fcc61d17f113b60c784ec9d5703647ef4ea981c602026f8c5671be10c4e13183129d1b10d45c44e8784de4042457c3bb115d346e0c88fb6990710a46414c7984e231e2665c447199530ce2268c328f37098c3cd479381b61e4a3c8c2650f2107460e88d1a83e7015c0f94c4d8832313273ec1a519bd1b1e07086c698bf16a462f4903834e240a55ac3070cd91ec60d587b08ecb039455a407b80be01ea25fc0d1097d0016002876482d319440b4802d0c9e410c0648589034601e2268c1a509a11ace13a86b29cef02240458bea9caf10dc71dc279019938a62a981229c4f10cc5da4dbf895614026dec4ad0c7d358630d8668862b0c547de4d418ac6078c2d688d09a7b158c0f185ad043623443cc86ea9a6f00ac00c81f49a43038484d4d1d84de083268dc2c10415346682780769a2f07047d2478f876a336a157c2af0f1d1d9e1578dc30ece371a157cd3d055d07ce125853f039207ca670c45509ad029e06a841f014d31fe270900c989b0d241fb4ba581c640625c1c19b06190dc602183bf0a5a0dc25b3c32517060c7a3fac51b0806168239fc09500ce0b4c16590130c0e0d8c01846db8bea17b42fd8601202644e2363c24f0d03014404f438f8ec610ea15bc08901e2063483041ff9f7206e20b1c0e5203103ce0408f8d0172016e00e8fb48047019c0b1802300b603cc1dc83b51d5503ce03380651aa60ec46a8405b80ce008c03280f31aa20e9c0ff85b502c6016c5b390870c724302079c1630046019c0ff83b507763ab431c802302c6019c1d3805b16ce01942da90c103fd016e0338c7f075e0ed475440238d8e07fc0b1805b075e0ed41dd80231eba18e41d38c4d000a430202dc0230d8e03cc0ff816300b604ec15b838f074e12cc3068e270e7d0ade0328639056d119e1d384b2818b137c22484668047008c0ff80f3018a016c1d38b67027a0e3c32f80651c7635ba1c7c0651cae16da062c0f30276016e0b183a72049008e1d380f30046058c1d983b516ce07fc061806502ea016c25b8d23081636fc0628b63007e408c6c140c582c60d3403283b5076601a46c880f30276036c0ba8d23096e1fd420d80eb03fe030c5b190231b061a04156405b81e6008c09d86c703fe18e440d83a70fea036c0c3816307660ed45b3849101d6016c406838d091618b43e887d50dde1ce40628ba5007e3384340838f0db6099c19681b299c322cc03480651a6e34725d2c0651a3616e469b40c583b6087a011c02302c60e9c0ff80c516ce395c71340c580ca0ed468c83a716ce03125d0cfcd0965031603285b71a6d008e8ab81ff074e2d9c01180f302c60ed404b850517422e92011c023018a1a0c713438f81b6061c20d838f210a06cc158832c99bf134c80b46dd83de15121c7c6dd0db642243a9838f025133462df83371ced31365b38cde9813117c30346c7874e058c36383b507720ebc0348ce1000a07fc06185090cbe322412a90b68d8f03cc3638163027e435a5d2c0651a2d1b1e28486c703fe058c07980651a8237041d4841b1b622e946048cd1189a03ac032805b210a021c0468d21081636f2668c065171a1a2c06a8d371a413136032818d1c523582604c06503fe0d0c0348d8f0186030415482b1063e36a25d2c06900ca363c13485d11b911b1e07981ff00ca04ec6b88b8d0d16338c03280f3027638ac6b841ff83fe043c07941ff80ca31340338d4902c61b1c0ff8c4d00ca334427f8d9e83ff31340328d9b02c6106c07980671a9203ac0348d8501860304059805b1ad21fd40c380db181242245c8807b0252364c15484891b3e07fc0d686df03660cac0b68327174a356a0ffc06500d207fc6c24c0980ca019c6a4818700d2361402d801f2142099c0b68c091b2531360b183bb076a01ac03490a91e0e3d0c1088eb91dc9) (ReplayFast.packedGroup 6 0x2882955c10f11fd4aa6278867ea54f0a4c952c10f1a092f2e2e48bcaa547172406652a18b9619fa94fc64d0cbd4a7627a8b76a53709cc639431786320c5c066529989e214128fed1fd24d94a5e5018495141d4a567378d9d027a3a8a949c08f25230254209528f8d621032385c293060a1c2a1bdc51706f61502946cb3f15f6124c590528b951a16c45475239a0be01e282bc51903d6150a7fac3051fea43fa121c2230485412e91c8495093e2a1a395d04b1ad2415c6974591844649a43958590a4f70a4c93d528987222cfa943c2ed1e714a160628984a50719243258a6ea5030dec93fc45708f9469e18291a6a4fb111c56b527b860a0bda05ec0b1017a0a3293cc26d046549de13682730b4549ce0258f8ca2a314542a1915100ae150282dc0c720b531469308c5094f343a453c4e4d8346405a5dec02b177938b69398e4d1a760504716527581d604a2939d2711aa6051c7485271827604f46b846838d0601e2385c70b054149be13d913699031224640526d860a0cba8d3c32d180a43fa60cc5151832169c0e4925ca347469c8d18b0c995318446548beca4d70c144e5526983c243fa933ca9f060a295a932c2db24c7040c3035261816e02d4192525f87660f346cb525d8b4e171c11751518a2a169c8a8854285370a6c92e51ab80d2030c8d550e9816e43a292ec29d0061405680a80789ee718447b9525b89ca418292cc305060e273a92bc055023d4956519830913bd03ee07d80fd0c0d494e87f830521ed494643e924f8ace21d266bccd7163d49360e084eca357019c060832505a9428e58f91aaa0c34184851524b92ae12845745247a496491c25084931299492e583894109362b52924d24b24921284249891aa4972a54542849b123148ce91984950946250a924c917092e2a1a923cae1092e24ca922c11322e5118e3088c6108c643828d4c1e72351490e21983eca47b48f424a84a3129148ce49b849d15f92c1658292330942125c56f521ba4361042920caf909322cf291fc49f094a24d24cec99d092a128c472499d933a1274471523d9606127449e523ba476127c24a898ea477267424c898ca1e343c45688499160548e65428499152948de1b58faca46b0a7c2364b05960a24fc24d8ad2a46724c4249894aa46326944d7849711d914e629c82a0a45f2a1c4ee8125122d44b61f6912d1f31473e0f391cea45b2f441f4522b83ce2702914c4191195163e287858e9fa3139c7e85227860e0cb2912c449088e2a8a7e8c44d1fa1488e171863ca443044c40b521f879a2dd28f6c62722dd1f6e8f687da891f186c2478668a43b1c14124521b885e2ec290cc3fb0ec11e5e28781e705221e5a90bc4b10a11485627288b8a42713d433f51a78892469a908c0751b05472e8e58532a41f0df4206477b86ee11f2247c77b091d48362f284c6a413042c904520b81b641923f4c6110fd10f461e88532a4130d9423f52078b5a16a44e143d18e5e0f4243bc61710ed268e2d685a91345481619787091edd480e8f68706a3a30a8c8e8848e99ab01d410f47858c36113427387851fed1e5e347879719a91d6e14886230eb5435e0f390d7048d48060f292009f5b191c7d647058e0a1e82900d16919f633528ffd06919a947f660282a2a3f7080c2ac51f98ac223428fbc35f0451330e0898cc2a3eb013408f4f738c623dcc33551f38b5e13948b851f1820604d28f7c3f106ca10328f6cfe7098d47ae30c8adaa2eb044c8ba51e98c8a191c5b051e78b92174a8cfc4a3233d4796272867ca3c7008c40151e18c22185c3098a2aa3bf185c30a89e0a3bb19243238b4ca3b7124423f5101888a17948805039a07219aa8ecc1e1054135862738d60a3af139c8515101a20211f20e5c1cb03dd445e2269116a1af435c38051d583ce3eba8e9c10f054d47468028776a39f2c7c8e6cf7b0f96178c84851cb8bb641a2899d1330da9472636a86d91fae19642ef82a2a38f33ec46851c583ca45a28e1c4ad0a01470622684c4a37f15748ded1630ba5439608781b121c93da67eb8f68a377032c05c828ca373113459b51b780ea05528d6c6110c2a2caa8d5c6130c2a2ce23aac0c9235914de7eb8755054a46ac29b51b5821633ca8d9d0ef082946c604b841498bf45f462f519b8b52466a8d7c04d082946b605c8766a3570d94085847ca35333f415351838b52460a34ac6950c5d41262c7904921451f8618387e098c316a46308cc8a34f113458251a58b5a1b228d1c44716513eb67d68cc89f03044c23445258a4a3e0239ac7550e69460e2879182a343184c5ea487785221efc43b519f822643b28cec57b1f25448e0f39122a33716ac4c35037a29240da8ccc5890862174a743c0e51d0d465e661846ea32b006c1055193896614028c8cfd7231f07848b451898722159424c9188a31b4604386518b89ae17dc33e51898c621f443a28556a30f0a44310868ea16f144c2d890b6a30b0c04196517ba2f61e828c1c1e50a6546063978d40a01b16a42b6900ca2fb33ec153517b8e720cc28bcc0e714d60a328bbc1e72127424c7b650e7a1ce0a928baccc3199945ce0f282a6a2e3189433c516f89623f82898c613226145b60f3916985220a82845d08b0cb1459e2ba85d2a2bf079c15346dd805e007436e51578a2616c42c751558862033236ec36306aa1b728a9c11521d9)))) (q (q (ReplayFast.packedGroup 6 0x174c2e291490b6631cc79482af191a36dc6b683bf01b636b481d84ad064213f40e8884f030606a40d28d8b1b4a353c6ae8267011236d468f8175023a34d26dac40b245236d281dc86309e63e840708405082107de1c4802f03ed074632781d0991b45241e68cdb0c9e12b410a8f1703a344ec5fd81d1041e223600d802f0711074630486270c7a44dc0e8801b1181218e011864f0f9e3ca444c888d0c9e32342568862991b2244646850d111e1f0c5fd4c8d910a223479488991112111c30d86450ba616bc33487ed0f7e0a4c42348638c1218ec7c9862716c620dc81d8862911b223431e84e5018202cc3278609191a1412446c4e51e5217dc60a802311322224273888ca67f1ce48935293888e125423444cf822a133a8fec4ab0a1137fe1c19292956b37fc55a4eaf879a0f1c73c4e3f827a399a718c29323f937e62ae83bb19b5339e6738e3099d337e475781731c7d1c060d8810f1c7d090e2d5824319d21c0299ec44d098d37ee0b98dfa9beb237487f41c59bea0712296cdd10a5a376a99dd09f072d4ce68ac8eb2a66f10544b08546a19b15b40f290cd163d4cd612692bca4031ac42084cc98706332284dc5a924013a4e5138c610f42176c84d4e919d223a4c74753338cae4cc62b692faa65f0ffc27784d4a65b024c04a8818a10f0e1c843532b8a3207ac617410d852e04341515329991e1b6c2d1531f97264c7c6835327876a31c2992c60d2647045447a53218c121834259531f876a33d2848d0910bc614d2095c0eb0255070e0de81c305414c7630b90bb22d11f8e02b87e307114c6e2f182a0a62f0784305860d262d4c66835877ca62f07944d051cb8b5a472a984c10f26114c56835873ca627064c93a531181b2275a7d6c5a91f590d66305860d06b14c3e08a8b18a61b4a6c2e9530b89462512984c60d260f045449a52c380824b0a982c29305f7088c17d530383ca335a8fdc62123f53ca62e185d29d4b3c3475282b11e51133e2718ff086c30d842678588a6030b5c16d81a724ca04ca97fc30105e9472e0f391caa5fb35fc1dc8ef0a5f707948e552f9870611da94dc43725354a0e10192829a9f01746a74295852a0a8a6a7c05f00c6353a97bc1c7175d473e30885ad239d4bd63069044a5e707944bd50638d060d5403c50358c2231827eecfc9088e3f726f7c30905320bd24b9d03512e637ba81ac1751bdd37b60ba816d1bd93ade792854d1dfd3ace0c480db0d41391e13c82369c830c5c33e4dffa06a37fa71cc4e30d913806256863a9be737cc0b9816d1c0137ce6f981751d6d37f66fe8dd29c6738e40b78e469bfb38cc0b78e409bdf37f40b68dee92e705cc75941cb83ca07844b940498092072a751c03700ed3a5e831814d02823a8a6a2cd45029a3a5a6a2cd8102863512978c20d226e0b2480952ef81e204a207dc0fb02314bb674583b51d0905a60b484b8a5cf12142534e35806601da701d2e702ea06bc28484750b1a1414306865f1c6a025c0d28e03208538d60ba816f067a38d2975c29905ed4ba60d490d0a5cf06bc025850909563e3270bc41f0852385a881c18725ca440c09352e58276375a023c047023d4b8e216835b04514b861d8843a8b8310ac2e0523180be018415e47dd857a48c402f87dca5bf101426d52dd89e2135a8e6c27d041940ce0899032a0ab138482a51cba39a175c8e551cda39a18ba96dc11525b3138c87646978d2e3a0a96bc419087907de02b81f6a4630ae415e8193025126764ce9230a5ab193c3e752d389c21b22968c4b10c754b3e2a9854b1e714b365c081b8a0bb067482e51f783a208a48fb802f0592082a965c4271f9d4b2620d84851f9d4b1e0718508846710841a6839483af08cc11781d70b414b1607f8e7c8f8f06543e352c3868e0eac960c46506dd4afe28a85a2a57b170c2d14e9782823a5a95dd00519f1479618091e49d2718e474952b98c2a155295bc0d700f600d468c52b58046222242bc64b0c8e215a1f5c5d107d54ace08a8cf2a5630a4c17b528385320ae287ac06b00d23c0c2448f0aa19304f409d8d72a10b192c149868e9d5736142a98d969c5f0f7c23e4e219c42019c0328e2f042a34926a6c4890f0133266a685448627063c189458f8b52163a540c59d21e9289e2d48cc894331914941439f8c920e7a4fac05f2109275e1e0803900ed1e060a08eab076a3ec43c0800f00062a0241fd0c922151e1e41f929914324ac451689d72566280c2828509141e139424884ab13ea289c2708787089a4152513c6150f9a289c31652b3907e4a6450c8a0f13ae23fc26f8cc2a56320fc28292b1095a280c50788ff09e2286426f89d7198733341498cc2a56320fc28452af8c4a19e413f8ecca55b011c03e52ab8c2a1274316505582ba131a513c565144d3f6608a910a9a0b13dc2824a2198fe21067ec910a907f2884420883f1a0a280c95684f109ee13fc50c8a0f255619ec5e58a27036e187c47f905518b228b2955d2ab255b2884420883f0cf219f45bb827f033a4a5c18f4d05944206bc420883f141e341433e8b7706024a5c4f488ff0a0212b49028a2ca55713d4420883f18f1341627a8a21108220fc6828c790cf54a5e0db83169a0b13c427a84f7107e172c5df921a944317dc3078a270c4a28b450789d705264aac8858d050e22124494b84990faa11dc4fa91310702) (ReplayFast.packedGroup 6 0x10d463c44678a12183443186ab23ea0a1c3048c4514b2095c65d8467028e035c3eb8ea28d5718243068289050e0bb4355811d14b11aae5d9817502e6311461281990371095e6878d230eae343c1438bc5187a343c691860b1956095c431828905020a1c11c841501b218243068c9f097e1aac176925714b21bdc09e843d180e105c2c14c3d850e18241768cba978b18241768bb297730d245d3d2d70b162e8e3b083fb07f1095e140828704ae035c0688c3d20462e9a12bccad17460e9c5dc825718de31dc1ac932697730e9c3ab8c77076a10443588c708eaf0e9c3ab84149747218c140828704722e8c63b8c552046323464f8bc0974732b4431860d050e343c66d8ba318962ee40ba8c5717d12e8e30482871892182c02b81f50042183443182870472323462b8c9f173600d403b86a50dee2f140b68ba29a9f0aa43c84bc58f2610f45e28417034a2e52691c28719b532b66568d0f850e095c66dc60921f532b61b28414991b18340a38c5714b131261768c44972b182c32e8289176e0e740478cac90c7218c306811c90c7007c012802b0bd217c430485ef05120a0414382ed14b231246468109180e218c06681a305b232c4107932505623212431cc4910c60a1c30482ed0c1634dc6348cbb01b22e54606821719893236304828705da296407f8cdb0336323266dcc2502da3112646c287051206e2624c863050e18241768a59051204f40a38c071f463112606c60b0c1215f25cac863006e105c1d38b26966b18247564a598c120bb45ef42f18a120bc428049f381b22cd2431c01905120a1c43149ef886a08a2443c49515b1218e7cc87888fdf449421e47898c120bb45bf435980a20d623abc60b0c1a015c6da45c584ca3122007c00f0729123e2478ee71e1a08446d0448f891e08541098d76891f3b5c10b8d8488d711ac76382151ac911ae10b82131acd0e362248c0d098907462d6836b2509070e183926a822f281c52c8303154103165328a1306062ab203dc8630ba617148a4807b0c76343c6398508815f19143258a4c80f701ec2e985c50b5e1394431864f092202bc55884ad0f9e045c32280f10cd21fb43f987390386031483781d1071a11ac545847183620cc2235d005248a28fa1c6d127150a0a4c81941d1922e449c48240c589ca19a43f78645018a24b4492892b11e6111c286875a83872b2456c81c3234a263c12c84148387137c7e58ad6818b139433487ef0eae1fb43cc81c3110e2b3c56689eb1fa22b2c2798bb70189070e3b58447091e049466684df1f9627ba08bcab11e522b5457a8ae115de111c49981e50ac6044c153870d0e1e1cbc3a588d10cae11a2078c61b23d503166a0898c815f49cc43185d30b8a45246b68c7306ca124403d85af09ca3ca4256903b09fa06a4062892d124a24cc49389290c3e02ba062c64f1e52031456a8ae915c2137c6618a4c818b124408b80f10c7a1cac307810b0cd21fb43b580c524fa11aa078c491022e18245b180f10cd21fb43f9876b0e72031456b8a89088e0cc4247813b08d5045e5678ac91596187c2268669091e1fcc092873913d641bc5429127147d03c630c861d159e2b944f980c520de1dcc546933f148d02be3348789018901ee70c927310c6174c2e29149106a323466d8e191ada31cc5ca807b07760ecc6b78d23034a357c05784751aa102be41a8c8d172a01ec1d983bb19b602bc31b8d9a815f174c41a8c8d1e5211c469181ab172a01ec1dd83b31b4e452466d8e19034a357c0e88d8d0a9a0ac46a7838d0916121c078808910c617146b68c731ade0d9424880630b5e13946aa8a2b1402099c33487ed200a1dac0e1846b022e02bc1024d55a292074416f829d24ae35460b68d389a9f283459c906f154e0c1452f4d23a292174c2e28835191a336c70c8d6d10c603347948ed2972b11c441a8c8d172a0eec1d98d50972b11c441a8c8d1a9e0ed46aa44718ba620d46468cdb1c3235b42e2914910c63ca40d48ed3019901ee43185d30b8a452441a8c8d19b638646b68c731a9e0ed46b98f2900f636ac427828901c212b46918ec300aa05d469f407b906a32346a783b51c32336c8a4807b056236442388da080f720d46468d4f076a36842e98835191a336c43185c5229238646b68c731a9e0ed46b9818701b62e5420d80631e5211c46c882671c36358c0d284ad019a2edc0708d231d86021c02a90a11a7e422403d4e1b84ce018c04483f321420e44243848b21b608140de80f50dd2087a6a7c8630ba617148a48835191a336c70c8d6d18e618246e18ed51e8642047d081a51d8a05bc70d8d4f20463be410884711e3d42062e98835191a336c43185c5229238646b68c731daa3ca414480e1095a386c761805502ea3a2a769d03b0641386641a8c8d1a3e22bc6ae8f5d075e370a6aec3b5075236ca66dc2af01ca01f40258cdb076e0eb41d98f5a99b7336c7ae83ab1ecd336e1d483b11ebd323664688630ba617148a48d1f055e36ec66d8d6d1e5235745db84ad1ada03340708e1918e63b4c761805502ea3a12761cdb522a210141904db587120d542084d6d802e00a499684ad071135766468d1f1b76336c15791490c12067c0d28ec31e7211c46ae8f1a88e3193c30481d108e24bc26aeced31aba05bc70c4d5d9a9e408c8404d4f8c9e2d8a646cc8d1a3f03940404c8d90c6)) (q (ReplayFast.packedGroup 6 0x27521cccde1025a372c0d08dcd0112060c0ac8dd300c2066c6e780db034e376413381a91bca0e9c6aa412d9bc2106c0ac8dd300c2060c0968de307e6373c06d8399091237940d581a51bb2373462182670562022485089f5213e050468a8d6f0ecb0e9c1f283e11bce1edc6ed43998eca37841f98dcf0836036c5bc83a71f0e0e625bccde107e6373c20d80db0f02347c68a47659bc20fcc6e7841b01b61e0468a812d1bc605646e980b50a9a40646f343f39bc2106c0ac8dd3061606640cf819d1a2a37346f28dd901b212241f9412d9bc2106c0ac8dd3090a04b46e7830b0332067468a8dcd1bb203641f9412d9bc2036c3b2814302b2374c0968b7918b535be05a80809aa32ed46ed4c5b85623762615d2e31bbd2e166e780ed1a292de60c181a7034606ac6e58c43170a3792373c0c9016a0f6c372c05b00f9056606381591a2a1b9c2758de919161b920acc0b5018e056489b46e78306031c68a8c8b191e08346e886e51baa0aa46848de9011609946e58dd7058630ac6f08dcf1abe03640cc8c4313e91b966e882171aa113ae27585f99bc6316c0a6819b1b9d13ae2758d6f1b9d13ae06381411b96375c27586e71ba513ae0648c571b6a379c0a08dcb1bae18e470b8ddd01ae060c02e81a71bb209ac0d08dcd011206b437291110de6428484f81a91bca199c2fc85c10afe13ac1d383df16f20e5a275cde51b9a060c06484b319c213ac2608ddf0b120d5493f4e1787b22ed47da84b31b570d7423e45f98aa617e26b7cc571b6a379c0cd8199033e06746e58dcd1bca37646b78dd31b5603241f984890bf317e46ee4db59bae031c10a8dd31ade372c373c2c70dcd35be0a08dcf00be35bc6d5c0d91bc1364624483989adf06746ec826b033e3794333842b033237340448183018e06b48bf820d191e0aa41898dd49857031c61582a9041930ae6b78de71a2a035c6ec80c9173e2e6c6eb85d11bd230ac8fb8ddc9857060c1358429185612246f281a51b9a310c04489f4985730ac0458c549adf345410b8d6da27637426b4c2a9041d0d862d183608ecb0ab437b86c08dcf083c01581348a5b09bc89d820d1a123742166c0e70b05084e20c834907f1010e021834701b6106c03187630dee427c9648fcf1b9612046f28c8f0352375404581bf04ca1a1c35080e9059a04e2076c6e71bba084c6f380ed1ba214b46f046e78616038c6eb808107b63a1c1a182c91fc20bb2185cdd30eca084e6b48ddd0616374c37382131bd135a61ee8ea8842735a41098d509ad303b46e84d6785e60582097c19300be0ac400590a12196436c006820480170024005812e859b061c0c48dcb059a37626b2c10124c5358e6f08d5f01ca34541088dd3016e35946ee8d63226d35960738dcf01ca34540a08de1019e0ed45628ea29ac700bc05c82289abf106420d8ddf25c637723d8c3370f61355620e90649aa317446f34d2380ca03940664d0f8116098c8504d098422375c1638dd2998f32ec6634cdb8ba237a2663ccc71bca2e5c6ed80e501b610640b18f991bc600649708763213e4b248b08dca998f036c20c843b0ec6427c119848102c6378a660cb991b9932ee1d48ddb00960e9c7c64ba5866e375a3d5c1391b950c2e3738de904fa0c2a373ccbb1b962e5c6ed84290dce2e946f18fcf0e9e1a34071815f1f32374400d91391ba609a42a981bd040a375c15883430f56376265dc19b170e0d0c6eb4b79868e376a373c6e716f2372a373c4850912378c27f8de48ae700647d9452d842e34546eb8cbb1bc61ab46ed815f1ba214b403285b3253637941a38cb508360d0c5c3819b1b9612241ca87490dc20dc2296ccbb1bc61ab46ed8347196a37a42a48c3f0e9e057c373852d0ae618ac8a58dd699771574071838b092232ec1f380809977012c7cd4cb5876a0ec41d48d151bc61ab46ed4cb1858e375a656d19500f932ae1328f96993f10bc1b04c998586375a646c3d7010531be1548dd51846373262bc41f1bc131566478dd49897106c6f0479183064342228c4510ecb379c109815f1ba1114668f83a7172e376c1ee8ddd1c2e154c1a38451172e376c072808b04d201842a9879108520d1c15481311b9e375c3b28dd901020e9c1cb93391bc1312661392b0987b0f547df4c05865a30148ec4c25984a36c41da8f5a984b0ea41d78dc092e725cc6844bc5a15a2aea5d9ced11ad205147474b959eda289259ac1450296053470e48e3822a2a7a431c1151281095e087811511c5011e1438257008e1e223ebc57d0ba5011e3eb8609050e218c1728c45008e2ecc59a4047850e182443182e50fae31140988c07008e2f7c0329309090a120c65a8cc1033e2e52431c609050e0bb43eb8c4510c632fc5d9c6ad026e1052431c04717be1f5c622806510c64c248ae87d7188a17a42f88c0705b21214241819d196a33045cac4331729011e43180468faf091412b82870d561e223abc435061e00bc11446ab826e119e7e28414825b061c242812c808f183402342ad88364b82053c269014d095e304828705da1aac127808f04ae218c3068281050e119c8fa8a59193245746038757027a00dc65d80d9055a32fc28089f318e6106c0358cb48eaf04f401b8417197603644f98cbf055b017427f8cc1083a0ab4660819501d6022c83e875324ea3104131826104ca43d465a8cb1198e) (q (ReplayFast.packedGroup 6 0x3e9c6ea84b51acd040601683290dca27bc6ee867301fe373404480a5031e0b446e980610202040c36d86a1040e44448b581ad22fe1b3c074802b173e2e6c1a6859b046e173c6ea86610ce2070417983130f36181c276816105660aac28585ab073d166e0308001173e2e6c2bf83fd096a1e44303859b0dcd1e4633884fc8dcb0ca433980ff1b9a0224052818f05a2374c030802d02061b6c3508207035a1b3c074802b1bca1e446ef84c11a360bcc6ea82370afe0ff41a686e48f23373439f875789ae162239fc0610afe1674373d24d1ba91b964f78ddc8db727bc6258ddc835b19cc07f8dcd031e0b446e98061011202940d686b59abe3782194c3290ce70dc46f045c18afe08dc6ea43299bd203fc6e68089014a063c1688dd300c2315c350820722221bcc346802d065237942e085530a9637746f392e30742377c1ea8de1098231346ed45c18cce0b446e980a5005600042e0857f046e37545a38d168653315c01688551bba4ba41688dd30aa6018407f8dcd011202940c791110d1a0aa468b82051baa06f46338dd085a332c4015820e850b0ed465d8d14814b097c05280ad805644da052cdd30002009412f82d11a4634541338dd9003e31e46e780cd1bc209846ea82691bd202b4052802d00562e7c5cd82370d6a0a1418f88cf053a19dc3398de5020627bc6e58d4d1bb90b466e982611baa099c6ec82691bd2029412f80e9005600045cf8b9b0db60ca482e8325046e0aa414e8dcf06560cdc2cd926505a2440c6e546db84d237a41308dd504be00ac2e682368ce719cc2cd86068b7f19e42fa85a085bb065c3c882c51bb1073e02e841d06e21d4c3af87948393107c6ef82dd0b160d245d141c7805e08a497189ef0742105c2198ddf1bd207246e981cf1baa162c0e383dd07aa34546ed834917461e520e3c1c71ba2379c2df82171a2916fe07683db0a0d072604684331bca0e9c20b837100c209a40e48de7042a34540768dcf031635520e4c3dd07aa34546ed83490f2a1d8410883fb1ba20fe40e4852d8b163752275c3270cc216fa221c19300be0dc40a084eb0a5a1a74869907d024e00242218de90eae377420d85f99a1e3152296c371173e2e6c4eb8ddb06ae01dc1d383b507423772275c0371ad9110e20f826b21410fae6ec81931b96063c660435b800204ca021cddd074e0d6c2a485531bce374c1f2913b1bc63744021879286b737741a3841b074e0c2e1cb909f0ec61e4a02ccddb1bba0d1c20d8063012a0e9c1b88001085e0c2c6f4835b1b9e016403280e51a4644d41ce82711ba637546ec855303124cec6874059812a10bc1858de906b6373c6ee8ddb074e00045cf8b9b1a2a0fac2a98dd3227609bc89a86db1ba201646478d1d226e00ac6b183610e7e372a1f5c3470836018c1b88ba9072e05048ac8dd71b9614b49748b991ba60b146e682691bb20224759435b81da13fc1f4430b885e00041398d2307d50b761b892d71bbd080621a800104e616cc691415984fe019400080e5066e16cc9518326825b035c0a68076801b0034054c197031637646e78ba500022e1a006c3b506e210a40318265011606b43508fb122b200342a98dd31a3a0aa42968dcb0912003c3e3400d81160994214806306e2444434686a122b20ed40008d911b9614b46e98d4f21a100060068d1500020e9c0968ddd019202d4372400d800237840968ddd01920f2c1e08d511bc500066f08371025a37740ac8dd30002107c20e84191bd237946ef81a9035606940cf835b1b9637646e68dcf0562003468a814105ba08547d88de70d4630f44eb8dda801b378400084191bbe04b46ee800d1bc60f6c358400d82b2374c6f08001083a37940d58dd90352372c0cf8dcf034a310c1b881431722110c36040019bc2060c1858dcf000234540068dd9034e068c0d58dcb1886379405482011bc6120c09485f90d8108060008d15025a1b9c6ee40a9825a37740a18de307b6347a006cde106e208040008d1501520c2c6e781591ba601840c18267001a372c0d48d551bc900360ac8dd300c237841b880a90306099c85090db025a37741588205001a1b9c4fa81431bc502a66f08371025a37740ac8dd30192023404480a91bbe37341ad81a1034606946e58dd91bca04bc2418fb507b6378a000c30b1b9e37841b881591ba613ac0448001001237340d081a31b9637640a08d19172113ae0ac8dd309d61eda2fcc6f70f2513ae66d8de106e204b46ee81591ba601840c180c909d609a485090d313ae1f7c6ed430b9bc20dc40ac8dd303060c2c0cd8199033a34546e58dcd188637640448267056227d410a84eb0733336c6f3437181b2036c5c24201825a37741008d150bf20f741eb8de71bb60e640968ddd25c637840ac8dd300c2060c0638ddf069210ec3b187610ebe1d041fd875306e20fe41308dd10afe37540e4824b046117e60968ddd01920e8a100c12d1bba37840ac8dd300c2060c10085f90d62377c0469064840305641008dd28bf304b46ee81591ba603245bc85f91bb61f7c3db45f98bf237840ac8dd300c2060c4eb869d040641f43a980890012373409381a11b952de60968ddd02b2374c1ec87b7842a379a1ccc08d185504b66f081591ba601840c1812d1b96069c0d081a9033637646e68de51b9e099c04480db073234541da8d5487330e646b743f38752) (ReplayFast.packedGroup 6 0xf546f08ddb014a0004035839d1baa4b8c0e48de08053009c6e980591bce00042e88283050e37a46f082690aa637740358029074e0f546ed80a5073a03346ea809503910296219842d1bca377c04680a480530dc40008c570086345402e80290d6210cc6ef8de5011a2e946ec8667032e1a8439385bd0b8a15fc93c8dd4814b0f546ed80431a2a02a40e7402980d603340148fb4804f378402c8de7191e375400085d11bd209941378027014a37740218d15082e0dc40068de5085e377c1a680431a2a44ec6e8803704de44dc0dd8d1d00ba2e7c5cd8d091b96375c15b92f109a23732052c26f00e2378203fd013226d01660218d15042a085c6b68dd28087010c6f385b301ea374c02c80b701720aaa02cc0a51bba010c6f380f51ba6153402c8de90b6603b46e78065000209cc03f8de1019a377c20d83b3086e0d341858de48097012c7cc40f580b237a4187801b1f8d029602c82011bd101662d785d3008716cc02c80431bd101666f080ed1b9e0004100807f1bba331c6ef40439a3e2e5c6ed8de101da373c1ee8ddd0086331c6f280591bbd01fe21882731a4501c60e3913680df34740738dcf1bc2375c15482c705860b241608dcb08863762015c5150a8900461ad800b831e37746258de100de37a40058de5003e0094008929b1b9d0046015806f1bd20a14339801105a2374c0c78ddd00e2372c02f80a501d200640c3878102b6428468a8143213e0c4a037c6730022063c6ee80711b9600646f0806f1b9e1e047e38d1480df00ac0058de5003e378400880711b960b446e98673014a063c6ee8553025e376401280ed18e60cec65a8d15085e46ec64182111bbe1d3c6e886f3049614b42dd402b80220b446e9818f1bba01c46e580a50ce600ac6f48553025e09c46ec402b80220b446e980711b960294074827f04f237646ea819305621be2008c673031e37740388dcb090a378c0058de50022061c1594011805637641388011050a03d46f4401180e2372c1688dd30022375c154802b1bb2002c6f2805f014a0004350872704061ec419b84eb1bd100460c78ddd00e2372c2428de30016379402f80a501d20042015c18f1bba01c46e584851bc60b446e9800b1bca017c05280e90562004601581011bd20a1421b90a1229a27d484f801107260b446e9818f1bba01c46e5805f01d200640fe868500de0bcc68a401180e2372c05280e913ea017c85090db213e0b446e9818f1bba009410282ab002206f46f383971ba201d403f8d1482030b446e9818f1bba01c46e5805f014a154c07a90a1213e436c1028011037a0e5c6e88de1076a057c68a40f5831e37741688e291ba500ae1688dd3031e37740388dcb00be0294139826d1bd237542a9808b207a345a005c02b0016374c080827b1ad2002c6e9810104f601c46e58195031e377424480f51b9a041c08280a501d200ac5cf8b9b0ce6432c045808d1baa377c13a820f0b3e0b3c30341019bb2063c6ee80e900e2372c08087c72112002c6e9819500be19cc2fc41018016374c154802b0415002e0388dcb00160ac40808dd88017063c6ee81591bd2154c0388dcb032a122405280e90ce6002c8654101831e37740ac8de90aa6040427280010552375c19b832722e20baa080c18f1bba01c46e580e904da09c46ea8dd9056204043e3415980e2372c0ca818f1bba122405280e9000209cc3398285219605641588dcf1bb20cec5c342858056022c0468dd5050a377a0acc67300e2372c0ca818f1bba122405280e902b6432c0a092e505520ac468a81591bb10c4e6f182f38eca3e32142c59d046d042625a832081eb03d46f482d11ba601c46e5818d0112063c6ee80a501d2007c012800104e619cc08480cd1a46039c68a8dcf1bc2050420d8dd7190227d46f282a905621ec46ec410981ea37a40388dcb031a02240c78ddd00be029420b8431086e1a846ef8de51bc245641a68489050a0e5207ac0f505a2374c0388dcb04e237641588673021103d633980711b960b446e981091bae0ac46ec818f1bba10a40c680a50112017c88886f301ea154c0008cd08213063c6ee842900e2372c0c680a50112017c350915922221a341688dd30aa603a44fa8205002206f41cb8dd1074e01d43578d1481eb063c6ee842905a2374c2a9807102ae372c0c6808900be02940748b9d05520a7408484450ce6444435089f521961a348ac848b040a00440de80f5072e1ba46f080750766087a168c26f01590ace27f8dce845702e47da418f80e2372c02f80a5005a2e2420b8433085a37946ef8de1032a02341b886a10dee0e841d392d68203414468b4071820201c41398de880e308ac080826f1ba6018407f8dcd04e237641368dd505e6063c04480a518ae45341598ddd0aa6114468a8071121d0ace08080cb171108ae07f8dcd020209c46ec826d1baa0bcc1378dd30382063c06580a501d200b48559075045605842bf858b096a16246ef418f8202032c07f8dcd003e00940c2818f1b9e31e46ec42078b321d5a080c1011bb243546eb41ad885e377a080c2d11ba6018407f8dcd01120294074802b031e0ca433981ad0d9e040420b8435086e10c43508ddd1bca377c10384c11a360d3417985c107f90aae00082151a463452080c1ad0d9e0ca433980ff1b9a063c1688dd301d200b401586db0dca04046ef873f046e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c7e846f38b5a2f6a374c5ad21ad1b9e09f92708dcb109458246db86a636aa2a8c55124e91b3e2d085a7086a38ea35ac0531ffd0d7e0c692ee85a700b409a82cb05a60d7a052c0a5184a0ee41d883ab1b5d029605286b5078a0ef46db46b59eaa0f2c6d640a5814a3d5a350d08f1e651a362fa86030bf6072213dc37f0819083613d820c8ce73de42fb8be68ccf0c04667463d8c424a0a2fcc57520dd177689b85cda27614642a145c789f22dda1f7c3ef0f8a0fb22e2c15709b517068bd8d408b7f0a6466745bd895a11e22ddc4e102ba1f6a2cfc1b124d9166e180912e8a730c0c975816d179d14b60d88f6f0a3f1c2493644fb8a1a15842ab44ed886e46f20fbc4f709ea3f52052c0a51ec1015e02b81f689d70e240288410843314cc67d8218891716a42d6898888df13ec2df4451819a13e42e685be88870dfc6144429960e128c4a64425884a126491f4425884a12742518ac8884b249424a8926881311d413f439f8116438a090c977021604844b788e122161c1c3898291131e188c09282bd0406265210cc2930549048608e82190aba0484313810b095a18fc1cf8575132626540f283fda2fa23421cfc4ad185e264c2d4899724ee092e6448508843304743138e008243142c313810b104e2094090863b200215742ba897f1326079409382a706ca1c34802872f218a265c28d851d043203dc1cf42198c060862090c1210c72092c4c9854707d711d408e424b82160794153870d0e5e26542b190c50496265a1ccc4ad0239048630185fb0c02189c304863d0242264c1cc80f703ca1574285810b104e209409382a706ca1c3439790c5132e146c28e839fa35e00c21ccc2d905b609ec03f43939d963a640a08d8486e312b47c9435b82ba4baa1aac61720510866375873304320cb40fd90668653079417543138c960a643df430b8ed648d43df42eb8d7e1964397871105d50bce2d681e70f324014175d31b0a650b7628585d71a1a168a168c00d0c024b7a0a9c05f00ba054a167c49d11110b26082851f1fa63ea2161c50d0c3e179a160c2930a710ade22a8405185a11f2159c5a9246d0ac607392cc85570dfc2a342858abe184c85e4283a0161fb438e8717241a0bda083c42f020d09fe02a90f9071109f61af8fb484f302dc5354269822a043c49d424b8c1230d48a4807b0a0a0d047f142358b860c52117c42709020e5498c84a6842b1ee433e420f86060c2454942058d7a1774298420185fa4bd20f9cc1318fd073e07c8199202d07261af83a0838f49644f041bd805e08bc11a82790fe9049e0f28127054d06ee312857c835b101453e41978a3a00320c9d21d0a65063e3258bd482bf079414990bc82b7171c46d41598362043c41f412f8c2a184c592412799f614d2083c3550b110416016801d0231040604a806904fa455207acea11cda04f46cd40eda52a03b4711814b1a9103b60a2813f1a5d02ae2fb860505b102a66e28dc90cce36a2052cc25078236e2038ce97176501be14892a480b3138c08a902d08dd010e1208409054100a63008c28804f049424e8ca88023088c6f7400d880a169a005c6030bea0b5a004c27f18e9001e08e872a800703e480b40018006000405c80b70162009c6e9826905560e62001c6b5001a000c6e98c99000202dc1064003801a00446e58001019e02e405b80b10086345402e82ab0422379c6e88dd701ce0cdc6f08dcf0282061c004875321421a7484f89d70052376c003800313ea080c3bf800a801300446e5800101ce373c0c380431a2a0504045808918de0022014c001019e02e40218d1513ae01dc6ed83cb076a378c5da8ddc801b00446e58001019e02e40218d1500ba37640c980e71bc2373c0a080271ba60ac410a82111bce00346e84027808634540378000801b00243a989f50d3a000c4eb80771bb60ed4005c7df1bb900260008de10022372c06780431a2a022c0048dd5024e07cc7d88ddb0d46275a000c00d1bc200046e9826f00e100066f0800d00d60004076800b083e10646f48ddf04e60254066400b80b2379c66d8027005237541308de106e2010c68a805d0156022c85090db1a2e0aa4076800d00d6002c00080a51bbe0254066827101523762052c027005237541308de106e2010c68a805d014a02ae07680291baa07046eb800d00d6009c02c8de7000202ac1f58271066e03342e8828d012a37a411c8ddf0b1632aa076c0291baa09840218d151bae37841b8800d004e017420b8433085a10d46f28ddf1bd2029416e81951b9502962c5808b19d900a60218d151bae08446e88de106e2003403580591bce0174000839d014a07cc219842d086a0d0c19b8ddb1bca377c6f48dcf1bb20f04046826903123552006cddd004e010c68a8de106e20ed420d800d0052377a054c2b10f5500360068001012a44d46e980431a2a01646f382111ba22e7c5cd865f04aa07c429f8414814b09b481840299f0e3372006cddd173e2e6c00680292375003611c8059004e105c6f380431a2a2e7c5cd85d11bd2378432f824d04aa37546e881bf001a32ac6f2858b035900a65b18dd6804f378401480271ba6010c68a80a504da0a3412582111ba102961b880591bce17446f480271ba6154c6ee80a50d62377c0218d151baa02a480f8dda815310941e08bb8814b0e9c0138dd300b2379c2e88de904d2) (ReplayFast.packedGroup 6 0x7bc170902081831b2c03881ef03ea0b8400f80151006047c06080ed1076044c08d480383de1b2c31d85f7003e005408c847881db1b2c00f801508c2125c08f80ec8d9707d4011807103de0b840348067003e005425884ad0c72200c44292b5106e047c08981251c4107d60fa81ef1f261b2c43241f5804607bc25684b103ea200a1f6c49d257103b6038806700ca03b41a18e2c83df0fb40f7889480df185c03741ef83de008c1f68071116622247b787cb200a211c87f926903ca20948a7888e8aab044c2aa41ef87da478a010c015004220540f743ed80e20a1c03888b300d2019400f8015004207bc08c883907da123c255833d1f0633644148bd70cbd20e600a801f023200840f78071116615dc41488391f062f5c5b18e52907301c4459860d170247f240ac07105fa22cc00a8021175a197a403c10f1d011f0e306929e8d970054033806501da007c08c467789624002235c125052247420facf6500462224035806700ca007c00a811f03ea03b408984ff1085030640a889b018220e208dc06911423992060c06900ce007c00a81251d360464450407180e203048828e2b0a110306459846b201e19dc0608b87003e005408d8f83205d11ae33b80c1170e201c038806900ce019484a87c305da40bc365846b21923a4233bc6770362201a432c57b23c5201e8f1880722de01c48f18807096218d41f6485788360e5240dc1b1179d201e17680708d97019c0328b351a8604fc6944697852245d21f6c06b00ca0fb2292c29117090b3e28681268187125434b84e3195502ce29286ca80e30b3c03580710166201c25580c316ce3152061c071059e02cc1be88068167045423080710186007c00a80b31036203408f84951cdd206e0618071103502ce24892d9103501c606080b300ce019400f801500e2118408f81b90e55210e7118e6b091239c2038c67700d2019c032801f002a210c038811f01da1cac24881af11363dbc3ea8739065e0c0416a8839212604946a482111d3101c603882ce90870b3c06188a500e312ac06080b300ce01940dc8070859f0b3c061889523c607d4085802300ce0194038849111124ae442342cf818622540118677035e478c4218837059e45147b6484380ce01a416a830100464814444432788ea495a0fac06700ca1cac8f140c3818601a48208023064e01ac00a80210aea22440fa888f03ca1744432483390ae3b8a193c0c3235612c47c840c38cee030c060883310860c9c4348871060e4432438c02300d2235444848699066451a421c83323c63e4406080b3095a411c0dc9052906715ec32080c3018241ec193867720f601ac0348023106e226418389271d6e224233bc875195201ac0348677108620cc432cee31dae215e2a98ee890674424419857710e1210e00a80212212316c419c87d0c564944654867700d601a45f3467790fa019c65480690cee0c0416a8cb1106519de2d7887d0c2632a40348067196a20cc16a8cb91102170c33b884310f2215c149851310d2307c884887d1b7e219422390dc910321f419188809973493c43e4cb590fa32c665480690ba237c2493c06900ce3a9243ed109124e21f2656c57b0c8132ae24a8fc899530bb4884892780ca15ec258892682cb11540b2479b8f362d4c2b78af28f3715a42b18aec8f1f1e3c6e190b31ec51e3e3c7879b1b7532661c18d6a9913195c7db47a78f4e0af234cc30325061a645a3483d944e20f42c74c839f3e103a637cc6f19cd3206640817302de392a640c00102da381263ac091209d31be674817502da37aa115c35307ae08aa62bc15d151110fe62b843e98cf05743c24c5b8aee07d262bd12501313156255847e98973dac23e4c43889a2a5a61ec67b09f912f625e850896cf48b42844953893a254a130cb670cfd089e322864b150507060e08261044d30ae54392b9152130a671f8d92984b138c08a908a8127024c72b4c1389060d7a28ec50d03ca1472607c57b1e51300e8b082de97cf3d1c9678f0c97b72f6c5f38901092a23da5f3c497094628425edc8f513f612745024bb98cf64a6c33e48dd91ba087a5d9c41101c21a020c9c5ad03c6064a340c4110d0210325d4d207137a16ac5ab4ba583ca2e8e6ab8563238d2e7e0f2861b1fe92e7631484f10cf92e6e22c81188a3b158c29a422da5f2180461741d9845a14740ec4b91834a410a3efccf31fe61f7a5c4c3031ff61f7a5c2c6171d012de68a0910a91a323443e54b77838629325a3c6130ace18ba592c10f12092c16280850909ca2c1210ac19d04292c160d78ab494fb34c40a28e2494d7050c6924709865e1c2458f4863821e218a4fac0250231275e0978e80932b0574901910a924f01ac1f6910885070574270828291b7043c08a8936908321040bd48d18ed61fda467ca6d22161c3c36291b6907f40b43fb4827821e045449f47c7821e1f1a3efc30325d51f6e0f2874e8f8f06c471847b9861e0b7a3dbc92b0b5224ba28fc36b00b1099e28f8bec813b027408c426384ce098c77e47b182da49b23d5ccb90549123622684e709190ab606d82ac871b137c1c6479b876635723cbc56d26051e4e2718c028f23108484b468d8bda1a323c0c64f22250fce20d83f28eff0394656476581a238d23abc4812595118e2d484628ea716b43cb474f8b5247fa39fc61523111c9e2718c0e8df3)) (q (ReplayFast.packedGroup 6 0x30d20e1c1c300d62b84035849d1265070e0358aef0c2e24cc95d81c284cf05ec701817e83871f2c420406980d6070c15d8267065e099c30b806b038619b424888ab0e12140427282831fee2a243f68069200a46d2384c4910e1209145c487b706ed19b65f687cb0f921c7440d85e725d621c462b432f80d6293454987e9092209141978b890e6605748028ae9236a30c2133c06b13f2272c4ee8267092219b4122926c8cdb1cc47b888a52131099e13381b111e50aee15d866d00d6070c443904b09221c26122856d0e11221e4438acc91572c1451848a589ca1402336c2bb00d602be0578ad4857719b4035861703861fa45f687c90faa1c4c39c881b05320aec893922e903728c488389048fd32a4c40d89328cdb01ac0e189f91396277433687e8912f06ac282480da2ee2032442c06b13f227c43cb89ca90e32fe4336d21504cd155625185548bcf0c247b890c70cda13942f392ea8f6f2ad45c484e50bcf055c670437782ba2b8a107c4e309c22b2a0e1c1c313ba070c1078a3083872ddc18181c313f101ae03583770bce12b47c887b710930cfc28447b78c9a1f3a2f3c5e706ee193417f87ce8bcf01ac1bb87fd23850fb62e187fd22e10dde1bb8a4b15da225c1f6806b0c1a22ac7dd8adf13ee266414c85ad110a21243db8af30a1a179c573845509e214dc0b5871f260a2bda2f3caf30a1a0a643118023089a3dfc2f384e502d62bda3dbc60d1f760c0443843778f6e235445283768b8b0fc42e248d5a6621eda2f3c50f0446179a459c291050922ae3148eb5253a13dc11248a58c9a01ac1f688a185fa403a3dbca4515b21854149892b10d24a921f6c7b707da24c23fec4f50ff91ede1f6892b266211443db48898ace2baa1f6c3ed09c201ac4448ae708aa13c499792dd0a0a09e444dc0e7107122261f68889150e28c424e810f18552226270888914822b5c0f7830309e20c0489789ec911306c424e861521f921062b6862c87db01ac1f68a91149606c4087888510810fb6444889b0b5211445248add021e0fb23c1c7830995179e81285e69137008c36487cb1ede44c456d488990d222245224899893a29021bbc45106ed22160ab815d110a2b9a44ac3650216476a448c44d20a9223e670892891132bb456c892b0c2a4a9a442c45525b922062708a4290fb02e406481b8862f16cc18b48799c9a405c43ac4f70cf921c652588490ef121a6576892b093a2b62432cae71252127456b446b8c4611aa427c9cb22ee25da424c1e71331211e04f840e90870a2c1128813242520ee67d851c802b00546254093802a024a41cc01518e91ad600a86b4906f00545dc46cf802a1b3a416c0152619056e00a815a801300540044829802a20b2412c0151c810c5e00a8316902b005494b4813802a2f2a3b9c01525350a6e00a829a8d730054722439d802a0e722e3c01518e514ae00a8c468a4f005463c4523802a2eda237c015177d09de00a884e844b00547ea4219802a3e82066c015019907de00a8f6a835b16b40d641f59f4a33320d6c1e7184903b67eb8d5680d703b403580150c4a171c2788cd30cfa31e42824065802a170c64a840500ca06b42378bb6835b170c20281ad213a075c2fa827717dd019600a80cb0172032403240718b8613c4033807102d617dc31492bd18464b720f7c1b1021e423208fcb8b09b102ce30a84470532047c05985230a561ae208fc615088e2fcc31687cb0ed60c4c2938fc880d701ac076c02303ea1dcc10c81f7023e2b2c56689eb159e03b4112411f83ee07d43b9821903de047a0fbc1f7147d086683785d1062907be0f78ae503ca04542868563043216b4406c287132107be26f8449004607bc4018115107e24b424b8ada83ef00543b98023109229145218449148e200c4e581f71d69200e0f2850d0522461c86742258a1a0a6431082030ac63dfc8f982248ee700540fa86250c124a7c94e82ff0ffa45c49578ecd0a0a1dcc2e1831d177e3e2a3fec0150b6613dc5db47738c4a1da676682150a091b2e38882c28cab46346ab45998b5a4cc20fac1f50dca2b2c2708ad3159a008c2288ad10b5246845674237846e391c13b867a880f101c04f44c78a02142490d80df1f561a04203c01d1f4d0dde2d685a9132d07d60fa83770dca11442718023098e16a42038ae7025e2f52263d15315ed11462e187d6880f11240ae81150fee1da43b98fe70db2131c90a8c7e86ef2b8c57684df233e24aa0faca4b1486137c8cf890483df23cc66189ec823f2b8c49584df19862b6208dc015253a2eda076c44d159103062758fca815f1254570407189e218042fa84d50b32019a035c4f1232501a62488c312095019e278867880cb101c22840318aba3ca2011c64b0046292c3248a43015e13c43238a490caa24148cf8a3f08aa3052011c6490c96290c05784f10caa177c28084ad120a29048ba8a3e8043005404791f500623dac1bb8476803f35940994015804207bc038806900ce01940fa82e1002a20348f187fd003e008c2428e951a8e079410b88130af23a72011c07103de07d4170801523c61ff4365802100d201946c788ab1db6085c2bc8f20803f00840f7806b00d2019476c8d8b03ca085c40985791e35005600a801f0232008c45981ef0c1201c40fa80670d9601946718e2c804707bc0fa80c10c6a22848b7802300e2) (q (ReplayFast.packedGroup 6 0x3bc203809d0c2e18bc3e590050c564c7467981db00263e1415586e48027185c31787cb200a33cc98e803f0f921c4c14892310f5a191c2d4850f17ba31840ef8e3906aa1efc08684e106961a2400984530dea12641b7409d8c2e101c31787cb0f3212441488e81021611fc1b28a2707064014248862b13f2126404e8868857b185c31787cb200a27e46308365236a11fa0f5c617080e0a4440341dd83d61512077c40701de077447f83d113d1077607782bd1242101c488830303b90af620386170c5a4aec3e540ef880e03bc1a786330f96401415e88fb25b623d41c1910111fa437c2adc29311e10d3e203834f07a318cc3ea873908e10d3e0778407021e27248ef8b78857b143c2d481e507a1077630b869481df29e420386170c5a1f2438987d10e8a1f2c8028647052245a4679803f03ba1fa413485130406461c15e855b01de0d3c2438cf90fb9203e08a810f12311fa680291690fd233ca3eec80f0fb90aae2bb82aa94f3101c5498a790c2e18b43e5900519e61c7467c853912192a4e20386170c5a1f2c8028a79151333e448f4a79880e185c31687cb0f32460a526c06b15a9290e44988f8947f33fc2068c9f1b7d27e667c89448fd3076c0858cc88f370e841aec35d08ed01a631580688ef71fa43cd46998c261a62246c61b09190d862178360840f1804103451780d62bba1bdc51706f51d4e22b877a8b0b196c2c2825c83e7192c0f945dd88322e9a0afc56d02bd1446323875286c709bc2ee420786c6081a0e6c64b03990d9e1b385110a6127de08788fa894727dc24a84a3121127de483849d149d277625284991291272e3588078815f02bc24c849f160d268e2708afc932f138c27089fc932b138455749918922142245ccc431529085610a867c9113138c49c45bb889a139c2dd44cf822a2f84267481b822a4a4a406ca0b093a23ea04ec37d0d3622ec22c809d0829101e20388c7110d172e30b8613143d101e20385cb016a02e43d545cb8b960324203855d050e479c40685d3086222222e5c8870aba21c420391bf0f560a1c27b85cb1036012445588b921f925de6fe8ded1bf63ac2438c2ab06fe0cca203c40710e1172e2b68282880f16cc2ae85cb23ce0a2c1128959080d22ae30988aa90e31574438481b8ada206a4acc1b5070d122e245919b1571101e5d981b51762101c2824927803a027a46ac9a3134216ac58948c789561872457c7cb200a463a16dc37d241e22b416d45cb8ba6172c7f1828d0a0a4a6433648ab8c2a185c5064887910e1fa42ae8383266d1d9e2718115232d15563db8c308a8f37e44578dad077e36da21ad25f1b360eec79943e7894a127c49c437b86f21502024c0490b660c6c0188629063a4a7406680e701c24a647c5433392c2105218dc31b0b963ef2187c3830a810b6e7e183e6834f0ccc32f40498aaa157444c85550aba069c2e9914900920a348748515088501262ae85550092069e2aa862b0aba221c1bd82db20ae0a1c2e9828900fa0bb421a84c3201e0c3c2d9855d0a4609540d38542886b032421b876685b7155416d888688572e04282438789e614121bdc019070e0dec2a342db8aba0e0c21a82db0a810dee2ae837b0c1616cc2a086010bf617d421545cd87760ecc69c41a78016069c2e648998c16174c4448431237a2fec12a8c3491130a1c208901513cd0b6e28c91390a2a17d430182db05be0cdc8dd91bc910f18ac259861c9053221c89644358aba20a464c4049888617d42fd860106fe2ac4155860b050e174c8de8049086a41ca443c9ef0ba520a607b811900a6151a2e6c6030b99151e2d9855d0a8e150c1c38828910b1abc939854691030e0c46345cd8bea0b6e16d82d90b9a49ba43acaff09be2c8a18ec629063a21d2427c5d3109e2eca141c28326162bfa438c5d3206e2eca427c5af1f112106248861c901b16cc2ae85d302b6011c53c45558fd215b4406856714e218742558b2d162218542aa481b8ace2ada164c56d059120362b3895880ff02ac03f42c98ace2d5207dc2c901f51fa62b685711111075e0eb85a48f6f11546164407880e2eca3d5c5b30a451cc67f1870984b23e2a381cea10282366a37ec01d1f191ad6023905a8cdb038490d461d8b66157427445e79fc61422274c501105a1422215c6b508f910a62528ae086ef10a424a849d12810cbe271919e86270fc490742dd89ce4262161c4e113290ae62708c668507127424a89388387138c60e41c1895622b20c7c447022a1eac23440b380d227dc0598a4b053201ac57d83090c3a2bb40c781c115ce0804498899915be049464e916c83830c24270815d0f0a2b7a0c7cad30532008c959871115be111c1618af2816701a4548806b15f627dc872893080d301a444281c3016607042488283031e21942f38c310e0e46d2141c899120907065f687cb0f921c740e0830925d6179c0ae880d06ed070652281c10402213a0e0cbed0f9618340118881234a25dc17e8c35201a2922059c6e50165063e18488a5050502ce0e18885065e2fb43e5871d1bde08843b8815d02ae0a643e487130c2e0c2415c8bf91ee610ac652819509ca3dc433680b309ae1114189850d0a1e0b7457840b38c2e008c1078acb031e469405985a9038213a438186fc8cdb40149598acc865f22140e18bed0f9640149598a3e8387070c44242bb85fa) (ReplayFast.packedGroup 6 0x4c17f8bbe83a30744107862f0f9640148e589a7256625d2107c62b0bde004c5dc8645163e2f143e591a5041e0b9c08e8b8a841f2c7c3ea87390f9640142f786450a4218ac0098bb9178a469487082e503e2083c28481af066247144b6420f87be047412b8e690a5e394a0e8c1d10bde004c29080230c5e1f2c3ea873905f6083c8d2896f1336489c4bf42fb880a3f2c34084eb016e02d405c851b08b60bec4e2849125b629320e8c5ef00262ee43178bc50aa21f2c870864512a61dac8d285d30b5e418427285010a0a12440d790fd03a11546406862f0f9625f42a8849f234a269a4bed1cb25b6269a4a9c5210c5615f22f7c56d0bdd17161be8dbf095633fc62a8509193e43bc20745958b8a1652477c5a9266117be14388ee8bdb101482285ef0bda135426d909d034a306c0ad48ef8b66210c2d9895311de140428484bd036e1a04217822491df12448f0862d0f960bcc4be89b10baa23ba517d1cb12e91e1e3c38a2e90872f840da833b10852f862828d0509ea08925edc2fd1eee33fa4a9c28712a52f5639d9002979f0df43f44bcb92b216cc145868107fe08924a9c95325f52ee62028bb2938b427460a85af24b5254e2d68bb912a525ae12b82e9023a2f7a4a9c61102be25aa3f4c4ab0fd12346272859a912b1f2c3ea90050e3a1ce4344439b91a238da102c9c5040a22541cd45df8c520c7464a811a8baf0454153852f184117560878952840b08142eb85d5195d0e6e1cd85d50bbe3a025e2d1cb133d07d608981f4977f183461a43618c020d82103c431040d2df63248b7c8f0713843c14021809a00822eec3490bb9063e271818e9773079498e4bb78c1a0aea3f4c8930fd122ce0f288b2885310a424e8499126510a6214894c9763192c3238a54974f2a543ea87390f961c748028ba7160d2eb62239084974f1a24527471981961c625c5c2571ce52e261ef8508970b0f7c2804b77822a1764875862c94f3463c8038b46947f06d451f443f81aa10fa2f3d2770bcd154653c849f004511be0ca855085f71044237850885331ccc238423785320bea0eac64d03aa08da5b3c3f11031082e0f1911c802b302c00a41d384161a4c0e992bc95631574558840696ab1924325890a960b4a2457d41f389c207ca57bc01b013d0fbe92183ee88070e442014af1978a2d6a000cdf31c660002577c19d0cf92b9e489830312010d5e1ab8c0895cb038404f48698c561f744344ae386420bc2406c4e31019267e27184e1133d059e0b3816083d707ac20649cf939a12544e74ad7836205ea56ac365056d2ad69768d3e83a307444c0472986fa10522d3c7f318f514ce02a91ae88cf429423341c798d6174a017c6b103ae00bc0e344038a1a155c3948532837b146c0de8402838f146c2d340c5818a071c1849259146929e63228649161d27a627184e116191efe27187be822f045c92a8305060e27324bbcf531b520ed47a841d79f6a3efc35880cb03ad169e92e85a08807100c2d344b998523a7a1e7c3af1de107e655a89e8830f06140c384b903f216d21e4c9771a4d0f0e56a8a79079e0f0c1e48dae95ab29e456a83c5077a370a56acdb307963d721c4c02d071129e653c8ad5077e0f046e34ad59b820f1c7b3497798de08444bb4ad38d26473495f4a9395263612568cf09028a3a622a6cd8b075636222a4c5490a96153479d45499e0615247874acb8d621a8255acab51b1a0f147894ab587960ef46c44a939e060ed47834a799ebe3d6c1e68db09487360477b83b51de528fe0db881293d327a46c749f99dc60ed477249e99e2a0f0478e49c9939236341d88d8a93930ee41e58f1691ff23fc6c7499d9b1e3c641da8f1c928743c459d8b1d09262bda47fcf15075e3c6245ccd7d1afe0ea46bd478f806a00cc00045478a8e1e3a21ac43511fd1a8635088b92036366a493c4891e7523fe6d08f43076a3ce247ec83518d645c20a8c07502a123d630d90b6917341c41d48d94915f032c861421f8dd6087a455cd7321b235c200ac015199121963fe8504802b37fc1c19281082a013c00a932b013e02e42c48fcc901b138458748078a02103425e906c861b12f418647e988fe36fc5b384bd1ee91f7625284991289019e31480668f7f138454b458f8f321eb451391ef0b1d1ec627184e116111bd62718afe8d1349ec3d8910a88a7277c22991df0c5a04543e5876b13be4a4c4f0445393be12544f042058c5e1f2c3e6879904090f4624c853886ab178423641ed99920e0c99581ed00290d3e7cf8d848697144c2d891fa857b46cc2844219924e103a0f5d2e307d1077e91288b881df19b410c401381de004c0ef88ff093a283a0efc01303d603bc91e89dd125e00a61be8a3e802703bc315801317b60af400981df01de124447b8499005223ca15ec01303be23ec0778491080e23dc30a85a90c8e3184814836509c2290a0efc01301de18ac5ed80ef0026077c252849d092200a44f641df81de004c20384a5093a12444f681df09c222b450441df901a16a432388ab20510276618889302160d947494013813a03bc20380130c56267430b88af0c5d0276077809d080e124498e81db0459027607781eb080e185c31787cb200a124431582bd0932077c04e886883bf46d445d4029870200a423b409d8c8e124431585a918c240a41b284e11126219424c89428027)))) (q (q (ReplayFast.packedGroup 6 0x2d7a008c9c1001a28a45ae85ab14f6088c59b8197002a258c3db8cf907e21c3438387470e26431c2c985bf002216bc18092a916bd065e59b800d14522c64271869712c501c64e0822305221154287922b0a6e1c7c3d78595046d00364bb864f14f6003417e80711692403c58c930f089220fc1618491114901c6006897711a601c2006ca7b05260a6c5a98977138248ac2d690ff0e0e431c00682210d66430417a815702ba0c045a4840525be13642fb860508ba300a006c97714f607345a4819705a2003420281571732180c2fa85a50ef20c043dc41cd94f613840e6429b92ee29ec305829b05fa265c59b80598fca0d941bf83831632154402c47e580563f2c0ed8b4921fe0574226870721823f9c1108b6709950a6e4bb89c114f6234c0f092690e0e431c40c8221191e43043f2815702ba2d247e5840525be0a6c26c85f708ba0c046014819938249a43838fe70a2a206400683f1169213840ae91b90995265e2709045169125de5ae8977050e27024bbc1f714f5249e7a289271d4d205e0898c89102d1e9e7c28069104d1cfe4bb87a70e7d263e01a89f29117006c5b447a787960ee47a7469b9392267219ac3350a091a660f2863d83c226f22fccbff0f25175e87b910a8a6711342738b7c862b0a4410187a7231d057e802876b0d31046e3b590051c72138c2eb40f1823603c4543815f15b214cc4f68adb046a2b7428983150b5e19345208591229e263a2c8c5ab0b2114ce2fc8adf0a66263c53c8ada8bf3057c56c8533131e290408d91670b8607dc56e453381e20a1c543411b8236263c57080f1150e057c56c8adb03c2290487f87070e221c4c3ea837d13da17e45a38ade86fb0c2431e411b94822b8408d8adf02be2b6456d8b470f9640142b38cd712ce3f640ed810b19922b2208dc0f1150e057c56c8adb0bf215d44f68d1d040622142f5911281e314cc4c780f115c20df4195888b0d3618a418e811a8d37057c56c801315be18942ba92228d330a8c2f28f808a670df456e81f714810df60788ae10b86057c56c92bf044203c45708adb22ce2b7c5208293168e1a643e589ed0e3a4bfc7de40f1948203c4182837d0cd64cfc3f9437d82be2b6456d85af0b622b7428a92bf0442494c0ed8543216215747f28ade82bf14840358ae11482057c1b0c1e5234d057e520852100d62b840788a8706c2057c56f436183ca0d845208adb21fe1c343978563218a4b5456e436194822b6c17e8655131d094e02491ce8487101c7ef41f783c2090a0ecca4325fa0f2c1d88d7c820312ac306864d06fa1a6c2848029117630d420a86050a0212f4299840d05fe037c3ec825303ee0d8408081d8930f0574808497d85c6189c176478f8f1e01da4bac4d3113614124b7c1e503c2261a4b6c1e1134125ae6cc8d9f0982356a4a9c407204d21de7df85d2907720ec6ab483d84aa123a40dc6b1203e1032406c4ab11750c7e05b80b5063d02be057928c8feb10643ca472d87521cb2007d07d20d61224213800f18811efe09a90d1003202d47cc476f833a067c76646e79c5a2cd43b786e70292350a3b7cb3514d634a239fcda50762369a36dca7d029604fc6a5438980320e22367d2c70101160e10691cd1fd502ae0668583033a02aa344c6270c7d1a0608283a08bdf20d4635867887a317dc1e845ed9c5e11e228cce6d1cd20ea473541dda3760e8a0e2c1dd0bce33fa000c001038a0ea46408ebb1902326c71e41dd8a3207722f3c601210e07da2aac651222515465798493163114be271881a8a5312ac6df85c5097a114c27e451b8c4e36f20e0c4e309c22c540e08b4289f71a3480f854089df10b4367429b86f20e1414d415b82b6174a275c11513490c8e19191fc80ff189c304807f05a9041608286da88cf043c476445b820a1d4a08fc4ef07fe047a229c0b908021a02228c4ad2001100e25588bb0a6608121adc1e706b5083e1b5820e87a31804302930086b715842014323905a36fa107c3910c3e3f247ee876f09ca1d14107867886173bac77683b511710bee7ed847685bb2c145af41df83ce0b7490481de85cf079c0ef42dd8b5a4752107c5af09f5082e1b2883c840b1a6c5cd88ba8183101406041df8d7a3da488e416b880a1552062c5ad041501c617e85ec80d315b42f7801300d201c443287fd18ca05aa034c1df179e01c42f7801323c218bc3e48f710f961c740e88a190c561484034820f0fae16bc16e82e7263a031424c844d10ee14a42708204818b03141ad8a6485cf284c515850d0e7d0b768eb80c50645083e8f0862f0faa1ce43e5871d200a17bc107852505ba489c59583d114dd0b7667c891c841f0b9c4f141dfa3c217bc009807103a2286431787cb0faa401438e8739041e077c8e2862f0f923dc42f782fb174e273416e8a0685f70bec24a89cf112a284a17dc99716ed077e31787c90f9617bc3df81df0d920bec229931d0a5e14a4185420f8bde083c8e282e685f72a6c4ef850d230d0b9e50e868913a1083e54b92b313c507462d984050bda0964208407183a217bc009862b0a4201c4228837d09560af462a407183a217bc00985c3265201c43fa8c950c9e18ac8e582e52376416c114820f08ce047412b896b056243447358e751cba001c2a988e8841f416c8dd85090a02179c29385f5187907460e886110c2e28ba0e8c1d10bde) (ReplayFast.packedGroup 6 0xf2c3b286a50dee034421d841d08323c2c7828e7d012a3af40b7825d1d9503a612d8f09007a3c1c0748d8501b20f2c25d876321a63a8c4b08ed681d30154001807d87ae01f2012c35304b63c2401e800301d203dc07c8e991d7a06340128e13064e0de409486c10dee12ec0418d8489773c1c12d8f0901b20f2c247432787ae0f54193402581ee3a6407c8ebd031a022402f802506a6096c784803d000612ec1d383d71b0a3c1c06887650d3a05bc83e8ecb18263c2c0cf84331d1a0334787825f147912ee07b8e9901f23af40c680e904b63c2401e837902523ec4351816f1d9642d46c2876507963c1a12dc25b023a12ac23a928e84b7000c3d18d85007a321c78184bb1e0e2a4c20d80d907d63c0421d876321a60e7c3b28ea31c263b5c83f853f04b61f3c2be44bb895604721f5c03d07d5123e205833288bb0f5c3f54413954e158c552440181ee47d21c9cd85007a0e4a1f5d3110d4a1bdc3ca439f9b0a00f486983938eca0c9c709438fa55a36121bdc57522ce01ec83d84ec86f3120c3f38f0a80671fd40194355883a27ca17ac481090a3c2c8b28e9885a31e8c6c2422b80061e8a01ec03d1e0d046608e811901fa11da01ec00304563b2c01e82f5037100f601e813705a23c0c1158ecb03363a640cf8f0b091236145498ad1027a397408e84ab01e10bd601e822b1d96000c6428c87036a0bd46c2835521de3eac72e8019027a04cc74c4355990e3214001822b1d9606d40ff42f583fe4292168c03d026e3614168928f007a08ac76582f51cba43bc0268d8505a20d545c18bdb1f290d5601e8d8515a20f64193c961091d0bd66c282d11e020f0406c822b1d9604f474c915d173200b475e885525c627bc7858f051e1e1304626921922290b4601e822b1d96000c6428c8705a239740a58f0907a6407a168d0ef03fe066c1f58ad0807b0bd41688e99007a3c046c28ad1027a0fac72e42f5807a3c04001804a85a308ac765915b1cba384c5cc80ce856b03dc193403d800600f41d383c10102361201ece1306ca4a441158ecb04ba035415a82390fde00f215ac22b1d9645e41a08c85190e197a152c6c302a9097620f841d1e1e1dcc785422b800608ac6c2825d1d3204ec3d18e5c84bb2e6412e829b9d7a05b472e4275826e384a133c003010109761158d8500061d72128c119009a05bc709422b80da06bc1c9822b1c262e6412e422b80da06bc0a38e5d16de0e4a06ec1751d95033e0b98ebc816305b475e4033a5c63c12001c2d1016202e414d80b70006171c76540038006361401982511e120a6c13a812d0d4a1bdc13a8f07019e02d40ba843b1cba10641524003853609d478380cf016a03740718e131d9608ac780817502de397475e826700063c1425a841917aa3132115c2b504563c0a15acf0701c63b2c1288f0905360ab43b083fb01ba384c0718ecb02ea397405a82b502de12d40018ebc84a3039407082f51e060a6c12884ff1d9509467098d851e0e106c12842b5816a05d43c882b485eb0b4413a8f07019e039c0728d8505ea4b8c199d2d71e090bd6765876321a60bd41114303a07e3a62128c275019e0e3c03681af04ea02d4869825085370b44785829b01ce3b2c1118f07083a09d40678ac505eb01b413a80b50eca1adc1c942d181c2384a13acf0701720e9c13a8f09077a0ec478087bd1e050ad672e82a584ce3c1213ac27501720a945da8f00854b3c1c1e0829b81ca361213ac0e51525099e0b78ebd01f2337a130ce7d1d7909463b28393028e094212ec16f1d79094635b8e5c846f2e6474c422382ea39720d1cbf717ea197a0cbd01d177a117a0c8c7351a81061e0f091a681a704540878924814f486c3aa8f8a80c3001466c403b88021042002c5fb000a0dec2a1854106fe49cc328864f233201e40699077098500160c380050a7e0942002c64f030e09d432885fb047215141bc8b9702d216e42f58061049e161c069803b1502001433286910322029a0c3c5fb0cb6193411c819704ba15142058b97247201e406985ff0cc616e415a81870602240c2e881bf097621842da858b04ca017c1cf41978a7e0cca0c3c1870b6d01c62c4840c80cb004c5618a2d060629fa008c449022a1eea006c011001a2b04032847112c501964e081e10e66401411b82a680230044180800d158229ec181830514522d7c3fe912e8023004458c84e300c9004653d80110b5e01c43838237221501c67b890c72562055c0ae8b4919c2115496e84e50cde2d7a032cb3714f6330c4b1401194f600340088ac116be0c140068ac103de258a008c28114f6003456088d30022148c18e84f7145219fc33c81a30bee135c5a4815d046e1f7a008c0c909ea0982006c28713820034514829100222d4c2d6922b00ca2d74323819700ca2d740088b53138216b40068a29166e088c5a4807114f5088e28786470b5a188c226875b0a221ebc0e6c55d109d019653d801116a648ac0068a29052207340328b4902ba08dc8dc8222846f043c4b1422389c20a94383870f1fce1b5c265817f04ce0fc404b8412839b29ec325801116a648ac4e085ad001a28a4148819796324c3c2718b6a80b31d2c1aa401194f600445a4819716ba2cdc2708058832f00445a4800d1452270453d815d046e464438f40118022019653d800d14522cdc4b18cf90e0e1c4c2df830900ca)) (q (ReplayFast.packedGroup 6 0x62c04688cb0252384c0418f01008a023c02f87c11e1e09943638efc80bf01140948e131e06017c7cf8a9280bf003c02f8f04811f3c1c06d800f1e0a1d8c7ce4083808a04a47098f07001e3c1401e80d1069d01160198f0701b6003c78284230042397401e83a7008a3c0c0418f0100820d24068843b1b0a1d8c1ed874125823c22041c0451e0604a41938e12808b0e9c0078f05069a00cc78380db084610ec3b18045213e215a02fd09f04660116019802101a900ce0078f050066106478340339e1600cc78784370042397400181291c26023c0b68ebd034a09cc0664033816200cc785805f008a3c1a02fc0831dfe09ac0c480331e12003c782808d0042397402f8d8500ba00d406b90790259017e02f8f0101063bfc1358f0b08ba3c0c0318f07001e3c1404680db1d661bdc247405f81063bfc135818900663c240078f05011a008472e846501263614051805f1d3205d470980cf001e3c141a480211cba01041b7873d0e760fdc25a816d207e3af2051c00f1e0a02340198f0901063bfc0c4826b012636140108e5d014603f4067c3a71f3d028e0198f0901063bfc05180db1e0d028e0078f05011a0624135834900423974232804121421d041b7409380ba0f1406b907901d1020e0198f090042397401e8f070106263c6c240838252384c0198f091e0e036c78580211cba01140418f0301263c040e792c2812700cc7848f0700063c2c0948e13011e09dc787804501b6020c781800f1e0a0d340518f0d07c6024a051c0a3187d024e09480928147427c05140838006023c13b8f0f0356003c78284330a563bf42ee8f0106a60f5c7da40459e120e9c1de83b11e021fac78140339e1600cc022808302522a4c049cf9f1c25020e7858f0700663c0c01e80211cba020c6c2803501ae01dc35286f7001e3c14210843c8107024c0228003010502c601080fd1cb901160228093801e1032022c3a7001e3c140198f03069a108403180211cba00f400183e107be3c1c6c28f0d01b600d403b85b3073e1a7483583970a9209dc77f81891a1e3bf404981a50161003e0108e5d008a3b2c07e80cf008a3b2c78380dd1e0203fc75e8089030a05bc07c800f012a000c12f80cd03563bfc13582631e1e16741278af7046106562ce843882df0ea420d8063241503fe11780f99e0e037478083a90836011476580db00423974785843b02da1d8c75e909f01f20fca007cf0701ba3c041d4841b008a3b2c06d80211cba00f421783ff1e1610ec0b6875f1d7a003c18140d581f20a6a022cf07008a033e9718f02808b00f406e8f01008a361498886a50dee036406e872d1e01011613a80211cba033c02280a11d3213fc785819500423974075805f010e0374780803d00063c1c06a80ff083a3c0c21686b110720e9c1ed83d904be41e41c940ff8752106c62084890d8245644ea40dd808a008472e803d0816384c0b78f031e0e03540ba81731d963af43568d8515261e3c34e80a11d32003c27f8f0a814303fc8ae40458066037470980451e163c240108e5d1e0612042058f071e020fcc98a92c2808b01140508ebd004239740018c85190e05b4765819f03fd011606e8e1308163c040018f07013e008472e8f0908ca01041de803d008a013c6c28ed726221a7c37081e506e502860508236839f1d04051c7630559028606e8e131e0e3c2420e80211cba102c780804108ca0ef4050843b0ec6427c3a0875706de3c0c1a2842d045102867838f0901ba384c1f881cf08163c041de80211cba0104852841d02ae00f405180a101b6088c12789611d323bf476b8483037e11bc227878281bb008472e80dd0456073c785819f04b63af4269904284b700840b98e5c845708ac8d8825180063232115c267074e3c0c0108e5d1e0e03540b98ebd04463a6401e822b046f3c2c117c4d3172108ae20d800f2005088e9628500839f3c240108e5d1b0a00d401e83551e0d05be1e986b08253008411140fd82ea384a07cc489046d00ce0018033191a00cc80f8f071b0a03640108e5d006a00f41d380770d4a1bdc22084170f8901f61ed8080806701f47808f07007a00cc1ed928e81a34c4488f87f480fb3c04783803d00664a3c1ee861d1e1900ce6c293110d4a1bdc019402184b6008474c8025a2b61422010cf0704563614010807d1e06009478083eb083e3a347874021804a3c0412d8f09000600841d383c5071d008607c8ebd004209447654021804a3c0412d8003190a321c07e8f0b033e3c1c5e88d8501a20fac709841f20fe3c3c3ec809323ea0bec01040fd81f23af412d8f09007a000c2418c130d823ec437d86a3094e1184168803d0eca47d470940f9804a096c07c81cf1126047207cc0f904b6141a07cc02504b6134423b811c81d300e4096407d804a3c0412d8f09007a0eac03e846108ee03f40748e99090a4b9c3be906b20fa003c119835f1e16098478240e980fa009412d847701fa118478083471e120eac01e822f22c23c2a03ec07d1c2603a42008e9881d3000c12d8f09004a3c041d5838b090a03c43d183e880fb46c4012cf07004a3c0c12d8f09007a000c1d880e90ec6434c03e8f050816384c3b282d081d30094781825b1e120ec420d822b1b0a036421d407d84b63c241d8909f05ea08ca012c0550006009403e8d84804b3c1c0748e13004a034601e825b1e12) (q (ReplayFast.packedGroup 6 0x14d432b85e104d211b2114c90706d6138c0c94215823a01ec17e8d1f03ca15bc3c087cf09861634170871b2136156c3a74193822a01660f282a7024e0164387407b82ea08ac0c988e10b5a08a448b852100d624cc10a892f004608bc2ae906f00f623cc8b687070e22431c32c89050ee206b42708157111e2492117c19311c216b40f38215125e008c1758905058206b42708365124a0adc494422b83262384290806b126624c42b691ce832714840358933032624c43cb8904832708a448b82fd042a4b54497417782ee064a114c1e50a4201ac49991a712090856114821500d624cc2d8892c842b08a42d79167042908a6005806b016624cc1148917120a2e7c0784229850e002c059850f11c2164448242238b52254a10ac931042a24cc10fc00b00d508562bf800b016616a428781e50485084e3cc81e52121083e249820e83db17d468541eb8aea145418741d58a12073e13c887d0b8d071600790fe837f04f495b41b5870207120d5c00910f106962bc887081a3184c06841999bfe07b20c5c6490b75061608a844902ba0b0c8f28c4883073dbc0784175801602ca0b7c049163d02ce522851702de02cc0ba90ff0e0e1c4c1498183200212442288acd031e03c20c1c51713e20df4575417583c20a1c4c940b38a2e2bb4059804912ce043c495416f95160c140f7892a825b0834001412ba30a2fba094c9f91aed041e74583c11cf503fe46e90fe81fb39b431c8e8881f3043c85740ef83ca0bcc10f406787663922004d2990012334c03385271739019e00485c900cd00260778009033a0c7c0dc400981ce13c433e867f0bee09cc26a843119a613c441c8009231503be66984f101d64a640da8815036e4a8406640eb8192047a074c1e512b903765fc890c81b70e0455840d58922035206cc477023218047c740d5910208b41c1853d08fe3e3c08c40cfa2de15ec058c97d0c81025620a813703d50046311801080cb4cfc32c4061a27a0ba2027c0d304d20e44983403b802601943bc8a7e8017002c01d85050a12013c432929900c215d42bb8ba10dba3e9a030c00b009e4a6468285050b6600ec077404f8016141401d804f0aea13b48b3404f8016141401d860b009e0184822865f0bf600142a2810717650186005804f012a018407082ab20fe3324058409584b2018602782ab082a0e0c00580b0809f002c28285b30076013c4b08411243610bc1c38061044a0bfa027c00b0a0a00ec305904512c2486a005c60b0016025429f84150f6a197c002804e812b02542e9914909fe002c30580611fc610ac4b080cf0829018612a8060812b002c3058501105a025491c8b810cbe095405e40cfa0be01e421890628017002c85885fb0aea1bb42fa84ff0c1610ac911800b0aea1bb407384ff0c1642c42fd842b2292459c01d80ce8147028c01a40d18c32187c59f400ba296002a067c87d03720c742e7400b819e039c00585d30aee21f413c81b922f220e40cf80d501a20bc467084b281ab182c00580e70ba615dc04084c30cbd034601d87088017296c2e88543019e17d42e8803b06c62e1c005819f042a0bba067c0cf01ce012c1a084c319b1033e1a085450bf6336201dc60b186a145401d933501a900ee01d864f0c162e0428a92771fc500ee28a860b186a00ec12c896101c215141c2809e8077145493b860b265a193c01d80cf019a341406a828d16c6034206ac60b186a145444c824d0ba2168a068c5050a2a10541c184430a120dec25940cf882210142828509082a0e0c28a84430642170c8b384b2816312cc284404f8a7e10540278ae48147000c050c2111065024e0f281e1137d024634c8c68801f0794007408f89c62dda041c4ab115a14a203ec3bf1a65017e1f8911680bb101c630404589621872020c203000500fe8dd905b073900f62738aae806b3aac6d140338f9640146ab402187aa407a007c1e111cd000e01e80031b0a00cc1d380211cba00d478380d900ee1a9437b800f066500ce783800f1e0a00cc78080031b0a00f40684033a03e00ca001c03304a2000c7848f070066003c78280211cba00f4780804106920ef4232836f0e7a1d0c39d86e3042615fc01f83dd1e1a101c254403f801e320a001c033000601f2019c04500663b2c01f819b190a321c86883d1004211e478480331d96066c0078e5d000606e48688b9920023af426d882724660574251404580663b2c01f800f1e0a008472e803d22ba028400c810309fe3af478584dd1f36130454989290956236a01fcf0300663b2c74c803f0912121478584ff1e1100fe0228e99001e3c14781805f046600fc35d83fb0f2212d402e8f0b09823af40198ecb03320e9c2b9901680bb3c0c0078f051d32017c11980331d9613fc78383b11e1100fe0078f051e063a6402f8233074e0d34210804500423974075806300663b2c046803d000649d40958c4106be4c4c0c182a91e163af477f83f51dae00fc02e83f90eb21a1c0df8efd0d722f0c27c904280bb000c0488277001e32142bf805c80bf008472e80eb001e3c141a68421007a000c64287490e9a0fec7d883f9025631041af93130afe0aa47858ebd1dfe024413b805d9bee13445e1867503a901166c28a930042397401a800f1e0a3c0c210803d1e0e036459340338252384c022803300ba0d3a019c0331e0e036c0078f050846) (ReplayFast.packedGroup 6 0x40040788245002a23dc3108203000206f407180d501e6407c0fc40d5a002005447b82450c42080c00081bd01c603c406a82331efa08b2071c8f70b06038c4a640d5802a400447b800119e61c343a2872f048a080c078856906ca14744a280d50b062b4c4a6834b1291035693980f102ca035469683b91cc1035606a811c82cb39941c1811c80030914800801511ee080c078810b022a24d400081650742407c7e04165a00223dc078869b0b0608344a6873f01c70c240604001a4e63e7c04080f308f602d40718165000100560878014845b398c73283bd1cbd005636780f100ea09148008015023a34ec25089fb0c42080c0de8d2d0b06491c1848a4e802b03c412285692002097c00a897103c20a9c005870d2302282a00ad0010f02283c11682a70e1a1cbc8628015141508b680081db03ca08b4505425f81e201d41228569040633e4386825d8dde0872122d001141a03c44a38075048a33e4386872f021e1a0412d825d04be11dc2fe91130579097e4a3810f06ca0e0c596878b0ade079468085b9222626aa12ec47f1a76163469a836507060edc8898b2d1a2226aa12dd2731efa11fa122c94719f21c3c362810f01e22c04250824502a901760f2805c84a30abc80f83c2849b3e6400e8828846723fc2a683c507723c42111c63f0be618245c0850883ff043c991416f9aa637142448db8815f0bf443e8105015e12b425e865b0c1a039c0ff4105820a3ed2057c00b05fa09e42be8ea905da1dec21a80b3107a322c0f28ee6814f149c41b409585fa09e443e889b012a32cc2e38ce0813b25f4700409585fa09640534071801607c202ec1e1135100a602e80290499017602e89dd013a00a601480ae80bb16a432380af012a0174248840721c23eb481483650c1e11dc22b80710fd210a2038d29d00e102be04a805d080e48cc91e864900160a0c2d48328812b12440578407012a00240b74095892218ac372800906ee088c141837f0129088e323805d044505be2488455112622b497c8365013a10a481a87dc815f48f44ee88ad013b01ec24e80f080bb4ccc02e8491013a02bc2708015164502be27189a2813b01742488499013a005401480b2813b002c3d8405d892218ac004823300ba250c4499241013a02bc24c8383165d02be1c180b2813b01a4248862b046601744a1889306ca30c40858657080e18440b787cb0f3214c42f18e8080bb08cc2488251013a184402e83651126109204ec0090922101c315809d015d0946119824d801621a2119c491115a08cc24a80090cae09340059331162d09361199333092a0934128800b1621094632b84910b62144c280828309ca09ec1f89048849b002c58942338012195c2488407115a002c37a8069046618440b787cb0f5a0934231805d06ca10341f89157160109362718b028467138c583420f88aa30e420584da81bf037c10785050ce2174c107850509ea037c33886291a0a4344284862505d217d45c483d907ca16cc68e8865082a1cac112800303e2450c93b800f002620cc006420f81be189431482e90bd2203432682330cbe34741078003049a2e1420a87b50f4e34bc1088e52849b16cc27b84f5044a2e1a119c0df0bd20024326865f23ce3ca48a483410e61037e94e85b3046608dc004822f049e093428280df1f15093e79483df1801093611b85b3045e0024336423789ee2bbc68242338a12140425e84f50b66039c117c813019a09c433d420f826e038c025c04b0829077e1b58816837b0a443d48cf282d7143406240d98b5a0d6a060c2310182036433b88f1121e12c4101800b0af62434143850111be0fbc0368d3c81b308c406780c18016030448880d902d6241c03d8233121a138c159416b846208cc256889310a60d941c1810b121a34040b540d9818224440e789150c8a08cc118820f03be12b40de80158706036400a41df8182083c488807b0466241c1598236837b24342d481df02d5030611b807b039e24543228233046205ac0f380c10b5a0b9c7d7810b06ca0dac48384ad08fd0306060816b842a08c2060c521047206f40b5846109be0304485416b8462241c0b5820f89c2242a0b5c4ad02d5075625681d52385073e1188625001645bc486807b041e241c25685ef03ca08bc0e781f0841f08c4312916f00f6002c48680091216137c487820f121108ce119890d046209340d2807a849b15a448742338ac6243a118c00b121a08c448888ef122508c6486824f049a1f247b887cb0f32242411989151226243c6a088df03a2242c8eb85af0fae2f3c118424f922601240058069121909361198915163e244a121c0490c5d08ce119823780162432119c913121208cc30a8009121608dc248849900f601a4024862f0a021f2c272871709c20c4c8e0423780d2185431887cb0012242c5aa80492396237c27086c90b52177c4884233921208c630a8907094618c43e5876b0a5d08ae28691c503ca158c67e419183220cb208cc11908fd085603d8215045623a40f288e50a4207c4304823103ba03cc41a85b9085508c61c8822f0c723b8a117c6cf03b108ae03d821511ca23a40e38561072208a629081e503e23bd210ac215039f12b42d985090a020a1c0e7421580f608542b781e504520a4c3a7822b127a24641f681d11282261c49b422b83ca43fc387874b0e1a1cbc1b582c10a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x79487f8a6e82fb05f45a281e512ae062c4db817d168a2d2c2b488c523a61c34397851d218a0dac5a78b0f0c9e444c0ea418b82fa2d145a58d410f421c449348a6e82fb255c03a83a70aea22145a58569074e2cac27d908282bf044c0af412392ae126c595411183ca231409181110cae088c4ab924b24422ba2091cb512666467c4ab411183ca2cac0fa895681db07945ab40e9969a29fc4488b3a8143360c77c83b51de902560048b5a811700fc491800b12ba022c06090ff0e1a1cbc046828711d902366a0800c8117002c074408781363e2a01fc03f12aa19240438965001625742d484e10d7a1964392850f011619244a580c1031611343ad815d12d2240495887fd0b35022e045800b12b9022e043896511da16ac01f89550c92143c27086bf22461d1c0e640898ac644fa043c08712d2170c04480c1052600fc4aa815d1ffa0bda044c3011f7a2b9a043c0c1007e2554182815d09c21e144a5408585d6422c085880d0ef500fe01f800912d100fe118830505263014476933f0fe60cac1768651007e252c30d8ff709ca07448078043812a141201fc93f023a133c0e8800b12ca16a44ae402b80561f2c091402b82fa1c7437f8043010e022c73b802b10421bcc0ca8515022230ba015c17d0e3a010c01f81db010a06541c1802a810b05f40f2803f8e3a39dc01f84610e2e40143cc80430112023415382a122d2042c2f185e50bb620c40768049032a14d47bd83650cae0adc265884c8087066401f8407010a010c5ee408581421f2c04240a18e3a0282021c7af0f9a010a0ccc00b010a1f2c38e8194824700fc5a3812282fb1c740be86d30431065673b885082fb39dc425411190421c5c80286ff01120234043808b03b6091c15086570b56179442c84cb1832101442640ed8332212a050ce7710b1021601f8407008700a4319403f807e083404288230016010c43981230fe21c146a04043807e08340218867010a208c0de85ab0b5a21ec0f588728087083401f88010112021c271811102fe1b543b68d1310d500fe01f80850ff600fc042800b1056022404381b1021e44cc0bc403f83c200fc043808b048202840d880430ffd02861d28737066100fe0f0800b010a07c40de808d010e022c091803f1c1238346478e07032a38442a9854b1c16383c2bd86b0807f02140f881bd0c4e0834046808b01da028401f8ede8143021485280a081db45bc0de40a1810e022c20586b101422014059810f0dd1010e1488087011607840214085810a03b40be84e109c6227a0bec1bd01da12b428084e5010a05f4270884c82fb06f4044808d1cee07e4391810b0ea216f422284cd02f903b60de8085011202340e584ad0a021394076878d099221340fc817d821e2042076c0ed041a1b64392822d1cee0224043817d0362073a0e5c089011a078c3688fe7218e072c0428e771099078e0f1820d0112021c3c9886683c70224043817d043206c440441cb978e132c226889c81db03b41068883010a230c044808d010e22d422687830362207a076c00b010a0834044808b039621b445b884d05f203b438f41cb841a022404681e3039621ac39187511865078e2708089010e022c0f1878d0db21c940be82f9036203020f1c1bd011202345e38c33099213948e1889c810b00240f1808510bd078e0de81e310a6042c0fc41e3801202140448087115217e473b408583a20834044808b010a216443d82f90e3e3f5c0058d57119102160f18645037a08340428089010e39dc00588510b521c9c0ea884a83c7023404581e28397083411641bd801623340de81cb114e18341068c3505fe08140e888bc840b083443f8089010e1384102878d0db205f40d8881c840b1384044808d040900fe070803e845b39dc4224223896215ec274420d841a088c1068001095a202408781f91095088e000849109c6086436a8fd70eda045475c42198112021c3c9420d84320832102c2050995086610c81bd91ae2f743d987250379086610c882f010e022c42e8e770e420e94379820c84332edc0e588a6841b002c4664205889a22c20fccc271ced078e39087470b2e048a0e5c089010e1e4c36890c7037b39dc42e4017802e27d20dbd10b0181028618588b907820f3a01ac0a1006903162868563018906967c281e304ad05965ef8be30cbd04d61ee80f280f301d424d8d3a8003182400085551f76444c11185010a1212f427e8339085e01e2000d001044600040d28609026a002c0de90a9242e139419f81b7186a17140e5816525c6215400e8375108d059608e912d1c3e15740b241bd837a40041118001034a1824284833f1d5207b432f41cb83ca003c0e58ccb12d906f635885010a1210cc3f381b70f7a08620d2c31125d2140a09ac001200207c45de81a5026a206c35781bd03db1a2c2da84850c8506f6111884919b105967c281ff21361c6a071c6b1081d03564098fea809b158c1fe400180020354026828703e10136000804d0af60394126404da002088c000804d02ca0d0c0de867301c506f661d885b079105968e68ff8809b000480080d51a3a013206ac57903da18ea026c961026e000406a80e31176013410240e38446400408e80e311ee251c4a289350406079408a8e5081c70d0c37340d58446400430490d5026a434400c802d016a032404f868313cd00562eb80c08003) (ReplayFast.packedGroup 6 0x193c06282471462002c05980c5043e07942b190ff0e1a1cbc28e836502d607444034247a22603e20eac1d50656031410f850103a22b8a0eac00b0166158c0f2816b81f212b408e80d303a9048609082550189048632787cf01f103160058245016605ac01180c50ac6143419580f903ca07c4090807b021e1c0472d8e53024e18e41b2830d082905ae12380f9000212b400580f90002091401180b303e207942b1816b131a04841268639022a394a126c1151cb5091e122802312fe002c06280b2848b195c00580b3048a02240f287a10e222c941534245801602cc14982438cae02240f2906882ef05dc2e0409d813a0dc2120c0f90a362b3a114c10f211503e6114800b01f108ce06c85d281f302cc07c807a811b0a4404691d884571f5c2d7933f0b4d08a60058229133202cc0f38a4b21fe0236386872f011908a6525821f15f6002c059828706c22a420f1cab50b9a078a10cc63918d641620edc011010e2c540048b09043202c40008491127204747c28aff089a08a44b681f103b6394c17089fe84531934889421980122c2449c8f850362288452941d59ca618e472d41c380162bfa095c7cb200a3f62043c0090202004404381c3009207643e587d50e72002c0ea80b10256086446a8bb10d9108664cf91cb0f6107560e181d50092023a0e1c0110c5608b42d9808708a6029e2e185d3046e08bc0538509049e0362043c5b303860c6c008929d0bbe0c7400480870199070e008822d0b861ff433c40118016004411580090c5201a40e18875233e25120e1c22b038600460058625001a004411586290bea17a410c85c3257a168434983f125c64a7c2e9933501b2325442185c3001219841d3803f05ca1a640f88ee301160ba4089849700060e342a984e51cea216c49342198c4a00248d1800d0c52284410c8b3080231894314822d001a002c114800923ba468c115860f0cc227a408a80110f761e1c4ec85a9194500465118b3100222d0a116c101002508ae00580090c4a18a4115800d2346281410c8b14845718a403482830c52040403489ff0162183c31883510f961c7429c8a52845314342898b568433200c329822a841b07942b191208397072c2a342058c924b4a06fc0df080604720fcccf913a507ae87f909313a5078e73f8d35079a3a120efc61f1759062e0c581f903be078c00641df928e07ac59c8a5f03be1f1c55341eb83d606f600481bc83f307e459c81eb001201a40de800c83f328340ef8aa721ca251a0f5c00b165a26ac0f381eb03e207e4077820501e201d44a3420583be15ec77391ed05c507e60058b2d03be2a9c2b780f1128e0a640f5800b165a40148e291ed141907ae0058b2d1356166400641df83be07aa0facdf5043507ae0058b2d001a01a40f1c1d90f9640140f290ff14bd077e0ca80f100162cb40008491095a251c58081b583ca077a0cac4b10001062e0058b2c817b079c05e40b180162a640f280b1153e062c4ef81d90f961e640058a991536157c0f190c5153a177c55087971465062e0588a9f00162a644598a9a81632464058857b150a01d40058a991536158c54a92490722206c0c581b5032902c60058a9903ca07ac058916e83d72a5448c800b15322a6c2b18a85038e01d41c88ef50d5e36ea0f1c00b153226040f38a9b1a821e84388880f054d00ce01981d883b70a44679846b0e0e139438986670cf907160e28230800b00148a741d983b20124851824283b3012431981d58c524a742488029192a2fbc2938508805700ac342418380561a1a07cc1e501f21f2c0c141cf97f61dea0e6c26f05a90366005857c807b00f455e40bd8b5a0baa05dc521037a07c40f28661017606f405e905b237600fc2b7862501b2073411780e50251073631281cd0c7208bc07281d8839b0e9c0e6822881b3198401f83a711f9035630f80d8817706f4330803f074e189429081f103ca15bc06a80bb016a032418c88251fd620d41d385d11dea073677c8d1f076a360a06ac625253a0a2c18b85b301a9072e31c86a0837b189494e88650ffa0fb404385b30ede4abc06641b58c721b3a0ccc00118b106566dc86391b75062e68f8d9682fb12840ef40db895a0002035c2a70cae0654386403f8186036c005806b007e303c5a18c95181e210c006817d0bbe26d432a8a6c82fb074c0be403f8186036c005806b007e15ec5a181e5169a16a400680890f421c4487f8a6c807f030c06d800b00d6062c5a1803f09560b6a01fcb4d23ba479c58691a313d2003459485a9117e200c0448a1b0f3e0c743a58225199a00fc55941958e5e02220c5c62525a105f600682e50082286a088cb2914da2c34661808a81b7036c080c5b31085036e005806b01b616cc08040db822205f45338a690c26079406d417d852604440be812303ca0a14585417d9612048e08a89d682231574794840681b718bc3e5900521fe065452840c381862d440918ae90ce62c3c088800b1689030e06189b701b616645a240db81b6043c4ab40db81b605f415387110faa062a0bec12315d20dfc55840db818607844db40c382fa01240918ae900d22d1455880db06ca2c3c0618b2a82fb05f4587808f092a2caa0cac115054e04bc85d417d82fa2d140918ae9118a06d20c5d1ad0c5d05f60918ae902222f3c5874123824605f45a885710c661f2c802800b168a)) (q (ReplayFast.packedGroup 6 0x8240b78b2280a70e9c036804b04b6001417180751b39011e24d800500da02742ae83a70096096c087807503161a04023811900a6002c59181e5059e0eac6be40478aba043c1b282cf008d01ee036800500f6023424d8aa2811b222c002886f00960e9c04e825b00ea023423b811900a636040f281e1155e179c4c2408d9116001485c83831b020794557407b80da043c02583a7000a2a8c12d807880db0474087804b074e0014005807500ce12840588b09036202ec0618e3114a1019e3678d3a8097001424884ad009606c405881b500b7002c557404b80ea00dc00284ad023a043c02586370c7212441d381550d864014151828f00b61634694887d04fa078a02dc3a71d5203cc72780671c95012e1d38e4310fa012c69786ad1f66016c28c404b874e01b463687bd20b10016143807b000a012c08080c3001602340ec87cb200a094c9348a668123043c866408d93661e5c4bc407b809619dc0118001095a124483782e1001601ec4a780c10a3e24da03dc11d00ea043c6978135172e1462002c07b000a2d0c5368293117e02345db8b4d0fb615742b78323004501ee536807b00162d0a03dc00d0caa26d203bc1e71745012e03b807b009602364f4811080f701dc0058069142a2c242718291022a43b4420812280ef01dc0058069142a01ec292810f129d01ee46380230aca2d0203bc00b00962d0c143804b136a023450d404b800212b40ca80230922012c5048afd0522002c3b3836b1645012e00081950922012c03b88f90522002c0c7894f03ce085203bc04b00020654011849100ee002c0da8a14809700042568195004612444fe893711b6012a03bc4e30d2d0186005894e809733e4092870f0d8a0542023c00b164500c6154803100d22a24154803100d22a9480480b10026185c38887d5008e3ca42ae92ab123d011e5e786310932008a018c2a90026011c7948047010e0aa4009862b00621494085857d006e4a7c79487290bda180493b8d20808f0aa4034804700c21f2c802804a80c3185c164862e809733e44af4047860e185c34a855d0ba616bc1838617207100e61de8022806f00dc03080390c161824306804703e2012c5ba8699247612cc5c64037807200dc358807b240100de03080390046182c03b8ceb079a33d402385d103e233dc6388091083e00dc21f40778072008c304860d076a02b2030c60b047207c411c806100ee00e460640918072008c0488bc1076a48045dd40918072027c0488039004618243068ceb015b0ee42598d02813f00e401186090c1a0ed41e5809f096633ba04fc03901231ac403dc359081901de01c802300ee341c5e48f9f263e2e4c1ac80b280ef00e4011860b0c12073c2038699175631dc7cf921e80c301dc11c806104da092c0488039004631a465f849f262d01de01c932080c300e404b91b124020184011927300ee0ed4653823b18ed01de5bd823b16e90186638823b194100e62d985e90be200e403080c706860cec06282d705b209bc056813280c3039c35a81b8807303c401c807b0c1a04742f485f10c12018403b82ed066e0b7c5cc809f00962dc40b68b6c813f2d94072901913222fc203dc60d023a18240308077058e01ec045882717a62d945e680e52032050c5f8407b80c207ec2ae81d904ba1f4203bcb7f0097039409b804a80c3182417480c48073183408e80f10aba182c304803903f6018403b87a71f0a079407c40778c12022c0fd860b0cba18340b282e901f20794141808f12710186306811d0cba18240308bd302ca050417482c71799018630586090c1a1e9c09e814700f6311201cc60d023a03c41d3865d0c1201840458b89013e2f4c0b28be901ae00e403b82ed0d460cac19b86df036606245f2409f8c1a021c30586090f4e3e144318253008e095a030c06d0c1a047404f85e90be21824395806105d9027e0788505171218240d4916101a6006417680470516027c20a40d3988a19745bf80d3028e1adc0b240f18c1203c48a5817502d503c60d0816b024203c4662815b080d03c60d0816b0c120e9c17682e9066e01240ec8c5d0f961f4480286ef0346305c0df80f1036d068e30482e90c160b1c0998c93003234dc7e38c7d04222e4a0d0c60d02d618241d3865d0d6a031c0ba82e9066e01240ec8c5d0fa21bbc08e81a3037e06840b68c36837f182417482a90bd217c460b82df037e07ec10e4175998a012406240c78192031c2f485f106860cec16682d9018905ae304860b0c1a011c0f88699023a209c5eb41218516039c07280b50c12182c30682ed0f123314090808b010e01242b6821711f6257c3f0891e824318241768c450f12051c06986b714b1034e0698c0681f3022c89481d881e319740a0813b1726446c0d140918c1618240f88090818b182c32e86090c1a047406240d396fe050462240c58f4e0592059c3c119c901ee1638bfc8047048414980f9018a000403d80f1095a02cc01180d322161c1c38787130e9605ac0ba82e11a2609020bac0f901e201ec2568d1313d505ae30d83091fdd04860118a46818b008c54680b30046291c18281ef00f502ce011821f15e9008e01182870189008e01186190242091400580b30ac605ac00580b303ca44ac5478ff5149105ae00580b3004604842d8928b06c22922011c175043e048457c824500460832090c12103aa) (q (ReplayFast.packedGroup 6 0x1f247b887cb0e2e018403480c5018626540ae80b3007a4cf2062c0690e2e13841028a5d09ce47042c091d6813722545294061845a18a4080831d253a002403085b31f160bfc04d822e818722540ec40ad8b86100c3eb409589c20012034c1e500d207643e590050c5643fc857810f0461023626a800481073384002407d8926008a02bc083162a0454271807d00ad020e0468abb012a00141008082812b29d4045810f00fa0a4c04a8b5b0c8a13847f8408383e218f453a808b021e442c7eb807d012a2d6c32286bd0382008c04180751a3e34aa046c08d012b022c0878095157606c4004807d000a07cc53a40a18022061204ac095046a288c14389bd0c7a07c4598829123b21c1c38985c30c4600340e982031fda0c546318edd06022fbc2fa85a125c63b64243854f230d02561438b5714ea07dc4de408d865629d457881ef12b9020e045840300463df403a80830c7a07c4046800508aa4cbc0828b310936360420488b8811b12d453a90f302ba3562041c4031efa020c45082fd013229d40b4815d0009020e0458403004601d47be82ed1662126c6ce84091596103203ec95d00fa29d4002810f0cae442c0ae8a210e0e1c3c0d890c70dae2aec5f5817f047e0a1c4de407d80fa25740878651012a002453a910b200a1ccc2cf8abb1142020c3bd8d1f0c7a07c401180d9242101f64ae8657162a29d46618b3080af328c53a40518016015c061863900a212c401184ad037a1aac41a81f1023a04a40d2905880af002c06184ad023a01442588023037a07c435580571c4e078c7c281a50ade028202bc1f1023a01f47c281a50ade3be46c183c11ddd0146061805122e218942588023095a06f40468fc5015a015c20480c524460b8c6358219034a04a2062c5050b6628fc8b840ad8c4a19f432680ad066a3362056c62500a21da2046c0c322e212c4011808d0c7231ac3508ea90a09023602886250cfa41ec19b922280a345c406184b1004631ac0288d1f0395014631280c3015a180c2589171095a19340058389011a06ac0288207082102b606184b10c4a19f48b884ad037a002432680c5015a174483d40ad8c720afc03680ad032e150c1c440c58c9a189406184b1095a45c433e8c6b004600240e580c5018e0afc0368f8d0032117a063c0c30962008c8b88c6b0396058c83d40c5818612c4011917118d61bf40e540c381863fac0de80090b86131a061c1bd16e61422052c0a507d2008a03ec0c31d5e01f469c40c3820e34fa015c02b0e9102ee18685088167002c059405383b2014a059caa503ca062c0598aab050a0a4c51a40b38826062c55281e50166001406190af0e2a02ec05884ad11260d9416740bb83ca002455680bb06fa28d2061c10b10a602c4089891a816702cc087891a81672a9420980b3016212b425a818b03ca100c06185a90b5a0b3c554898306ca0fb440340c380462a940c5917d23f102ce0c581e50166112440180bb93c2189c48d817d22de008a059c6450c922ab40048004806f00dc07d40ad806e0d5a04fc0370391026601b9044803f00dc00f4091806e0b4a046c037118101ee01b82b080f300dc5b14073806e3ee2037c0370cbd01b601b860680c300dc94f40538016005e0348023002e282c24c8e830f96401403740178062008c00b806907ce040403080278f9640147c292d900a5005e03480230fba005c034810100d9005e013800500d20a1c5f687cb0f92401438e877500e645a403c80170df2139c06e40179352005c52e4079804e2fb43e58205000901ce802806900df27dc88c406197da2e52013c06900f61f2c8029119021618ac034807b0f9640140398101004e27dc1848060804f01ec3e580690c56009c03c815700dd01ee03480230fba04048f088870c5901e6802871d256201ce0fc823080df115423c84d7041e13fc6484027806e115423c806900461f743288101004e135c10784ff034e25ca013d1e10c56055c31887cb200a1c740f592b1053e29dc11889d3004e2972036ca2500de257a030c10f12bd016e01b82ba80a733cc4ff404b8d42008a01fc25b1b72371c1d0802106b9009631c84b6802f08f46f74005802e018401280170116001448e80bb018600fc47c804b03ce1f82025c017000a009404580cf042900fe00b8025011600fc3138e010aba001448e80bb018619148b7821512a2011e05e850d02ed00fe01280170116189c05d80c30c8a24dc0d6916f042900ce1b58022804b009400b80c0804b00940198068804b002c4a78017802e008c01f8661179e012c01280468097011c00b8091007d011e00b8023008e00140674047802e00fc0028ab30362043c7188a6c802f001400b810f008e2acc0d88b290936233a023c12f094a011c02581b121f9012e002805a808f1294097810f000a01a42b581d916f21f2c3e987990da6401417990af0d8a043414a81e9008e06c451b404782a605540a78073008e060c1b38657030205ec04c818d02ce1a9a023c6a90d9a12fc0bc818d02c10096005832f1611005e025806d002e16f422c800b004a45842804025800a005c1d3806d0096096c373887d021e140410480bb00f22c8a00bc04700a6189c0258017004a030c18e831b253a03340738508804b012c0368025008e001404e855d074e096c03d81b10cc2002c3c580751156360443e81e5020a) (ReplayFast.packedGroup 6 0x17c01d8087011e16a4013865301ae046c3f680610b5e358406a8bb280c3017c00580130b52009c2e9855d02c9017e00580130b52009c32b80ab007a018404d800d0282158c0b581930e0e0d947f3816300be1032055c2870016004c329800d0156016c0b68052815702ac06e80b28157002c00985a9004e194c0b680ab02df20ec15c836502c505b614984470d963f620b5d0ff02120a9a0abc15709ca020a0b4c0c312d6049479b8ebf09823cc20b3c1671b2a04947954167804604846cb416581a60a9c387874b0e0e3f9c00980090b5a023c02c836502c611243fb8491081a0fc445284c482c7035420641619a723a2c08c8e7e82bb385476081731cd9056e7508f3f028a050c6cd90b51d9d054e0758d9682a33cb46cd81291e65053e5ac89bb14e6061c55c4109822a00f2061c14f1e7902fe06480b9017e13ba039c0091945012673980491cd2407c735812f1cd901260808e6c804b01240a8802500e6012400581a503e2030c68f833d1dca35dc40d81251dc5030e03780258092054400580d10c9a01240008ea901020424282400181863e1400084c3020e00920a8c1950185012606d804882773a8409d8ece829f3d042608ec082830794009413d802e11e204ec0db013902f632280bc826b0e9c1ca40238752008a097c3b3004504ae1d8802282530ebc0114125876a008a091c3b9004504861e08022823f0f3401141198776008a088c3c5004504361db802280eb01d401141078ade008a080c3bf004503ee1d6802281f30f1c01140f18942008a076c3ab004503ae1e5802281d3126c01140e78722008a072c4b509f9001626b800481c3136c00240df89ba001206ac405000903463288004819b186c29940958c423fb2049c1db162d015e008904c8013004402b840300460024006865701a2002c00980950126021c02d82330b5e0352049c403001a037c27280cd0806008c2b086690fda1e642c78093217d037e22a84030046158428287f919c230541f88b8f004e11f42d8820a819b16bc1194009812a0744075800900ae100c00591630fad015e02b81e501be0334271803d01c202c4055877902e21c2a070c65100e62f2a06fc0cd0012138c029409395aa009a03bc48b13122afc03b8a3880870944011403183e2008c2048b970e56003c094401180a2002c00980110ac60032008c04300a2024c01d85b30016004c01880270a1e002406f85d30b5e1724006858f1f16187c3d280e10aae204c1c884f7046e008c6df801081bf010c0288031004e002c00980df004603941b28a270f421bc404580d319a9039606f85b30016105407081bb253a08dc11740df8016037a049c0510016004c01880270126029e0f385a918be457c1b2870d082a0e9404b824881270144024c10f0115010e018864d00de21943fe80290086004433e40318092170c00584030ba606ec64a80510061012664a8051002200c694e80a680530674143904d18a618a494e87aa804f009c01880290126012406ec30503de022a02bc00b0027004c02b40d98026119a045c0130115035e00984ea801b004c00640d380261a62067c01305b9033600989e8818f004c5d440c58026089a061c013104d02b600988e28157004c93340a1802647a204dc01314c502660098a3a8127004c561408f80262692044c0131315021e00989c680d3004c563406180262a0a02dc013167d014e0098b208093004c53f403d8026295a01dc013135d00c60098b6080530a1c0098029000a23644ac811f044900a600989c30016015c0f38a7f21fe1c445d4802723d2325a013c00b0026015c0138ac301da00a41438ba88053004c53f801321fe1c3439780890019009e00580130656015c01389c303ce004c53f90ff0e0e3f9c004800502ba03a401d88d10ef1009e0098a7f004e004c004800501422c72013c7c30ffa010a00bc4550009004e00580130c56005c0568086802f009c00b805b0025005e014803103b21f2c3b58069002e00f42978a5c807b07640958016806300a402480690062014c55b803d1549014e0ec804900d222545388a5d007b18ac20180230afa206c1c89286806301a401e402980d200c44f28a25005222544e9402980d22d1c50f4027801607c4013802903c201a4315811d1f0a0a9c729871105d21f540ec4029804e002c03489b91342159c04784951351009e00580690806014c3e59005004e25ec88590ff021e003a013c00b03e2100c02987cb200a18ac2be877b00d2004c0f09269054e042c3a984030046075c5388ef50722297200bc069162e026c05840138016009c00b81d90f964014011801300c200a404980130c560712049c1d90fa21d143e59005080e01a408782a703c201744dd88f5137100a600b81d90f964014034895f0126474a013c4030026009c0ec8029080e023c03487cb200a26849348a52804f101c01480690b96009c316401380d2004c0308407007b257c0348b330baa29da009c01300d218440148a73254e256a009c03d050e004a01ec03d013216cc055804304b2030c20840ab8b66096420880ab018710bc90d84f30a4502ae3159192813300f417e862b013216cc12c8281051210441ff89750a4613cc1c382ed0156135a04cc00500520bf42038403163e1f2c80280691f0a0e6c0db80b114a614b457f403d850e02640028407163e)))) (q (q (ReplayFast.packedGroup 6 0x1247338011013222bc1d1805a809300e4036811d013200440398049003a34bc02c8011007201b4039811d0132007402dc05b000901ce43181ff060e030a01cc0730d9e026c002803901b600840a98f348073037401c80eb1b29037679781211b39036e09581251b39034e06d80d301d604ac6d240db9b4e3d3c0918f5281a736a40928f508047034c7a88f5300463d32069c0d31e9e03b47a540d3807204ac7a440539dee048c778403d81a6014c01e40d39b5e3d7408c8f548173004c06980b8813b001477c80851ded0006000814e80ef000403b4009813a002206cc0010e31035e10a800881a700044be40cf80020772063c51b00110316820800880ff01fc00440c38002203a05ed1c3001102ee000896e81734b4400440b380023f8a058c00120b502be0008c50815b000493040aba2de0022053cff9001102867f0800881373e4c00440998962002204bc6350011025631380088127000455c408f800202c2046c0010649022e000891e81130004490408780022792042c6390011020e00480830af601160048e8b008a020e00480831d1603f404280871cfe048c5cb8d38810f407c042c00901063a2c07e8e79022203b469c8e7f1f3e038a041c0831cf203e468f8d3881071574041835310ed020e2ae8e7f02c2043407d8e891f8a39e203dc00105c501e600080b2800b002465680051e7e01ec03c8f3280f701ec0798d9a80f7001479f8111203e3cb203cc12301da366c9398f2c800b000400280791cda01b403d887d0746013c799407b80da01e47368005009e141441a8f3280f30474036c4ad001100160048079000a01ec07a839902b5001600480831d9e066c03d8d9b1732456c09983111cda040c0a58f3f095a00243138cbd053a01b40418ecf00f201ec82084ff000a030c35881510a760e22041c07900f6366c0a681470e063cfc73682b501ee012c8b086b117321adc06180c9010643e47da407980f2002203dc07b1d9e021479f814302923a843ce8e6c810b0024042807b095e021c09d811d1cd9021e09b879d17320572042c07b1efa3e340408e6d003202d4099813a80f7002475480798962002479f868900f239b442d8ea1028605146cd8bd11d9d01e60a4814b027e3b3c6cd81311d4101ce8ce800880e310542068f9f0d620292037c0f11b5101a680f879a80c307b425e807b0a11017e000887d033e0392028c009000201a4028805f022e00240288a0700c2025458d40618e2a40148e2800b0125017e02f80610016000405890e51271018602f80010162439400080b1060e47143838713012a24ea02fc009000201440348061001627fc500856300de017c08b816f139901be00589ff0cae2e944e640478ac6191402340698002002403480b1001647b403981b100e2000400491ed00d201cc03a80b10362018408380ef021e01ba039c0090016014449c8941042a041c05e406f80120794037821480e3000405880931f0a38c452940698002002400584e101a201a4444880b0f9e088c10a823905fd01a6005806880df03a403a8fe9054d01a6000810f016211c40ac8733200a0a9c0f28a5280c301840e1406583320022030c001001202c40288b07126a07940d8870b149d017e8958a02800300240ca800080b3008473481211cd9007693980811f1a39a473680b9003a008c7da8e6a80af3b846bb81211dc9009601980588003015c08e80251a3e0004037833d1cda206c02dcd2f024a39aa000c057023a002c02b80010b19015e06d800880a703e407d8db6807700ec08f8101025e36b201dc03b1b66008c6dd403d9ec604a46e1403b824204947ac40298226057c1524027a03e3c8c0908f26802f223402540138af60022006c009095a00340578508801b002c00484ad01b6403c2fe85bd111602ec5d785848013002c0048053002600f4006845b05da022c01e8403002e403c08780af0a1214143f38e6b1e6611d420a8f9f02cd005e4e58cb68027014c014889700ad00260298009007a100c00680110116005c05080c7004e004c044803b01b21b248e480e91fe21ddc56b90a7091a055a009c017018e0044050808b0012004c0f38228804f004400b80270116004c043810f014d005e045803d08060034008805308a60414030806900b6021c07481b100be19246788c4f09fe005a030c64500be00ec322805f00a6022404580d90362002401e840301d20184361807502a9018636987170302025c20883f1222e035202fc01303ce16b400480850079003601e840300c2017c0328053007a100c00680e7045602ca032c011007a100c067405f802200f420180cf00ca00f42018053060a017c0594065807a100c030c09b00bf039c006401781aa005a029c00b00a5005e00b808c80a70a1c0f880d3001a004c286805f00a615f43bd802f1dea022c073803b021e16b48d4405f850e07c4069808b00be0074029857d0ef63e3403a8d8280bf0a1c0f880d30022014c0458027001a15f43bd83a11dea033c03a85b11b063bec874808080a7100c01ec00b007a0a1c02981f101a6009408e8bd900f1014e029803d050e01c2029c00b028200f4012811d1ca500f601e805f013202b4039403d8012004402f80c500c2014c032803c80c3017c030811500e5018600880c50012017c08486bd00163f5c8b9801280bf004400580130b5a) (q (ReplayFast.packedGroup 5 0x1da011c07503e200c44dd804103c2096c59780e91b01005e03a81e501de06c408790af0d86055407489ac800716c4000808911d6002c023895a800316c411c8001001600fa000c00b004630440008d1f0b6200c403a80171b52000c36d92f71af2079404981ef14e5008e68f80750072008c0fd80e7001601d4608855d0b6200f418281f503ca024a01ec5b114c100e660880310046154c6c7812b1b19008e0008c11006216bc01180a9106a36e2011c00d01e2014200bc0750062005c011803900a1008e018927301e6008a00bc06904b636942a98d8680033044018855d0b620004009803d0182298403a80e9002d010e6ba85531af900f6009855d0079010603a8031162626ec078811303c239647be8d80807b002c01e895b127a00cc38d82ce807b002c5398a55005b14340198113024d000633080ad0b62304401683010062002c00980810082000403b803d032223aa020cc110026002c2d8855d00820224049807503ca03fa020c23900160c040f7803f81ae256a01ec1f103ca3514385403b81ce01e201cc07500dd00de2d780a680330aa400c4003858e000a01ac097000500c60428002805b0b140014027812a0062010c055221e002c00190b50086025c23980550042034407080d5006d0086008801f80be02f200ec0830037006c097811f1a69006e69f81251d09006603d8002802f039c01f40078172000a002c003014a021401d803c8007004401c8099003200140258003000a00e404c80190016102402d40058072026400c84c307460e84346801b01220072001c01f000e00e404c80190016031c00180b1019e00b40994003800e007c01c80990032130c00580c7012a0a041348003059644dc04f80168007001c06280050ba200e404c80190986000c0b383a30d1a0072001c007000600e404c80190016031c06280210fc600d200fc10b000e00e404c80190016031c062801b003e09a42e88281009622343f191370145007e00f800716e60734059401b8072026400c84c300360e8a00fc00b000e07c401c809900320314395800f00ae0084018401d800e025406480d9003e0b5200dc0070196036403f4019800e02047c680b7016a006c00c91370266023416a400780720264003801d000e00e43df800518764ba48f88167056a0c44013840b12e500b61c4804a804f05a406f401d87420e8c01680c90271001e02480390132004400380f3074622bc0138d92800f00e4036801d03fe09a402480990082001c0278f25040604b2003c03900da04740088007097240ac50b4041807201b400e81ff04d202643bf8040803b00e4036811d0132007401c806d023a) (ReplayFast.packedGroup 4 0xc0284005820e0092001c0110806000c00680090062001409e400d803e000a002c0691efa0084002400380da1422000c001182200d40188064800330442ae80010006003401b800b002e07c40178013001e00540218d7d03f6039c076821b0dd6084c4a2401583e200c40758052802730440008003006e0034017800b03e200c4074805d0026052c0a68111024639547758ec9004209fa009cc11000600040068037001603a402e85af005e07c400b9329008500366088013000600046088031001a002c00b800f03e2360400a802f1de500562ae8125013900360018c110062002c00b81f1001a01d46c081e125e50036001800b03e2304400080310cc200bc0068305017600ec779400d805e005c057803101a5000e2d78c110002005400680030f8e01e2001c017002a004c0188002801b16bc6088001002e00540098031001a000e01180750005008e1d1868d017d005e0098d1e801b00340058a5c801b16bc6088001002a004c2ae802d001a293a00ac0c10026002c01880150b461694300850b002e251441d8365006611dc49a40178526005c18282b901a9005e1f8808b0486033406a40158026002c11c801501ae022a00ac221060a494c00a81e5001a3e12001c0e701d236e2000cc110026002c00185b1000230442ae8023002e))) (q (ReplayFast.packedGroup 3 0x1440028027001a124400780a100fa2512006c0c100060144004c00d015601d2002c009022a0064009801103ca013400a856303ca42bc2868653059e0014153836906da1c1c387874b002e2534286844703be11a424880a1012a276a00bc7ed0f4a186400086690aae007c00b84471145007e14b844b0d1d004e00a80270022003c009401583ca01aa009c0130ac60794857850d002a1474862836506d20db42ec82a70e1e1d2c66687f708d2112c00b81631679005e3f687a5000219a42ab8559084e018c0fe802b026900563cf87a10e961c4487340138ac614340198126801f124405080f0801b138c0d880288013) (q (ReplayFast.packedGroup 2 0x640018001011e0014005808709c6045404a808b023a003c0558075005206bc03385050062011441a8d1f0035000600180010022002c0288005004e257c00780088003000c028811509c6001400090050ed64acc151910b0bca11a40068095001e0302006c00b13a5000600086190fda19ac18280030016) (ReplayFast.packedGroup 1 0x70016000c002803100e20e2400280310a123aa425e80010316206c0998060800b000c00081c71a3e09a408e801c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34619 : (runProg 6 (evenMask 217) (s34619,get4 s34619 0) p34619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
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
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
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
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u102 Z2388 102) 112) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s34619 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3999 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z924 20),(R Z5468 u115 115),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1900 102),Z6180,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4466,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5583 u93 93),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2194,Z6400,Z2194,Z2194⟩,⟨Z3317,Z7154,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),(R Z4811 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R (R Z5756 u107 107) u115 115),Z1553,Z1553⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),Z6672,(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩,⟨Z3530,(R Z7589 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5237,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1752,(R Z5992 u28 28),Z1752,Z1752⟩,⟨Z2722,Z6802,Z2722,Z2722⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4199 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5495,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6244,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7040,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4570 u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5616,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,Z6466,Z2257,Z2257⟩,⟨Z3353,(R (R Z7252 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4834 u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1601 u93 93),Z5788,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2560,Z6727,Z2560,Z2560⟩,⟨Z3594,Z7628,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),Z5271,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6036,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R Z2766 u118 118),(R Z6846 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5523 u93 93) u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6300,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z3123 u128 128),Z7069,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4646,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,(R Z5645 u115 115),Z1369,Z1369⟩,⟨Z2310,(R Z6558 u28 28),Z2310,Z2310⟩,⟨Z3430,(R (R Z7357 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z551,(R Z4867 u76 76),Z551,Z551⟩,⟨(R u88 Z1646 88),(R Z5823 u115 115),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2607 u118 118),Z6747,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3635,(R (R Z7760 u28 28) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),(R Z5305 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z6082 u104 104),Z1831,Z1831⟩,⟨Z2851,(R Z6874 u104 104),Z2851,Z2851⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4420 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5555 u93 93) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6348,Z2136,Z2136⟩,⟨Z3211,Z7100,Z3211,Z3211⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4772 u76 76),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1427,(R Z5679 u107 107),Z1427,Z1427⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6614,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3500,(R Z7523 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z625,(R (R Z4894 u76 76) u115 115),Z625,Z625⟩,⟨(R u65 Z1703 65),Z5871,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z6775,Z2669,Z2669⟩,⟨Z3690,(R Z7823 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5434 u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1859,(R Z6131 u28 28),Z1859,Z1859⟩,⟨(R u57 Z2945 57),(R Z6896 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4011 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5473 u107 107),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1923,(R Z6196 u28 28),Z1923,Z1923⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6947,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z5590,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z3323,(R Z7163 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z436,(R (R (R Z4817 u76 76) u93 93) u107 107),Z436,Z436⟩,⟨Z1566,Z5762,Z1566,Z1566⟩,⟨(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R Z6684 u104 104),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u104 104) u110 110) 112) u128 128)⟩,⟨Z3564,(R Z7593 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),Z5243,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1762,Z6008,Z1762,Z1762⟩,⟨Z2732,Z6810,Z2732,Z2732⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4230,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1047,(R Z5501 u115 115),Z1047,Z1047⟩,⟨(R u7 Z1996 7),Z6260,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3057 121),Z7046,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4587,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,(R Z5621 u107 107),Z1341,Z1341⟩,⟨(R Z2268 u48 48),(R Z6476 u104 104),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3375,(R Z7267 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z515,(R Z4841 u76 76),Z515,Z515⟩,⟨(R Z1605 u93 93),(R Z5794 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2567,Z6733,Z2567,Z2567⟩,⟨Z3609,(R Z7739 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R Z5279 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z6044,Z1819,Z1819⟩,⟨(R u62 Z2777 62),Z6852,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4376 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5528 u93 93),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u57 Z2089 57),Z6316,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7075,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4679,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z5663 u107 107),Z1376,Z1376⟩,⟨Z2319,(R Z6568 u28 28),Z2319,Z2319⟩,⟨Z3441,Z7404,Z3441,Z3441⟩⟩,⟨⟨Z559,(R (R Z4872 u76 76) u107 107),Z559,Z559⟩,⟨(R u1 Z1666 1),(R Z5830 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6754 u28 28),Z2619,Z2619⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z5418 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,Z6094,Z1835,Z1835⟩,⟨(R u120 Z2859 120),Z6880,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5561 u93 93) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u58 58),(R Z6362 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3232 u64 64),(R Z7129 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4779 u76 76) u115 115),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5686,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u48 48),Z6632,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3508,(R Z7530 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4903 u76 76),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1720,Z5960,Z1720,Z1720⟩,⟨(R u20 Z2676 20),(R Z6783 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3707⟩,⟨⟨(R u26 Z884 26),Z5439,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1866 u104 104),Z6138,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4019 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z973 20),(R Z5479 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6212,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z6958,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4494 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5596,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨Z3328,Z7198,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4822 u76 76) u93 93),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1578,(R Z5774 u115 115),Z1578,Z1578⟩,⟨(R u57 Z2515 57),Z6708,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,Z7605,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),Z5250,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z6020,Z1773,Z1773⟩,⟨Z2741,Z6816,Z2741,Z2741⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4315 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(R Z5509 u93 93),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R Z6276 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7054,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4615 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5627 u115 115),Z1358,Z1358⟩,⟨(R u112 Z2285 112),(R Z6534 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,Z7294,Z3385,Z3385⟩⟩,⟨⟨(R Z540 u76 76),(R Z4847 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5805 u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u58 58),Z6739,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3614,(R Z7748 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u14 Z770 14),(R Z5284 u107 107),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1823,Z6056,Z1823,Z1823⟩,⟨Z2836,Z6859,Z2836,Z2836⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4399 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5543 u93 93),Z1108,Z1108⟩,⟨(R u57 Z2102 57),Z6324,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7082,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4703 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5668,Z1386,Z1386⟩,⟨Z2334,(R Z6584 u104 104),Z2334,Z2334⟩,⟨Z3451,(R Z7449 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4878 u76 76) u115 115),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1675 1),Z5837,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,(R Z6759 u104 104),Z2629,Z2629⟩,⟨Z3651,Z7778,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),(R Z5423 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1844,Z6108,Z1844,Z1844⟩,⟨(R u120 (R u88 Z2911 88) 120),Z6887,(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4446,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5572 u93 93) u115 115),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2164,Z6374,Z2164,Z2164⟩,⟨Z3254,(R Z7134 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4799 u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R Z5698 u115 115),Z1459,Z1459⟩,⟨(R u112 Z2430 112),Z6639,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,(R Z7547 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z656 14),(R Z5213 u107 107),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1735 u38 38),Z5970,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u20 Z2686 20),Z6789,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3713⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5448,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z6154,Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z6923,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4035 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5484,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u7 Z1981 7),Z6228,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),Z7020,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4510,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1248 57),Z5611,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,(R Z6454 u28 28),Z2250,Z2250⟩,⟨Z3339,(R Z7217 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4828 u76 76),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1589,(R Z5781 u115 115),Z1589,Z1589⟩,⟨(R u121 Z2542 121),Z6716,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z7614,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z733 71),Z5256,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,Z6028,Z1790,Z1790⟩,⟨Z2757,(R Z6842 u28 28),Z2757,Z2757⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4330,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z5517 u93 93),Z1076,Z1076⟩,⟨(R Z2024 u104 104),Z6288,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3117,Z7060,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z322 71),(R Z4630 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),Z5639,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2299,(R Z6548 u28 28),Z2299,Z2299⟩,⟨Z3422,Z7300,Z3422,Z3422⟩⟩,⟨⟨(R Z545 u107 107),(R Z4862 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1638,(R (R Z5810 u107 107) u115 115),Z1638,Z1638⟩,⟨(R Z2586 u58 58),(R Z6743 u104 104),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3619,(R Z7752 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5298 u115 115),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1827,Z6070,Z1827,Z1827⟩,⟨Z2842,Z6865,Z2842,Z2842⟩,Z3825⟩⟩,⟨⟨⟨Z87,(R Z4407 u93 93),Z87,Z87⟩,⟨(R u88 Z1116 88),(R Z5550 u93 93),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u121 Z2119 121),Z6336,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7091,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4716,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z5674 u107 107),Z1390,Z1390⟩,⟨(R Z2345 u110 110),Z6600,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4889 u76 76) u115 115),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1695 65),Z5859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,Z6765,Z2635,Z2635⟩,⟨Z3665,Z7801,Z3665,Z3665⟩⟩,⟨⟨Z859,(R Z5429 u93 93),Z859,Z859⟩,⟨Z1852,Z6116,Z1852,Z1852⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4454,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5577 u93 93) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u110 110),(R Z6384 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3258 u128 128),(R Z7147 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4805 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),Z5704,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2441,Z6652,Z2441,Z2441⟩,⟨Z3522,(R Z7559 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z5227 u93 93),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u102 Z1744 102),Z5980,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2706,Z6797,Z2706,Z2706⟩,Z3719⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5453,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z6168,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2957 121),Z6932,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3955 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z926 20),Z5469,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1903 102),Z6184,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2962 121),Z6939,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4467,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5586 u93 93),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2196,Z6404,Z2196,Z2196⟩,⟨Z3318,Z7155,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4813 u76 76) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,(R Z5757 u107 107),Z1554,Z1554⟩,⟨(R (R u112 (R Z2503 u110 110) 112) u128 128),(R Z6674 u104 104),(R (R u112 (R Z2503 u110 110) 112) u128 128),(R (R u112 (R Z2503 u110 110) 112) u128 128)⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z705,(R Z5238 u107 107),Z705,Z705⟩,⟨(R u102 Z1755 102),Z5996,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2723,Z6804,Z2723,Z2723⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4203,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z5497,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6248,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z7043 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4571 u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5617 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,Z6468,Z2258,Z2258⟩,⟨Z3355,(R Z7253 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z493,(R Z4836 u76 76),Z493,Z493⟩,⟨(R Z1602 u93 93),(R Z5790 u107 107),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2561,Z6729,Z2561,Z2561⟩,⟨Z3595,(R Z7733 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),Z5273,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6038,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2767 u118 118),(R Z6847 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4370 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5524 u93 93),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6304,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨Z3124,(R Z7072 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z328 71),Z4647,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,Z5648,Z1372,Z1372⟩,⟨Z2313,(R Z6560 u28 28),Z2313,Z2313⟩,⟨Z3433,Z7381,Z3433,Z3433⟩⟩,⟨⟨Z553,(R (R Z4868 u76 76) u107 107),Z553,Z553⟩,⟨(R u88 Z1649 88),Z5826,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2608 u118 118),Z6749,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3637,(R (R Z7761 u28 28) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z825 1),Z5308,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1832,(R Z6084 u104 104),Z1832,Z1832⟩,⟨(R u120 Z2853 120),(R Z6876 u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5557 u93 93) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2147,Z6351,Z2147,Z2147⟩,⟨Z3229,(R Z7102 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u71 Z365 71),(R Z4774 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5681,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6616,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3501,(R Z7524 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4896 u76 76) u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1704 65),Z5956,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2670 20),Z6777,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3691,(R Z7825 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u20 Z877 20),Z5435,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1860,(R Z6132 u28 28),Z1860,Z1860⟩,⟨(R u57 Z2946 57),Z6897,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4012 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5475 u107 107),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u102 Z1957 102),Z6200,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6952,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4480 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z5592,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2209,Z6424,Z2209,Z2209⟩,⟨Z3325,(R Z7165 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z440,(R (R Z4818 u76 76) u93 93),Z440,Z440⟩,⟨Z1568,(R Z5763 u115 115),Z1568,Z1568⟩,⟨Z2507,(R Z6688 u104 104),Z2507,Z2507⟩,⟨Z3566,(R Z7594 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),Z5245,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,(R Z6012 u104 104),Z1765,Z1765⟩,⟨Z2735,Z6811,Z2735,Z2735⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5502 u115 115),Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z6264,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z7048 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4602 u107 107) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1352,(R Z5623 u107 107),Z1352,Z1352⟩,⟨(R u112 Z2279 112),Z6484,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3380,(R Z7283 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z517,(R Z4843 u76 76),Z517,Z517⟩,⟨Z1606,(R Z5795 u107 107),Z1606,Z1606⟩,⟨Z2572,Z6734,Z2572,Z2572⟩,⟨Z3610,(R Z7741 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5280 u107 107) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z6046,Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z6854,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4383 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1103 88),(R Z5530 u93 93),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u57 Z2093 57),Z6318,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7077 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4686,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z5664,Z1381,Z1381⟩,⟨Z2320,Z6572,Z2320,Z2320⟩,⟨Z3443,(R Z7413 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z561,(R (R Z4874 u76 76) u107 107),Z561,Z561⟩,⟨(R u1 Z1668 1),(R Z5831 u115 115),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,Z6755,Z2620,Z2620⟩,⟨Z3645,(R Z7771 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z5419 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,Z6100,Z1836,Z1836⟩,⟨(R u120 Z2860 120),Z6884,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5562 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2160 u58 58),(R Z6364 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3233 u64 64),(R Z7130 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4780 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5693 u115 115),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2425 u48 48),(R Z6634 u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3509,Z7539,Z3509,Z3509⟩⟩,⟨⟨(R Z651 u93 93),(R Z5208 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1726,Z5964,Z1726,Z1726⟩,⟨Z2680,Z6785,Z2680,Z2680⟩,Z3708⟩,⟨⟨Z897,Z5444,Z897,Z897⟩,⟨(R Z1867 u104 104),Z6144,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2950 121),Z6918,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4026 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R Z5480 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6216 u104 104),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4495 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5597,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2244,Z6442,Z2244,Z2244⟩,⟨Z3331,Z7200,Z3331,Z3331⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4824 u76 76) u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1579,Z5775,Z1579,Z1579⟩,⟨(R u57 Z2518 57),Z6712,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7607 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),Z5252,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,Z6022,Z1779,Z1779⟩,⟨Z2743,(R Z6839 u28 28),Z2743,Z2743⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4318,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u93 93),(R Z5511 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2021 71),Z6280,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7055,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4618 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1359,Z5630,Z1359,Z1359⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6536 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3386,(R Z7297 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4848 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1633,(R Z5806 u107 107),Z1633,Z1633⟩,⟨(R Z2582 u58 58),Z6740,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3615,(R (R Z7749 u28 28) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R Z783 u48 48),Z5286,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1824,(R Z6062 u28 28),Z1824,Z1824⟩,⟨Z2837,Z6861,Z2837,Z2837⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4403 u93 93) u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,(R Z5545 u93 93),Z1110,Z1110⟩,⟨Z2105,Z6328,Z2105,Z2105⟩,⟨(R u62 Z3181 62),(R Z7085 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4704 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1387,Z5670,Z1387,Z1387⟩,⟨Z2336,Z6588,Z2336,Z2336⟩,⟨Z3452,Z7472,Z3452,Z3452⟩⟩,⟨⟨(R Z571 u28 28),(R Z4879 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1689 65),(R Z5855 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6760,Z2632,Z2632⟩,⟨Z3656,(R Z7787 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z853 65),(R Z5425 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,Z6110,Z1846,Z1846⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6888,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,Z3863⟩⟩,⟨⟨⟨Z159,Z4447,Z159,Z159⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5573 u93 93),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2171,Z6376,Z2171,Z2171⟩,⟨Z3255,(R Z7135 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z401 1),(R Z4801 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1461,(R Z5700 u115 115),Z1461,Z1461⟩,⟨(R u112 Z2431 112),Z6644,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3517,Z7548,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z657 14),Z5216,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1738 u38 38),Z5972,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2687 u56 56),Z6791,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3715⟩,⟨⟨(R Z913 u84 84),(R Z5449 u115 115),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨(R u121 Z2954 121),Z6924,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5486,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1984 7),Z6232,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),(R Z7029 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4554 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u121 Z1276 121),(R Z5612 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,(R Z6456 u28 28),Z2251,Z2251⟩,⟨Z3341,Z7223,Z3341,Z3341⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4829 u76 76) u107 107),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1597,(R Z5782 u115 115),Z1597,Z1597⟩,⟨(R u121 Z2550 121),Z6717,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,Z7616,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z736 71),Z5257,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6030,Z1791,Z1791⟩,⟨Z2758,(R (R Z6843 u28 28) u104 104),Z2758,Z2758⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4334 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5519 u93 93),Z1082,Z1082⟩,⟨(R (R Z2052 u38 38) u48 48),Z6292,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3118 u128 128),Z7061,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4631 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),Z5641,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,(R (R Z6550 u28 28) u104 104),Z2304,Z2304⟩,⟨Z3424,(R Z7302 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z547,(R (R Z4863 u76 76) u115 115),Z547,Z547⟩,⟨(R u88 Z1640 88),(R Z5812 u107 107),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2589,Z6744,Z2589,Z2589⟩,⟨Z3620,(R Z7753 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z811,Z5299,Z811,Z811⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R Z2848 u56 56),Z6867,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨Z88,(R Z4408 u93 93),Z88,Z88⟩,⟨Z1119,(R (R Z5551 u93 93) u107 107),Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z6340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z7093,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4718,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,(R (R Z5675 u107 107) u115 115),Z1391,Z1391⟩,⟨(R Z2346 u110 110),Z6602,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3469,Z7497,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z606 14),(R Z4890 u76 76),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1698 65),Z5862,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z6769 u28 28),Z2637,Z2637⟩,⟨Z3668,(R Z7808 u104 104),Z3668,Z3668⟩⟩,⟨⟨Z864,(R Z5430 u93 93),Z864,Z864⟩,⟨Z1853,Z6120,Z1853,Z1853⟩,⟨(R u57 Z2941 57),Z6893,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3873⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4455,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),(R (R Z5579 u93 93) u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,Z6392,Z2186,Z2186⟩,⟨(R Z3259 u128 128),Z7150,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4807 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1472 u30 30),Z5707,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2443,(R Z6656 u104 104),Z2443,Z2443⟩,⟨Z3524,Z7566,Z3524,Z3524⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5229 u93 93),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1746,Z5982,Z1746,Z1746⟩,⟨(R u120 Z2709 120),Z6798,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3722⟩,⟨⟨Z917,(R Z5464 u107 107),Z917,Z917⟩,⟨(R Z1895 u38 38),Z6172,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2958 121),Z6933,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4003 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,Z5471,Z943,Z943⟩,⟨(R u102 Z1905 102),Z6188,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2963 121),(R Z6941 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z194,Z4474,Z194,Z194⟩,⟨(R u88 Z1222 88),Z5588,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2198,(R Z6410 u28 28),Z2198,Z2198⟩,⟨Z3319,Z7156,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4814 u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5759 u107 107),Z1557,Z1557⟩,⟨(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R Z6680 u104 104),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u110 110) 112) u128 128)⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),Z5239,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1757 102),Z6002,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2729,(R Z6808 u28 28),Z2729,Z2729⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z5498,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z6254 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),Z7044,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4582,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5619 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2262,Z6472,Z2262,Z2262⟩,⟨Z3359,(R Z7255 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z503,(R Z4839 u76 76),Z503,Z503⟩,⟨(R Z1603 u93 93),(R (R Z5791 u107 107) u115 115),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2563,Z6731,Z2563,Z2563⟩,⟨Z3596,(R Z7734 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),Z5275,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6040,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2769 u118 118),Z6849,(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4371 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5526 u93 93),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2083,(R Z6310 u28 28),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7073,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4648,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,Z5649,Z1373,Z1373⟩,⟨Z2316,(R Z6562 u28 28),Z2316,Z2316⟩,⟨Z3437,(R Z7390 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z555,(R (R Z4870 u76 76) u107 107),Z555,Z555⟩,⟨Z1659,Z5827,Z1659,Z1659⟩,⟨(R Z2611 u118 118),Z6750,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3641,(R Z7767 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z827 1),Z5309,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,Z6090,Z1833,Z1833⟩,⟨(R u120 Z2854 120),Z6878,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4430,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5558 u93 93) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6352,Z2151,Z2151⟩,⟨Z3230,Z7103,Z3230,Z3230⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4775 u76 76) u107 107),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5682 u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z6622,Z2401,Z2401⟩,⟨Z3503,(R (R Z7526 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z647 u78 78),(R Z4899 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨Z2674,Z6779,Z2674,Z2674⟩,⟨Z3696,Z7828,Z3696,Z3696⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5437,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1864,Z6134,Z1864,Z1864⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4014 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5476 u107 107) u115 115),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6204,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6953,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4482,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5593 u115 115),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2210,Z6428,Z2210,Z2210⟩,⟨Z3326,(R Z7166 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4820 u76 76) u93 93),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1569,Z5766,Z1569,Z1569⟩,⟨(R u57 Z2509 57),Z6692,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7595 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),Z5248,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1767,Z6014,Z1767,Z1767⟩,⟨Z2738,(R Z6813 u104 104),Z2738,Z2738⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4235 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,Z5504,Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z6268,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7049,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4603 u107 107) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1353,(R Z5624 u107 107),Z1353,Z1353⟩,⟨(R u112 Z2280 112),Z6488,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3382,(R Z7285 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z518,(R (R Z4844 u76 76) u115 115),Z518,Z518⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5802 u107 107) u115 115),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6735,Z2576,Z2576⟩,⟨Z3611,(R (R Z7743 u28 28) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z754,(R Z5281 u107 107),Z754,Z754⟩,⟨Z1821,Z6048,Z1821,Z1821⟩,⟨(R u62 Z2790 62),Z6856,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4391 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1104 88),(R Z5531 u93 93),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7078,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4687,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z5666,Z1384,Z1384⟩,⟨Z2321,Z6576,Z2321,Z2321⟩,⟨Z3445,(R Z7446 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z564,(R (R Z4875 u76 76) u107 107),Z564,Z564⟩,⟨(R u1 Z1672 1),Z5833,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,Z6756,Z2623,Z2623⟩,⟨Z3647,Z7772,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R Z5421 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z6102,Z1837,Z1837⟩,⟨Z2865,Z6885,Z2865,Z2865⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4439,Z141,Z141⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5564 u93 93),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2161 u58 58),Z6368,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3234 u64 64),(R (R Z7132 u28 28) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4782 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5696,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2427,(R Z6636 u104 104),Z2427,Z2427⟩,⟨Z3510,(R Z7541 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u14 Z653 14),Z5209,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1732,Z5966,Z1732,Z1732⟩,⟨(R u20 Z2681 20),Z6786,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3710⟩,⟨⟨Z909,(R Z5445 u107 107),Z909,Z909⟩,⟨(R Z1869 u104 104),Z6148,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z2951 121),Z6919,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4030 u76 76) u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),Z5482,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6224,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4506,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5608 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2245,Z6444,Z2245,Z2245⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z4825 u76 76) u93 93),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1586,Z5777,Z1586,Z1586⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,Z7608,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z723 7),(R Z5253 u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z6023,Z1787,Z1787⟩,⟨Z2744,(R Z6840 u28 28),Z2744,Z2744⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4319,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u93 93),(R (R Z5512 u93 93) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2022 71),Z6284,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3106,(R Z7058 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z320 71),(R Z4619 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1360,Z5631,Z1360,Z1360⟩,⟨Z2295,(R Z6542 u28 28),Z2295,Z2295⟩,⟨Z3388,Z7298,Z3388,Z3388⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4859 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1635,(R (R Z5807 u107 107) u115 115),Z1635,Z1635⟩,⟨(R Z2584 u58 58),Z6741,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3616,(R Z7750 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u112 Z794 112),Z5290,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1825,(R Z6064 u28 28),Z1825,Z1825⟩,⟨Z2839,Z6863,Z2839,Z2839⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4405 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1113 88),(R Z5547 u93 93),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u121 Z2115 121),(R Z6330 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3182 62),Z7088,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4707 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,Z5671,Z1388,Z1388⟩,⟨(R Z2342 u110 110),Z6592,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3454,(R Z7481 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z572 u28 28),(R Z4881 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1692 65),(R Z5856 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z6762,Z2633,Z2633⟩,⟨Z3661,(R Z7798 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5426 u93 93) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1847,Z6112,Z1847,Z1847⟩,⟨(R u57 Z2938 57),Z6889,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4450 u115 115),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1167 71),(R Z5575 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨Z3256,(R Z7136 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z402 1),(R Z4803 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1469 u30 30),(R Z5701 u115 115),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2435 112),Z6646,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,Z7550,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z663 14),Z5221,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u102 Z1739 102),Z5974,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u120 Z2703 120),Z6793,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3716⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5450,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,Z6162,Z1888,Z1888⟩,⟨(R u121 Z2955 121),Z6925,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4043 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z5487,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u7 Z1986 7),Z6236,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),Z7038,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4555 u107 107),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 Z1277 121),Z5613,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,Z6460,Z2252,Z2252⟩,⟨Z3351,Z7225,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4830 u76 76),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1598,Z5784,Z1598,Z1598⟩,⟨(R u121 Z2551 121),Z6718,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,(R Z7623 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z739 71),(R Z5268 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),Z6031,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2761,(R Z6844 u28 28),Z2761,Z2761⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4351 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z5520 u93 93),Z1083,Z1083⟩,⟨(R (R Z2053 u38 38) u56 56),Z6294,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z3119 u128 128),(R Z7063 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4643,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),Z5642,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2306,(R (R Z6552 u28 28) u104 104),Z2306,Z2306⟩,⟨Z3425,(R Z7322 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z548,(R Z4864 u76 76),Z548,Z548⟩,⟨(R u88 Z1643 88),(R Z5813 u107 107),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2590,Z6745,Z2590,Z2590⟩,⟨Z3632,(R (R Z7754 u28 28) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z6076,Z1829,Z1829⟩,⟨(R Z2849 u56 56),Z6870,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5553 u93 93) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7097 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4720,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,(R Z5676 u107 107),Z1392,Z1392⟩,⟨Z2347,Z6604,Z2347,Z2347⟩,⟨Z3471,Z7500,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z609 14),(R Z4892 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1700 65),(R Z5864 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6772,Z2666,Z2666⟩,⟨Z3670,(R Z7810 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5431,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1854,Z6124,Z1854,Z1854⟩,⟨(R u57 Z2942 57),Z6894,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3874⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4462,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5580 u93 93) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u110 110),Z6394,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3260 u128 128),Z7152,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4808 u76 76) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z5753 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2453 u107 107),Z6664,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3525,(R Z7568 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5234 u93 93),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u102 Z1749 102),Z5984,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2716 u84 84) u115 115),Z6799,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3725⟩,⟨⟨(R u20 Z921 20),Z5465,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1897,Z6174,Z1897,Z1897⟩,⟨(R u121 Z2959 121),(R Z6936 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4010 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z5472,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1911,(R Z6194 u28 28),Z1911,Z1911⟩,⟨(R u121 Z2964 121),Z6946,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4476,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5589 u107 107),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2204,(R Z6412 u28 28),Z2204,Z2204⟩,⟨Z3321,Z7157,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4816 u76 76) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R Z5760 u107 107),Z1560,Z1560⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z6682 u104 104),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3563,(R (R Z7592 u28 28) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),Z5241,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z6004,Z1758,Z1758⟩,⟨Z2731,Z6809,Z2731,Z2731⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4208,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5499 u115 115),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z6256 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7045,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4583,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5620 u107 107) u115 115),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u48 48),(R Z6474 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3372,(R Z7256 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z514,(R (R Z4840 u76 76) u107 107),Z514,Z514⟩,⟨Z1604,(R Z5792 u107 107),Z1604,Z1604⟩,⟨Z2566,Z6732,Z2566,Z2566⟩,⟨Z3608,(R (R Z7736 u28 28) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z748 71),Z5276,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨(R Z2770 u118 118),(R Z6851 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4374 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u30 30),(R (R Z5527 u93 93) u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),(R Z6312 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7074,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4675 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,Z5652,Z1375,Z1375⟩,⟨Z2318,(R Z6566 u28 28),Z2318,Z2318⟩,⟨Z3439,Z7398,Z3439,Z3439⟩⟩,⟨⟨Z557,(R (R (R Z4871 u76 76) u107 107) u115 115),Z557,Z557⟩,⟨(R u1 Z1663 1),(R Z5828 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u118 118),Z6751,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3642,(R Z7768 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),Z5312,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z6092,Z1834,Z1834⟩,⟨(R u120 Z2855 120),Z6879,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4431,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5560 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u58 58),Z6356,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3231,(R Z7128 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4778 u76 76),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5685,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2413,Z6628,Z2413,Z2413⟩,⟨Z3505,(R Z7529 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4900 u76 76),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1715,Z5959,Z1715,Z1715⟩,⟨(R u20 Z2675 20),Z6780,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3703,(R Z7844 u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u26 Z882 26),(R Z5438 u115 115),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1865 u104 104),Z6136,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6899,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4015 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u115 115),(R Z5477 u107 107),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6208,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z3018,Z6957,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4490,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z5594,Z1235,Z1235⟩,⟨Z2212,(R Z6432 u104 104),Z2212,Z2212⟩,⟨Z3327,(R Z7192 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R (R Z4821 u76 76) u93 93) u115 115),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1574,Z5767,Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6704,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7596 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R Z5249 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,Z6016,Z1770,Z1770⟩,⟨Z2740,Z6814,Z2740,Z2740⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),Z5505,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2018 71),Z6272,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7051,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4614 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,Z5626,Z1355,Z1355⟩,⟨Z2282,Z6492,Z2282,Z2282⟩,⟨Z3384,Z7293,Z3384,Z3384⟩⟩,⟨⟨Z519,(R Z4845 u76 76),Z519,Z519⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5803 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2579,(R Z6738 u28 28),Z2579,Z2579⟩,⟨Z3613,(R Z7744 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z758,(R Z5283 u107 107),Z758,Z758⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨Z2825,(R Z6858 u104 104),Z2825,Z2825⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4392 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1105 88),(R (R Z5542 u93 93) u107 107),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u57 Z2100 57),Z6323,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7080,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z334,(R Z4695 u115 115),Z334,Z334⟩,⟨Z1385,(R Z5667 u115 115),Z1385,Z1385⟩,⟨Z2332,Z6580,Z2332,Z2332⟩,⟨Z3446,(R (R Z7448 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z569 u28 28),(R Z4877 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1674 1),Z5834,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,Z6757,Z2625,Z2625⟩,⟨Z3649,(R Z7777 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5422 u93 93) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z6104,Z1838,Z1838⟩,⟨(R Z2877 u115 115),Z6886,(R Z2877 u115 115),(R Z2877 u115 115)⟩,Z3861⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4440,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5565 u93 93),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2162 u58 58),Z6370,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3235 u64 64),(R Z7133 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4783 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1458,Z5697,Z1458,Z1458⟩,⟨(R u112 Z2429 112),Z6638,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,Z7544,Z3512,Z3512⟩⟩,⟨⟨(R u14 Z654 14),Z5210,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1734 u38 38),Z5968,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u20 Z2682 20),(R Z6788 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3712⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5446,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u104 104),(R Z6152 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6922 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4031 u76 76) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z986 20),(R Z5483 u115 115),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z6226,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z7017 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,Z4508,Z247,Z247⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5609,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2246,Z6448,Z2246,Z2246⟩,⟨Z3337,Z7211,Z3337,Z3337⟩⟩,⟨⟨(R u26 Z460 26),(R Z4826 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1588,Z5778,Z1588,Z1588⟩,⟨(R u121 Z2541 121),Z6715,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7613 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z725 7),Z5254,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z6024,Z1788,Z1788⟩,⟨Z2745,(R Z6841 u28 28),Z2745,Z2745⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u93 93),(R Z5513 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2023 71),Z6286,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,Z7059,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z321 71),Z4627,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1361,(R Z5638 u115 115),Z1361,Z1361⟩,⟨Z2297,(R Z6544 u28 28),Z2297,Z2297⟩,⟨Z3390,Z7299,Z3390,Z3390⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4860 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u88 Z1637 88),(R (R Z5809 u107 107) u115 115),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2585 u58 58),Z6742,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3617,(R Z7751 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u112 Z804 112),Z5291,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1826,Z6068,Z1826,Z1826⟩,⟨Z2840,(R Z6864 u104 104),Z2840,Z2840⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4406 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1114 88),(R Z5549 u93 93),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 Z2117 121),(R Z6332 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7090 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4715,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5672 u107 107),Z1389,Z1389⟩,⟨(R Z2344 u110 110),Z6596,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3456,(R Z7491 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z599,(R Z4882 u76 76),Z599,Z599⟩,⟨(R u65 Z1694 65),Z5858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6764,Z2634,Z2634⟩,⟨Z3663,Z7799,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R Z5427 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u57 Z2939 57),(R Z6891 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3866⟩⟩,⟨⟨⟨Z163,(R Z4451 u115 115),Z163,Z163⟩,⟨(R u71 Z1169 71),(R Z5576 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u110 110),(R Z6382 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3257,Z7145,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4804 u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),Z5703,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2437 112),Z6650,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3521,(R Z7557 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z667 14),(R Z5223 u93 93),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u102 Z1743 102),Z5976,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u120 Z2704 120),(R Z6796 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3718⟩,⟨⟨(R Z915 u90 90),Z5452,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1893 u38 38),Z6164,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2956 121),(R Z6927 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4047 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5494 u115 115),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u7 Z1987 7),Z6240,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7039,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4559,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1296 26),Z5615,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2256,Z6464,Z2256,Z2256⟩,⟨Z3352,(R Z7248 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4832 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1600 u93 93),Z5785,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2556 u115 115),Z6724,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3593,(R Z7625 u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z740 71),Z5269,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1814 u115 115),Z6032,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2764,(R Z6845 u28 28),Z2764,Z2764⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4354,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1086,(R Z5522 u93 93),Z1086,Z1086⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6296,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R Z3120 u128 128),Z7068,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1368,(R Z5643 u115 115),Z1368,Z1368⟩,⟨Z2308,(R Z6554 u28 28),Z2308,Z2308⟩,⟨Z3427,(R Z7355 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z550,(R Z4866 u76 76),Z550,Z550⟩,⟨Z1644,(R Z5816 u107 107),Z1644,Z1644⟩,⟨Z2602,Z6746,Z2602,Z2602⟩,⟨Z3633,(R (R Z7759 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),Z5302,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,⟨(R Z2850 u56 56),Z6872,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4419 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R (R Z5554 u93 93) u107 107) u115 115),Z1129,Z1129⟩,⟨(R Z2131 u107 107),Z6344,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z7099,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4770 u76 76) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,(R Z5678 u107 107),Z1393,Z1393⟩,⟨(R u62 Z2354 62),(R Z6610 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,Z7506,Z3472,Z3472⟩⟩,⟨⟨Z615,(R Z4893 u76 76),Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z5868 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z6774 u104 104),Z2668,Z2668⟩,⟨Z3689,Z7813,Z3689,Z3689⟩⟩,⟨⟨(R u26 Z873 26),Z5433,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1858,(R Z6130 u28 28),Z1858,Z1858⟩,⟨(R u57 Z2944 57),Z6895,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4463,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5582 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u110 110),Z6396,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3261 u128 128),(R Z7153 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4809 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5755 u107 107),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u112 Z2487 112),Z6668,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R Z7588 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5235,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u102 Z1750 102),(R Z5990 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2719,(R Z6801 u104 104),Z2719,Z2719⟩,Z3729⟩,⟨⟨(R u20 Z922 20),Z5467,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1899 102),Z6176,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2960 121),Z6937,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z3991 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34619 ok34619)
