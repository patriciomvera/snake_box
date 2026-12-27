import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s37148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959367) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 1116978477548830748) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 9150593986731289870426) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 7010528444612839030810) (lf 1843297) (lf 1843297))) (node (node (lf 10268844169) (lf 1008905281906409524) (lf 10268844169) (lf 10268844169)) (node (lf 15369412773) (lf 864790092018352180) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 134701986283568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040960227) (lf 7010528450110397169700) (lf 16040960227) (lf 16040960227))) (node (node (lf 3288604689) (lf 112157702848523) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 9150566945342316298294) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 7231979435594699227144) (lf 130306155323595) (lf 130306155323595)) (node (lf 974903) (lf 855785096081817648) (lf 974903) (lf 974903))) (node (node (lf 10805780631) (lf 8412553050711841521688) (lf 10805780631) (lf 10805780631)) (node (lf 434226) (lf 8412724209487914467392) (lf 434226) (lf 434226)) (node (lf 1728707) (lf 7674755338759085572108) (lf 1728707) (lf 1728707)) (node (lf 3326235) (lf 891820484265033796) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335429) (lf 1116976278524854279) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 9150422824656682041388) (lf 123705863954589) (lf 123705863954589)) (node (lf 864796144299327646) (lf 1103472077786349576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1153045214564843680) (lf 7674701303260138422298) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 81000833945388945089052676) (lf 981884780365135883) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338427555) (lf 8486457135990288580660) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 134703731114058) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676941) (lf 882795692824231972) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570256915) (lf 1117012563684425818) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 9150449853951027707962) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8781587002582412951560) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 909823887658270768) (lf 2105589) (lf 2105589))) (node (node (lf 85231410240267290920763402) (lf 1116976278525247512) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 1008922871206674504) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716375) (lf 7453205264187376533526) (lf 16577716375) (lf 16577716375)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 1008892084880637963) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 8265096202707324796972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197695665) (lf 1103490769752735756) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778798148) (lf 7674593220167616217120) (lf 6778798148) (lf 6778798148))) (node (node (lf 139275) (lf 102262098051083) (lf 139275) (lf 139275)) (node (lf 1450121) (lf 837769591081353270) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 828747002958528520) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584202832) (lf 891813892429758502) (lf 7584202832) (lf 7584202832))) (node (node (lf 12147990681) (lf 136347495825419) (lf 12147990681) (lf 12147990681)) (node (lf 35737416605713) (lf 8412697184591615311930) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 7453205258689818394636) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 999906881764573252) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 9150611964845915668504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416639129) (lf 126451354222664) (lf 12416639129) (lf 12416639129)) (node (lf 66526426767385) (lf 999900282413105174) (lf 66526426767385) (lf 66526426767385)) (lf 3342661))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 7822239241346715402292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 134701180977188) (lf 15235326147) (lf 15235326147)) (node (lf 15504007367) (lf 7453367399271520305184) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695883) (lf 105560632983563) (lf 1695883) (lf 1695883)) (node (lf 11745452195) (lf 1116992771199664182) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 7453232278088559411208) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 909818390100131878) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 8264952076524132401176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 1116998268757803072) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 8191147079233580695564) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211535) (lf 7305793463174249873470) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1026906483658915868) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293674) (lf 8486484175180238897236) (lf 34088820293674) (lf 34088820293674)) (node (lf 120410617757850) (lf 6272613645666841002010) (lf 120410617757850) (lf 120410617757850)) (lf 3227993)))) (node (node (node (node (lf 548869) (lf 774702708119928856) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 9150395803058917769260) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 9150621008329054142554) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 8191120065332397817882) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 221195) (lf 1116991671687872519) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 981883680853655604) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 134703731900490) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040878283) (lf 855785095276511268) (lf 16040878283) (lf 16040878283))) (node (node (lf 10805715085) (lf 1008922874092453972) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693907620) (lf 9150593966940080570422) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323589) (lf 855758701897170952) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130743) (lf 936849889374634032) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349911) (lf 864774696171208728) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170917) (lf 8486529200181396406336) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 936825694213242892) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 999906875724726340) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 774704907143184412) (lf 1335431) (lf 1335431)) (node (lf 106113677893785) (lf 864785693971841068) (lf 106113677893785) (lf 106113677893785)) (node (lf 1581121) (lf 1103486371437723656) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 882790195266093082) (lf 6778806339) (lf 6778806339))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637129) (lf 8486484157588052852788) (lf 11879637129) (lf 11879637129)) (node (lf 12027736546106338197510) (lf 828739306377019400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 7674755351953225105444) (lf 7584211047) (lf 7584211047))) (node (node (lf 1728659) (lf 1117015861950873696) (lf 1728659) (lf 1728659)) (node (lf 11879702695) (lf 1026922976333332538) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 5903651734897633214476) (lf 7449731147) (lf 7449731147)) (node (lf 7449862207) (lf 1071953475720118320) (lf 7449862207) (lf 7449862207))) (node (node (lf 87421711769747) (lf 8265096191712208519192) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 1117009263874179144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254024700054) (lf 828753600967917590) (lf 135254024700054) (lf 135254024700054)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 1116978478823964700) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 9150539918246993887276) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119024) (lf 134702523662358) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789637) (lf 855785095008075808) (lf 15369789637) (lf 15369789637))) (node (node (lf 385035) (lf 105562176553024) (lf 385035) (lf 385035)) (node (lf 32438747504683) (lf 9150422830154240180278) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 6051252706886319079432) (lf 1663051) (lf 1663051)) (node (lf 7583957040) (lf 999900283486847014) (lf 7583957040) (lf 7583957040))) (node (node (lf 14295670937) (lf 702645112269930520) (lf 14295670937) (lf 14295670937)) (node (lf 11215908654132681342992) (lf 8486511182484352008250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412365) (lf 7010501415318493364236) (lf 53331750412365) (lf 53331750412365)) (node (lf 3211529) (lf 108863999901766) (lf 3211529) (lf 3211529))) (node (node (lf 17594132414476) (lf 9150359765465805717532) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115288703129) (lf 8265096220299510841420) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 7453367393773962166294) (lf 52232909840411) (lf 52232909840411)) (lf 3260743))) (node (node (node (lf 1237127) (lf 1035922479140667403) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 819754095744565300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 1103490771497566246) (lf 14161633475) (lf 14161633475)) (node (lf 16040911015) (lf 909815091565248544) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433759) (lf 116557292929096) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 918834387058524214) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 7305703361494888349704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 7010555475006696325162) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 6863008534118911098904) (lf 10268893331) (lf 10268893331)) (node (lf 12282405043) (lf 918839884616663104) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322190992) (lf 936849886958714892) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 8781532989073698357310) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 8412670146501176623132) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 8486511196778003169364) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338139) (lf 7674566195271317061658) (lf 6510338139) (lf 6510338139)) (lf 3211615)))) (node (node (node (node (lf 548875) (lf 837753102903230488) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 7822239236948668891180) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691405487) (lf 9150612004428334268512) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332220182560) (lf 8191147086930162090010) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 1269899) (lf 837769590141796363) (lf 1269899) (lf 1269899)) (node (lf 10847144907794593103878) (lf 98963563282484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964839618) (lf 134702925807678) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857723248842) (lf 101166076330020) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 1035927977370370102) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 7453376393276635529224) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2039929) (lf 7231979457584931782704) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 864774698855563288) (lf 12416393353) (lf 12416393353)) (node (lf 30239992635415) (lf 9150620994035402981440) (lf 30239992635415) (lf 30239992635415)) (node (lf 5906276420) (lf 1071933684510818316) (lf 5906276420) (lf 5906276420)) (node (lf 3227941) (lf 936859779073704010) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 837755301926486044) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 1008900880974020652) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362469408) (lf 1103496267042521096) (lf 4362469408) (lf 4362469408)) (node (lf 15369789603) (lf 936833390794637338) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479093893) (lf 1116992772475125814) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589989) (lf 1008905280094470196) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177349128326) (lf 6493929528659879837704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584210991) (lf 999889283538681892) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 125351842578443) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 8265060181606887161914) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 828747003226963980) (lf 14027448523) (lf 14027448523)) (node (lf 7382745150) (lf 936853188446388286) (lf 7382745150) (lf 7382745150))) (node (node (lf 120407060603027) (lf 981868289167409176) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 1117012562409111624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 7453250300183650320406) (lf 66526963769429) (lf 66526963769429)) (lf 3309873))) (node (node (node (lf 1155205) (lf 837764092583575563) (lf 1155205) (lf 1155205)) (node (lf 11476967587) (lf 981879284283686956) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1103478676466827296) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 936849888300892192) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 981890277923356683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994520702001000833034) (lf 8265006136212335362102) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12175202411205714526218) (lf 7453205256490795139080) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811091) (lf 7674701309857208188966) (lf 811091) (lf 811091))) (node (node (lf 14295670917) (lf 7822194189957278826520) (lf 14295670917) (lf 14295670917)) (node (lf 106114751783085) (lf 9150620990736868098106) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 7453232280287582666764) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326217) (lf 111063023157322) (lf 3326217) (lf 3326217))) (node (node (lf 2147721228) (lf 7822239228152575868956) (lf 2147721228) (lf 2147721228)) (node (lf 12953526425) (lf 9150566957436944203852) (lf 12953526425) (lf 12953526425)) (node (lf 50033282596890) (lf 8191246163922941165590) (lf 50033282596890) (lf 50033282596890)) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 1116987274916986924) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369281699) (lf 8264979113515059462196) (lf 15369281699) (lf 15369281699)) (node (lf 42336097181763) (lf 1103512761730449446) (lf 42336097181763) (lf 42336097181763)) (node (lf 135805726941383) (lf 8191291205416773091360) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 126452897726536) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 8412670160794827784246) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 855785093397463048) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 936849888971980842) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 8043600154838469885976) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 8486457142587358347328) (lf 12550856883) (lf 12550856883)) (node (lf 123159329734800) (lf 7231979437793722482700) (lf 123159329734800) (lf 123159329734800)) (node (lf 3277079) (lf 8191246185913173721150) (lf 3277079) (lf 3277079))) (node (node (lf 6375858207) (lf 8486484144393913319452) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454634) (lf 1026937270790029396) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321435) (lf 828752501724708890) (lf 15101321435) (lf 15101321435)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846693215076376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 9150404810258172526636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309487) (lf 1117018059967430756) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345375905) (lf 909828290133966874) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 42334217707533) (lf 100064618414134) (lf 42334217707533) (lf 42334217707533)) (node (lf 15503515811) (lf 918833287546896436) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172895966150788) (lf 1103496271203270726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857051963562) (lf 7453340379872779288612) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14027202705) (lf 1026940571136852058) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 7822284280641524072506) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027648652) (lf 909801897425715208) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 991320) (lf 882802289893998640) (lf 991320) (lf 991320))) (node (node (lf 50029859676187) (lf 1008889885857742872) (lf 50029859676187) (lf 50029859676187)) (node (lf 531458844581576726) (lf 1026932871938015304) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14967005335) (lf 6051252714582900473878) (lf 14967005335) (lf 14967005335)) (node (lf 3260711) (lf 1071971067906162768) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 1116987273641525292) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 1103473177566429196) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859779) (lf 7453223284083444187168) (lf 1859779) (lf 1859779))) (node (node (lf 7526974222789667537028) (lf 981886979388424203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515685) (lf 9150611980239078457396) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 7453160220494521352200) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911055) (lf 828759099599880230) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147990675) (lf 1117019160485757030) (lf 12147990675) (lf 12147990675)) (node (lf 16040583343) (lf 8412670162993851039802) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 693631314334793740) (lf 13893198023) (lf 13893198023)) (node (lf 141303889002688) (lf 891820490707484740) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120409073868947) (lf 1008889886931681304) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974297) (lf 1117015860944044104) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865689) (lf 891813891356016662) (lf 66526426865689) (lf 66526426865689)) (lf 3309887))) (node (node (node (lf 1613957) (lf 918828887084204043) (lf 1613957) (lf 1613957)) (node (lf 12013854883) (lf 9150611975841031946284) (lf 12013854883) (lf 12013854883)) (node (lf 5570617411) (lf 134702523777060) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 7453340377673756033056) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 1026926274868150283) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 1008906378532159542) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 7453223270889304653832) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 7674737338654227218470) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250788484) (lf 9150359763266782461976) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751766673) (lf 1008911876090298432) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 828759097855049740) (lf 53331750363153) (lf 53331750363153)) (node (lf 3260685) (lf 999913478834339920) (lf 3260685) (lf 3260685))) (node (node (lf 10805813389) (lf 8043645193033766928412) (lf 10805813389) (lf 10805813389)) (node (lf 9150449853405433594008) (lf 9150611993433217990732) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410684874907) (lf 8781559988681230073878) (lf 120410684874907) (lf 120410684874907)) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 864790093830291508) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148121765) (lf 8043645206227906461748) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 1103489672657010736) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 6272640672762163413028) (lf 1892581) (lf 1892581))) (node (node (lf 5435957261) (lf 136348502523976) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 8265123229802647207990) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633099788) (lf 936849886690279432) (lf 43985633099788) (lf 43985633099788)) (node (lf 991351) (lf 909820589123387434) (lf 991351) (lf 991351))) (node (node (lf 48930482233367) (lf 7084387477402337886232) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824083) (lf 8412697187890150195264) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 8191210129628363997196) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 936853182003937342) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 9150593952646429409308) (lf 14966595743) (lf 14966595743)) (node (lf 855786745484361882) (lf 1117009263874408532) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321375) (lf 828753601236353050) (lf 15101321375) (lf 15101321375)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 136348502523915) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 810742495758942252) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211743) (lf 8486529214475047567450) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 7453250302382673575962) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 684626317392527492) (lf 1035926879402246196) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369281669) (lf 9150449850652492824628) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289283) (lf 134702926594110) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040960203) (lf 7453250307880231714852) (lf 16040960203) (lf 16040960203))) (node (node (lf 5436088337) (lf 1117004865827602443) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577741) (lf 8412724203990356328502) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 7305766411889671651336) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 882806693846089776) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893321) (lf 8486340027006813945880) (lf 10268893321) (lf 10268893321)) (node (lf 3557179428) (lf 8486511185782886891584) (lf 3557179428) (lf 3557179428)) (node (lf 1728659) (lf 909804096448970764) (lf 1728659) (lf 1728659)) (node (lf 3178785) (lf 8191246189211708604484) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597573) (lf 1116976279532273688) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 864785691287486508) (lf 106113677910169) (lf 106113677910169)) (node (lf 864796144299262110) (lf 1103473177297993736) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589553824) (lf 855768597501820954) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 81000834017446539126980612) (lf 981884783653765174) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 954862084565925940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027628456416746422278) (lf 134704133767248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906676909) (lf 7453376408669798318116) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237139) (lf 1026943867054456843) (lf 1237139) (lf 1237139)) (node (lf 7449468967) (lf 918836583665827898) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 6272568601973985820684) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 8191264192615101841456) (lf 2105581) (lf 2105581))) (node (node (lf 85232590831888008332066826) (lf 8265060162915189489688) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 1026937269984591944) (lf 105015642841239) (lf 105015642841239)) (node (lf 135254830104774) (lf 6272631657866327261206) (lf 135254830104774) (lf 135254830104774)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 1035913683047514123) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624741008) (lf 8412670155297269645356) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197695649) (lf 1103496267310956556) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778798116) (lf 7453250305681208459296) (lf 6778798116) (lf 6778798116))) (node (node (lf 385041) (lf 1116994970222805003) (lf 385041) (lf 385041)) (node (lf 1515657) (lf 7822257256844736544822) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 7010456377123196321800) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584202800) (lf 909828290939273254) (lf 7584202800) (lf 7584202800))) (node (node (lf 14295474329) (lf 136348770959472) (lf 14295474329) (lf 14295474329)) (node (lf 62126769446957) (lf 981886980865081402) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 720652912099065868) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 1071964475802632260) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 9150620972045170425880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622839) (lf 1117019159478976584) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210304249880) (lf 1071957876451164182) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162439))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 8043600170231632674868) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1103478676869480486) (lf 13624729795) (lf 13624729795)) (node (lf 15504007335) (lf 7453376406470775062560) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302663) (lf 1116998269764829248) (lf 1302663) (lf 1302663)) (node (lf 12550791339) (lf 7822338321638029361206) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 7674593206973476683784) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 8191264187117543702566) (lf 2023635) (lf 2023635))) (node (node (lf 10256524826167014998022) (lf 8486313005409049673752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959857203) (lf 7822338327135587500096) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 855785093665898508) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244303) (lf 7453367415764194721854) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 1035913683047874588) (lf 4228128799) (lf 4228128799)) (node (lf 34088820293658) (lf 981901274516242516) (lf 34088820293658) (lf 34088820293658)) (node (lf 999919527894007962) (lf 828750302701420570) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277145)))) (node (node (node (node (lf 548871) (lf 810731505138958360) (lf 548871) (lf 548871)) (node (lf 35736342749213) (lf 6863008545114027376684) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228309039) (lf 1117012562409291866) (lf 4228309039) (lf 4228309039)) (node (lf 53332622901328) (lf 828759098794573850) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 352267) (lf 1116991672695062580) (lf 352267) (lf 352267)) (node (lf 8412526040113556504708) (lf 1008905279020531764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 134704134553680) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040878251) (lf 891813892295540772) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879456909) (lf 1026937272601968724) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907596) (lf 8486529194683838267446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 7305793433487435923464) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023655) (lf 101166881636400) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462601) (lf 7822284261949826400280) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416622757) (lf 1026926275673751616) (lf 12416622757) (lf 12416622757)) (node (lf 48384216547396) (lf 8191291194421656813580) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326241) (lf 936857580050448454) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 810733704162213916) (lf 1597575) (lf 1597575)) (node (lf 123705863938201) (lf 9150449846254446313516) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356162593) (lf 1103489669972656136) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 7674755346455666966554) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479126669) (lf 100063074762763) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450151) (lf 981883682330198068) (lf 1450151) (lf 1450151)) (node (lf 13893165251) (lf 7453115184498247565320) (lf 13893165251) (lf 13893165251)) (node (lf 62129856897103) (lf 909817290588504100) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403111059) (lf 1117015860944044043) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1035930175722291258) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 6051225687487578062860) (lf 6375989319) (lf 6375989319)) (node (lf 7919747166) (lf 882809992917844030) (lf 7919747166) (lf 7919747166))) (node (node (lf 102815008792731) (lf 954846691403137048) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 1026940568519524424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830006422) (lf 7453232285785140805654) (lf 135254830006422) (lf 135254830006422)) (lf 3211569))) (node (node (node (lf 1122437) (lf 810742494416699403) (lf 1122437) (lf 1122437)) (node (lf 2885984291) (lf 8265123224305089069100) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119008) (lf 134700241453078) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 125909316706469) (lf 882806692772347936) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647179) (lf 918839882200645643) (lf 647179) (lf 647179)) (node (lf 32438613270563) (lf 864791188845625398) (lf 32438613270563) (lf 32438613270563)) (node (lf 50033081294923) (lf 828750301493461000) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 1071957877524906022) (lf 974947) (lf 974947))) (node (node (lf 12147990661) (lf 9150287705672744402968) (lf 12147990661) (lf 12147990661)) (node (lf 11216124826914795126800) (lf 1008908578629353530) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843434573) (lf 7453223273088327909388) (lf 62127843434573) (lf 62127843434573)) (node (lf 3227913) (lf 999907981276201030) (lf 3227913) (lf 3227913))) (node (node (lf 2147721242) (lf 810733699665920028) (lf 2147721242) (lf 2147721242)) (node (lf 12416622745) (lf 954875278705459276) (lf 12416622745) (lf 12416622745)) (node (lf 51683154083914) (lf 7453376400973216923670) (lf 51683154083914) (lf 51683154083914)) (lf 3293511))) (node (node (node (lf 1368199) (lf 94565516541963) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 9150404814656219037748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1103492970520854566) (lf 15235375299) (lf 15235375299)) (node (lf 16577781959) (lf 8191264183819008819232) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695903) (lf 123151745351687) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 9150503894947532996662) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7453277314084833198088) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 7453277332776530870314) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 7084369463003828371480) (lf 10671562903) (lf 10671562903)) (node (lf 12550840499) (lf 9150503900445091135552) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199888) (lf 101164465717260) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162391) (lf 7453376422963449479230) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 8486457122796149047324) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 1008922872280514644) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338127) (lf 720660608680460314) (lf 6510338127) (lf 6510338127)) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 864774700399067160) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 8043600165833586163756) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405471) (lf 1035951067114553440) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 855785094605422618) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1400971) (lf 837769595577647158) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 1116991671688036404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954875284410613892) (lf 1103490773510832196) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857723248810) (lf 999900283352629284) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 9150620988537844842550) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 7674737322161552801800) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121139288) (lf 7453340386469849055280) (lf 8121139288) (lf 8121139288))) (node (node (lf 101715631349897) (lf 9150449835259330035736) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 1116998268758130752) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916741) (lf 8781650055176219508748) (lf 14295916741) (lf 14295916741)) (node (lf 3162407) (lf 8781587038866296668234) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 1026915279751938092) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389105) (lf 134699301928968) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 8191291202118238208026) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835717) (lf 864793387331960843) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 9150593965840568942644) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 828744803935240200) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927759) (lf 6494019617145101828134) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537345171) (lf 1117018059967332363) (lf 10537345171) (lf 10537345171)) (node (lf 16040452267) (lf 918836586081779770) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 7010456379322219577356) (lf 14027448519) (lf 14027448519)) (node (lf 17249018081) (lf 104465953390654) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 9150566928849641881624) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 1026943867054456904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 7453277321781414592534) (lf 53332287332377) (lf 53332287332377)) (lf 3211583))) (node (node (node (lf 11074117765) (lf 864785690750451723) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 134702523744288) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 101165807894560) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 981890281211904064) (lf 1187979) (lf 1187979)) (node (lf 10994520702000933650442) (lf 8412580088802280210486) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500821782538) (lf 7674566185375712411656) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 811059) (lf 855775194571587622) (lf 811059) (lf 811059))) (node (node (lf 810733705035399300) (lf 8043555118842196099096) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953460911) (lf 1116994970223247418) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 828755799320117260) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178765) (lf 999910180299456586) (lf 3178765) (lf 3178765))) (node (node (lf 10805813403) (lf 8043600157037493141532) (lf 10805813403) (lf 10805813403)) (node (lf 16711688377) (lf 8412724216084984234060) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 7674755344256643710998) (lf 122610245066955) (lf 122610245066955)) (lf 3244363))) (node (node (node (lf 9739988966106397196292) (lf 819754097556504628) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 9150422829054728552500) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505150531) (lf 134702523826218) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 8781587015776552484896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 126450682888203) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309604) (lf 8486457137089800208438) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388872717) (lf 882806691161735176) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 7453340383171314171946) (lf 2007253) (lf 2007253))) (node (node (lf 6715326495144419672198) (lf 8412535036313332006936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 954868681635692608) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 7453340366678639755276) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 7674755366246876266558) (lf 3293463) (lf 3293463))) (node (node (lf 10805829787) (lf 981870488190664732) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454618) (lf 9150611997831264501844) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025195727) (lf 7453223280784909303834) (lf 123710025195727) (lf 123710025195727)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 981868290979348504) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 7084387488397454164012) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309471) (lf 1117019159479058534) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589668560) (lf 936849887898239002) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42334217674757) (lf 100064886849590) (lf 42334217674757) (lf 42334217674757)) (node (lf 12282355879) (lf 9150503893848021368884) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276964839556) (lf 134703462678598) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941733) (lf 7674701308757696561188) (lf 1941733) (lf 1941733))) (node (node (lf 7674638256168252833928) (lf 1035947767908483083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 8043645209526441345082) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 8191264170624869285896) (lf 1695823) (lf 1695823)) (node (lf 17249018103) (lf 7674737344151785357360) (lf 17249018103) (lf 17249018103))) (node (node (lf 50031738724379) (lf 1026904284635660312) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 1035940071326974024) (lf 101717107957911) (lf 101717107957911)) (node (lf 14161600663) (lf 828750302432985110) (lf 14161600663) (lf 14161600663)) (lf 3309863))) (node (node (node (lf 1089541) (lf 954848892238331932) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 8043699245025388494892) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744817) (lf 1103478675124649996) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859747) (lf 738678305724858400) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 981886982677020730) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351817) (lf 1035926877858742324) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 7453277330577507614758) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474323) (lf 1117019159478976523) (lf 14295474323) (lf 14295474323)) (node (lf 1450033) (lf 8486457139288823463994) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8191048000041778364428) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 909834889216999492) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 9150593950447406153752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526455) (lf 1035953265466703944) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 909828289865531414) (lf 66526963769417) (lf 66526963769417)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 954857684640038923) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 9150620983040286703660) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 1103489671851704356) (lf 13356277955) (lf 13356277955)) (node (lf 531485236082262086) (lf 7674701306558673305632) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1695889) (lf 1035933476472012864) (lf 1695889) (lf 1695889)) (node (lf 11611234467) (lf 1026920777310076982) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 738665111585325064) (lf 13893214411) (lf 13893214411)) (node (lf 2007267) (lf 891803991590617126) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519223940) (lf 6715425574329711493144) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953460881) (lf 1026926274868215872) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 7010555458514021908492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293453) (lf 1071971072872398928) (lf 3293453) (lf 3293453))) (node (node (lf 87971467575436) (lf 864776897878818844) (lf 87971467575436) (lf 87971467575436)) (node (lf 1531963) (lf 9150621000632472748108) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 936831191771381782) (lf 122060489244874) (lf 122060489244874)) (lf 3260753))) (node (node (node (lf 9740205143287027277830) (lf 98965106786356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 8265006135112823734324) (lf 11611185285) (lf 11611185285)) (node (lf 55531042054213) (lf 1103490772168654896) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040039) (lf 828753601907441700) (lf 2040039) (lf 2040039))) (node (node (lf 2214731785) (lf 136348770959432) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 8412697182392592056374) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 101164197281800) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121147495) (lf 8191264189316566958122) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 837753098406936600) (lf 48929945346057) (lf 48929945346057)) (node (lf 6863008549520194945170) (lf 8486484164185122619456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 7453367388276404027404) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 8191291221909447508030) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 8486529180390187106332) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 7453232287984164061210) (lf 14967070927) (lf 14967070927)) (lf 105562176487435))))) (node (node (node (node (node (lf 155653) (lf 702645114081869848) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 8043591158634331406380) (lf 14966841503) (lf 14966841503)) (node (lf 4362592311) (lf 1026940569324912730) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018337) (lf 7674611231267590848538) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1138699) (lf 1035926877187244043) (lf 1138699) (lf 1138699)) (node (lf 125906229502117) (lf 918833285130944564) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 134703329247300) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906660523) (lf 7010555471708161441828) (lf 15906660523) (lf 15906660523))) (node (node (lf 5436219409) (lf 1117004867103031372) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 8486511180285328752694) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 7453340364479616499720) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 891813893100847152) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 837753101091291160) (lf 12416393367) (lf 12416393367)) (node (lf 434212) (lf 1008911877164236864) (lf 434212) (lf 434212)) (node (lf 14698569923) (lf 8191264172823892541452) (lf 14698569923) (lf 14698569923)) (node (lf 3211553) (lf 909834882774548548) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1138823) (lf 1116976279800709144) (lf 1138823) (lf 1138823)) (node (lf 123705863954585) (lf 7822284272944942678060) (lf 123705863954585) (lf 123705863954585)) (node (lf 864796144030826654) (lf 1103478674856214536) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 8191210137324945391642) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136398098442) (lf 1008906378532012043) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637157) (lf 9150539922645040398388) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 134705073340504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906480301) (lf 7674737337554715590692) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269907) (lf 1035951066443415563) (lf 1269907) (lf 1269907)) (node (lf 7449600047) (lf 954865381221662778) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7453160222693544607756) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 936845485422542896) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897477251082) (lf 918817894384107544) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 100617327796375) (lf 1035944469373550664) (lf 100617327796375) (lf 100617327796375)) (node (lf 122059885166742) (lf 7453223278585886048278) (lf 122059885166742) (lf 122059885166742)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 85769423388683) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671490523280) (lf 8486457131592242069548) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 141300197630113) (lf 134699570364428) (lf 141300197630113) (lf 141300197630113)) (node (lf 55531914428452) (lf 7453277327278972731424) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 90119) (lf 1116994971498381370) (lf 90119) (lf 90119)) (node (lf 828759099600830600) (lf 8264979114614571089974) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 7453178234893030866952) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129789599792) (lf 936849888703545382) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12147957893) (lf 702645109585575960) (lf 12147957893) (lf 12147957893)) (node (lf 62125695672337) (lf 9150566947541339553850) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 8781370831999322030092) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 909835988728627270) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1116976278525575192) (lf 1286173) (lf 1286173)) (node (lf 136901614297241) (lf 136347495825480) (lf 136901614297241) (lf 136901614297241)) (node (lf 12691900407449987383320) (lf 7453340372176197894166) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211591))) (node (node (node (lf 581639) (lf 1008900883859898412) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 8264961099116549947444) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 134702523793446) (lf 14161600707) (lf 14161600707)) (node (lf 16577847527) (lf 891800693055733792) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433735) (lf 1116998268757737483) (lf 1433735) (lf 1433735)) (node (lf 12550758563) (lf 8043699250522946633782) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 747672310840082440) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 936839987864404006) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856673923078) (lf 810731503327019032) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557187603) (lf 8043699256020504772672) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 882806691430170636) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 7674728344649111994430) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1116978477548503068) (lf 6375612447) (lf 6375612447)) (node (lf 34088820228122) (lf 9150566961834990714964) (lf 34088820228122) (lf 34088820228122)) (node (lf 1826911) (lf 7010483408616565243930) (lf 1826911) (lf 1826911)) (lf 3342681)))) (node (node (node (node (lf 155659) (lf 819738704393715736) (lf 155659) (lf 155659)) (node (lf 53330676293663) (lf 7084369473998944649260) (lf 53330676293663) (lf 53330676293663)) (node (lf 96111964126363120197550110) (lf 8486529217773582450784) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332622901280) (lf 7453277323980437848090) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 614411) (lf 1116991671687872523) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 1026919677798449204) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 16443179096) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040681643) (lf 909828290805055524) (lf 16040681643) (lf 16040681643))) (node (node (lf 14026940557) (lf 1035944469373550603) (lf 14026940557) (lf 14026940557)) (node (lf 1062944631225090188) (lf 1026920778115612726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 7674728314962298044424) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781943) (lf 999900284157935664) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 8043645190834743672856) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319140) (lf 9150611986836148224064) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5906276434) (lf 8781587004781436207116) (lf 5906276434) (lf 5906276434)) (node (lf 3178789) (lf 8191291226307494019142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 819740903416971292) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 918828887084433452) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362584112) (lf 1103490769484300296) (lf 4362584112) (lf 4362584112)) (node (lf 1876195) (lf 909811793030365210) (lf 1876195) (lf 1876195))) (node (node (lf 112711552868493) (lf 1116992772206690358) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515687) (lf 9150566944242804670516) (lf 1515687) (lf 1515687)) (node (lf 15503777987) (lf 630578720528236552) (lf 15503777987) (lf 15503777987)) (node (lf 62129856897071) (lf 8191264186018032074788) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 1117015862219309152) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 102262098165818) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 6272586616372495335436) (lf 7449731143) (lf 7449731143)) (node (lf 7919747134) (lf 891817192172601406) (lf 7919747134) (lf 7919747134))) (node (node (lf 120407194837147) (lf 9150539907251877609496) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 1035947767908483144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 7674593214670058078230) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 810742500255236140) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 8412697176895033917484) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231053472) (lf 134702523695130) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906676933) (lf 891813892027105312) (lf 15906676933) (lf 15906676933))) (node (node (lf 385055) (lf 954868683447631936) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 7822284278442500816950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 7010483398720960593928) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 7231979452087373643814) (lf 974931) (lf 974931))) (node (node (lf 14295474309) (lf 6862963498122637312024) (lf 14295474309) (lf 14295474309)) (node (lf 11216124835161333678096) (lf 9150593969139103825978) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750412361) (lf 6272640659568023879692) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260681) (lf 1071965575314260038) (lf 3260681) (lf 3260681))) (node (node (lf 17594132414476) (lf 8043591149838238384156) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711622837) (lf 9150539935839179931724) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083866) (lf 7674737329858134196246) (lf 51683154083866) (lf 51683154083866)) (lf 3342663))) (node (node (node (lf 1630343) (lf 1116987273641295879) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 837768491569725492) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 1103496269055787046) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 8781559994178788212768) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695919) (lf 123151745351691) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 8043735279319965663286) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 7674638242969750470664) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108019663920054450) (lf 891813892698193962) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282175639) (lf 819738699897421848) (lf 12282175639) (lf 12282175639)) (node (lf 12148170915) (lf 8265096213702441074752) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322190992) (lf 999900281742016524) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543))) (node (node (lf 4228112407) (lf 954848890426392604) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 9150593983432754987092) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087631) (lf 6272631660065350516762) (lf 6376087631) (lf 6376087631)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 83571943997464) (lf 548883) (lf 548883)) (node (lf 53330676293657) (lf 8412535047308448284716) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691372719) (lf 1117015860944175200) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025113761) (lf 882806692369694746) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1663115) (lf 864791188308672523) (lf 1663115) (lf 1663115)) (node (lf 11745419427) (lf 7822338320538517733428) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 1103496271069052996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857723052202) (lf 1071957877390688292) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 11879587985) (lf 1008926169741606923) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 1116992771199991862) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 891787498916200456) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 991350) (lf 7674701315354766327856) (lf 991350) (lf 991350))) (node (node (lf 828750302635278472) (lf 918817891968155672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 65425170161703) (lf 954875276826345544) (lf 65425170161703) (lf 65425170161703)) (node (lf 134154714497220) (lf 6272586621870053474326) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211559) (lf 8781650089261079969866) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 864776899690758172) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 1035922479140896812) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691389089) (lf 1103503963624030216) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 999883785980543002) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552966797) (lf 864793392365174842) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450149) (lf 8486529193584326639668) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 7010438362724686807048) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927727) (lf 828755801064947750) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147957907) (lf 1117018061242564708) (lf 12147957907) (lf 12147957907)) (node (lf 12819226791) (lf 9150503897146556252218) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7453178237092054122508) (lf 14966989007) (lf 14966989007)) (node (lf 17249018049) (lf 999903583229689918) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194820755) (lf 8412724187497681911832) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288719541) (lf 1035951066443415624) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426865737) (lf 792716003695263766) (lf 66526426865737) (lf 66526426865737)) (lf 3244351))) (node (node (node (lf 13221601413) (lf 94562832187399) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 1008900882047959084) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1103473179177041956) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 999900283084193824) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 1008911876090232843) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 9150449851752004452406) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175256455500754599946) (lf 720650713075810312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 7453367402570055188518) (lf 679987) (lf 679987))) (node (node (lf 954848893111255172) (lf 8264916047727113371672) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953460909) (lf 918839882200711232) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 7010528436916257636364) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195149) (lf 1071967774337515594) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 8043618171436002656284) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184537) (lf 9150593979034708475980) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 909809594007109654) (lf 122610245066907) (lf 122610245066907)) (lf 3178833))) (node (node (node (lf 79791760533807327459983364) (lf 837768496066019380) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565667) (lf 864790089333997620) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021443) (lf 1103492970789290026) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 999887084515426336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 126453166161992) (lf 2214731789) (lf 2214731789)) (node (lf 26391299309580) (lf 954863184077553718) (lf 26391299309580) (lf 26391299309580)) (node (lf 43985633099844) (lf 891813890416492552) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007221) (lf 7453367404769078444074) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 819738702581776408) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 9150539929242110165056) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 7674701295563557027852) (lf 6107603027) (lf 6107603027)) (node (lf 3326231) (lf 909831584239665214) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 104466155389082) (lf 1035944470044786772) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025195679) (lf 738675007189975066) (lf 123710025195679) (lf 123710025195679)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 1008889888743620632) (lf 1138821) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 8043618180232095678508) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7084410014100092207262) (lf 1103458883646619656) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709957996704) (lf 101165405241370) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 42334217805837) (lf 918834388870463542) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 8265096207105371308084) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1103503967784779846) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 855774095059959844) (lf 1941709) (lf 1941709))) (node (node (lf 1204243) (lf 119854284357643) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 8265006138411358617658) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8781559980984648679432) (lf 5436465227) (lf 5436465227)) (node (lf 17249018041) (lf 891809489148756016) (lf 17249018041) (lf 17249018041))) (node (node (lf 50031738740763) (lf 1035911484024619032) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 112157702848584) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 7010483406417541988374) (lf 16577716423) (lf 16577716423)) (lf 3326247))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 9150503889449974857772) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 141300197744801) (lf 134702523580428) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 828753601639006240) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 1008908580441292858) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416589961) (lf 9150620987438333214772) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 675614716802023432) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 855785095410728998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295670931) (lf 1117019160754192486) (lf 14295670931) (lf 14295670931)) (node (lf 35737416622125) (lf 954865383100809274) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 8781343810401557757964) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 936856486981271620) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 8486529178191163850776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719513) (lf 125351842578504) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287234073) (lf 936849887629803542) (lf 53332287234073) (lf 53332287234073)) (lf 3178821))) (node (node (node (lf 1105927) (lf 954857688331354156) (lf 1105927) (lf 1105927)) (node (lf 12013887651) (lf 1116987273641852972) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1103490771363348516) (lf 13624713411) (lf 13624713411)) (node (lf 531485236082262054) (lf 855771896036704288) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1302667) (lf 1035933474257109003) (lf 1302667) (lf 1302667)) (node (lf 12550774955) (lf 1035927976699035702) (lf 12550774955) (lf 12550774955)) (node (lf 120410282221763) (lf 828753600028393480) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 8191246172719034187814) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519273092) (lf 7084360455804573614104) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 864788446912544912) (lf 1035933474257174592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901283135817486237712) (lf 7453277316283856453644) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326221) (lf 122058139484248) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 9150449837458353291292) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1117004865827897420) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 8781587010278994346006) (lf 122060489244826) (lf 122060489244826)) (lf 3342673))) (node (node (node (lf 9731907717) (lf 98960878764043) (lf 9731907717) (lf 9731907717)) (node (lf 15369347237) (lf 8412580087702768582708) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 1103492971191943216) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040037) (lf 7453232293481722200100) (lf 2040037) (lf 2040037))) (node (node (lf 3288473609) (lf 1026932871938015243) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 8486484158687564480566) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 999900281473581064) (lf 43985633050636) (lf 43985633050636)) (node (lf 8121147447) (lf 8191291210914331230250) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233353) (lf 7527109335172172431384) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 981890279399964736) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7453376395475658784780) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 999903577189843006) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 9150611967044938924060) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 8486511200076538052698) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 7674593216869081333786) (lf 14967070879) (lf 14967070879)) (lf 126452897726475))))) (node (node (node (node (node (lf 286725) (lf 774702707851493400) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 8264952087519248678956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 9150612001129799385178) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 765696604954247194) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 106507) (lf 98963563118603) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 954862082686779444) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182403) (lf 134703463465030) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906463915) (lf 7453277329477995986980) (lf 15906463915) (lf 15906463915))) (node (node (lf 9731940489) (lf 981901276328181844) (lf 9731940489) (lf 9731940489)) (node (lf 792728653582860428) (lf 1008906379606097974) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 7674701293364533772296) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 909828291610361904) (lf 2040055) (lf 2040055))) (node (node (lf 88520954929289) (lf 9150422813661565763608) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622771) (lf 9150593972437638709312) (lf 12416622771) (lf 12416622771)) (node (lf 14698569875) (lf 8781559983183671934988) (lf 14698569875) (lf 14698569875)) (node (lf 3244321) (lf 936856480538820676) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 774704900767711243) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 8043645201829859950636) (lf 123708011454623) (lf 123708011454623)) (node (lf 860289795624386718) (lf 134702523547656) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 7453367395972985421850) (lf 6913040483) (lf 6913040483))) (node (node (lf 95117487743109) (lf 1008906381418037302) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368229) (lf 8412697181293080428596) (lf 1368229) (lf 1368229)) (node (lf 12027736546106405347334) (lf 134706147213400) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 891802892078989348) (lf 1957999) (lf 1957999))) (node (node (lf 1466515) (lf 123152819290123) (lf 1466515) (lf 1466515)) (node (lf 11879702699) (lf 1008908577555415098) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 675616915825278988) (lf 6375989323) (lf 6375989323)) (node (lf 17181868268) (lf 999895880608448560) (lf 17181868268) (lf 17181868268))) (node (node (lf 85232590957989897410068490) (lf 9150503878454858579992) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 116555749425224) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254830104726) (lf 738672808166719510) (lf 135254830104726) (lf 135254830104726)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 1116978477548142603) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 954857686519414828) (lf 1335331) (lf 1335331)) (node (lf 869299194036617376) (lf 1103478675795738646) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6778552356) (lf 792721501253402656) (lf 6778552356) (lf 6778552356))) (node (node (lf 253963) (lf 105557948628999) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 8412553067204515938358) (lf 1400875) (lf 1400875)) (node (lf 396360752573235268) (lf 7674539163777948139528) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 62129789599792) (lf 101166210547750) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14295441541) (lf 7822122132363240767512) (lf 14295441541) (lf 14295441541)) (node (lf 62126769446929) (lf 8412724206189379584058) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523156041) (lf 828752500785184780) (lf 44535523156041) (lf 44535523156041)) (node (lf 3178761) (lf 936857586492899398) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 8043555121041219354652) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 8043735291414593568844) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 855766398478565398) (lf 1794139) (lf 1794139)) (lf 3227975))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 8412535051706494795828) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 1103489671985922086) (lf 15235342531) (lf 15235342531)) (node (lf 16040911047) (lf 7674755349754201849888) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695879) (lf 112155286896651) (lf 1695879) (lf 1695879)) (node (lf 6862972516324592599178) (lf 8412634131997808754742) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 7453250292487068925960) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 999890383050309670) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 9150395792063801491480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 8412634137495366893632) (lf 3959873587) (lf 3959873587)) (node (lf 123159329751244) (lf 909828289194442764) (lf 123159329751244) (lf 123159329751244)) (node (lf 3293455) (lf 882809986475393086) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 32438948806682) (lf 8412724220483030745172) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690034767) (lf 7453205266386399789082) (lf 53332690034767) (lf 53332690034767)) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 837753097467133963) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 819749695013699628) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405495) (lf 1026943867859796064) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332622835744) (lf 792718202718519322) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1155211) (lf 1116991672963498036) (lf 1155211) (lf 1155211)) (node (lf 10846928735012479320070) (lf 1035926877187407924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 134706147819630) (lf 125908377182341) (lf 125908377182341)) (node (lf 15235375275) (lf 936849888569327652) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715081) (lf 1117009264881107028) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693858444) (lf 9150611981338590085174) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 882780299661443080) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023607) (lf 1071957878195994672) (lf 2023607) (lf 2023607))) (node (node (lf 12416458905) (lf 8412580072309605793816) (lf 12416458905) (lf 12416458905)) (node (lf 1499191) (lf 1035933474928508992) (lf 1499191) (lf 1499191)) (node (lf 5704925252) (lf 999876089399148556) (lf 5704925252) (lf 5704925252)) (node (lf 3195173) (lf 999907975236354118) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 837755296490422283) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 954857684640268332) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362584096) (lf 1103492968507588616) (lf 4362584096) (lf 4362584096)) (node (lf 15369789635) (lf 8191264180520473935898) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293049477) (lf 1116992771199516683) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368201) (lf 8486511179185817124916) (lf 1368201) (lf 1368201)) (node (lf 15503843527) (lf 6051207670890045292552) (lf 15503843527) (lf 15503843527)) (node (lf 7584211023) (lf 936838888352776228) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 1035953265466703883) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 1116994970222919738) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 6493947545257412608012) (lf 7449862223) (lf 7449862223)) (node (lf 7919616062) (lf 909831590682116158) (lf 7919616062) (lf 7919616062))) (node (node (lf 102814874558611) (lf 8412697165899917639704) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 119854284357704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 6494019608349008805910) (lf 53332287332425) (lf 53332287332425)) (lf 3260721))) (node (node (node (lf 13221568645) (lf 819749699509993516) (lf 13221568645) (lf 13221568645)) (node (lf 3422904355) (lf 8486484153190006341676) (lf 3422904355) (lf 3422904355)) (node (lf 1153027619828400288) (lf 1103492969715548186) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906676901) (lf 909828290536620064) (lf 15906676901) (lf 15906676901))) (node (node (lf 647199) (lf 981890277923356679) (lf 647199) (lf 647199)) (node (lf 10994466657705893576714) (lf 8043645207327418089526) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99739700883462732043010058) (lf 7305631303900850290696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 7453340380972290916390) (lf 974899) (lf 974899))) (node (node (lf 14295670941) (lf 774702703623634968) (lf 14295670941) (lf 14295670941)) (node (lf 11879702701) (lf 9150611983537613340730) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434569) (lf 828753600296828940) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293449) (lf 936859785516154954) (lf 3293449) (lf 3293449))) (node (node (lf 1946370060) (lf 9150395794262824747036) (lf 1946370060) (lf 1946370060)) (node (lf 136901614280857) (lf 8265123241897275113548) (lf 136901614280857) (lf 136901614280857)) (node (lf 51683154018330) (lf 891795195497594902) (lf 51683154018330) (lf 51683154018330)) (lf 3162443))) (node (node (node (lf 1122313) (lf 1116987273641295883) (lf 1122313) (lf 1122313)) (node (lf 12148056227) (lf 8043618184630142189620) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 134701315194918) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 936836689329520672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7600842271574581133446) (lf 125353654517832) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 792708307113869320) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 909828291207708714) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 7822239225953552613400) (lf 12282159251) (lf 12282159251)) (node (lf 12148170899) (lf 8412670166292385923136) (lf 12148170899) (lf 12148170899)) (node (lf 123159329751184) (lf 1071957875780075532) (lf 123159329751184) (lf 123159329751184)) (node (lf 3227927) (lf 891817185730150462) (lf 3227927) (lf 3227927))) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 8486529211176512684116) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 6493992588950267789338) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 83572212432920) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 819749697698054188) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372703) (lf 9150621013826612281444) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345490593) (lf 891813891624452122) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1155085) (lf 864791193341919286) (lf 1155085) (lf 1155085)) (node (lf 12282290339) (lf 8265060178308352278580) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276495052932) (lf 134703328460868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129757540335786) (lf 7231979450987862016036) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14027071633) (lf 1008926172627337306) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 864793387868880954) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 7674755336560062316552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121139288) (lf 855780692129726512) (lf 8121139288) (lf 8121139288))) (node (node (lf 1269787) (lf 954846689523990552) (lf 1269787) (lf 1269787)) (node (lf 531458844581576742) (lf 1008918473160097864) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14967005383) (lf 7453178242589612261398) (lf 14967005383) (lf 14967005383)) (node (lf 3227943) (lf 999913472794493008) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 918820090991050763) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 94565516771372) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744825) (lf 1103512759717183496) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 8781650062872800903194) (lf 15504007331) (lf 15504007331))) (node (node (lf 6346382602072256233604) (lf 918836583665713163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 1026919678603984948) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 7305586267904576503816) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143398363182) (lf 7453250308979743342630) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295441555) (lf 126451354222603) (lf 14295441555) (lf 14295441555)) (node (lf 16040452263) (lf 8265096210403906191418) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7674539165976971395084) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 1071961177267748926) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073901723) (lf 8486511163792654336024) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 123152819290184) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 855785094336987158) (lf 48933972287513) (lf 48933972287513)) (lf 3277119))) (node (node (node (lf 1351813) (lf 94567328710700) (lf 1351813) (lf 1351813)) (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1103478676735262756) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 1071957877122252832) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302673) (lf 1008911878976176192) (lf 1302673) (lf 1302673)) (node (lf 11745468587) (lf 954863182198407222) (lf 11745468587) (lf 11745468587)) (node (lf 113813212455107) (lf 7305649318299359805448) (lf 113813212455107) (lf 113813212455107)) (node (lf 64877763379250) (lf 882796792335859750) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 954862087519273106) (lf 8486276976612030644248) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11879686289) (lf 954868679756546112) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 7453250294686092181516) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244301) (lf 114361558040656) (lf 3244301) (lf 3244301))) (node (node (lf 10537361549) (lf 9150422815860589019164) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 1026932872743518284) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 8191264178321450680342) (lf 122610245001371) (lf 122610245001371)) (lf 3211601))) (node (node (node (lf 9740205138888510980100) (lf 864790088797028363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436579) (lf 7822284277342989189172) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 134702523875376) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999717) (lf 1071944679627096096) (lf 16711999717) (lf 16711999717))) (node (node (lf 3288473613) (lf 9329049672) (lf 3288473613) (lf 3288473613)) (node (lf 24741830492172) (lf 9150539923744552026166) (lf 24741830492172) (lf 24741830492172)) (node (lf 360330306353922060) (lf 909828288926007304) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 2023543) (lf 7674755355251759988778) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768329) (lf 9150404799263056248856) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 8265123235300205346880) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 855760900920426508) (lf 1745107) (lf 1745107)) (node (lf 3162395) (lf 8191264200311683235902) (lf 3162395) (lf 3162395))) (node (node (lf 12819112095) (lf 1008892085954936860) (lf 12819112095) (lf 12819112095)) (node (lf 102816283967642) (lf 9150621005030519259220) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321423) (lf 6272640667264605274138) (lf 15101321423) (lf 15101321423)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 1035911484024225803) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 8264979109117012951084) (lf 106113677910173) (lf 106113677910173)) (node (lf 864796144299327662) (lf 1103469878763061256) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140752589668512) (lf 7453340374375221149722) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 8412670159695316156468) (lf 15503646887) (lf 15503646887)) (node (lf 43435608825923) (lf 1103496271471706186) (lf 43435608825923) (lf 43435608825923)) (node (lf 1941677) (lf 7453367401470543560740) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 1117012562409111563) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 8412580091001303466042) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 936823495189987336) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315284664) (lf 8191246178216592326704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738707987) (lf 83570400493592) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505339063) (lf 1117004865827602504) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966907031) (lf 7305631311597431685142) (lf 14966907031) (lf 14966907031)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 981870490002604060) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773784) (lf 8043735273822407524396) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115288670369) (lf 1103489670241091596) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531981545509) (lf 7453232291282698944544) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046286980775231620) (lf 1035930177937129530) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515697) (lf 1116991671688364084) (lf 1515697) (lf 1515697)) (node (lf 48933703852101) (lf 5903651732698609958920) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 882806693175001126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537345157) (lf 136348502524016) (lf 10537345157) (lf 10537345157)) (node (lf 62126769446959) (lf 9150539925943575281722) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 828750301761896460) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 107764488273988) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539944263818) (lf 1026904285441196056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136902151184567) (lf 1117018059967332424) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769369) (lf 101165136805910) (lf 66526963769369) (lf 66526963769369)) (lf 3195205))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 819754093060210740) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 1103496268921569316) (lf 14161584323) (lf 14161584323)) (node (lf 16040911075) (lf 8191210140623480274976) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433739) (lf 105562176880704) (lf 1433739) (lf 1433739)) (node (lf 102816082649251) (lf 100063074910262) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980291) (lf 7305658325498614562824) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 7674755353052736733222) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 810731500642664472) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 105560633049152) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 792710506137124876) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162383) (lf 130854232637528) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1008892084880998428) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 8412697198885266473044) (lf 32439015923739) (lf 32439015923739)) (node (lf 122060489179290) (lf 999881586957287446) (lf 122060489179290) (lf 122060489179290)) (lf 3178841))) (node (node (node (lf 10268778629) (lf 918833285130780683) (lf 10268778629) (lf 10268778629)) (node (lf 12148056197) (lf 8486367063997741006900) (lf 12148056197) (lf 12148056197)) (node (lf 55531042021381) (lf 1103496269726875696) (lf 55531042021381) (lf 55531042021381)) (node (lf 16644882660) (lf 828755800930730020) (lf 16644882660) (lf 16644882660))) (node (node (lf 5435957257) (lf 1035940071326973963) (lf 5435957257) (lf 5435957257)) (node (lf 130303739125901) (lf 981884781841825846) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 1071957875511640072) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 999892582073565226) (lf 974951) (lf 974951))) (node (node (lf 48380659310614) (lf 8043618169236979400728) (lf 48380659310614) (lf 48380659310614)) (node (lf 3557179428) (lf 9150566950839874437184) (lf 3557179428) (lf 3557179428)) (node (lf 1794259) (lf 7674737324360576057356) (lf 1794259) (lf 1794259)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 9150620974244193681436) (lf 14966579355) (lf 14966579355)) (node (lf 4362592315) (lf 1008926170815397978) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708908190) (lf 828755800259641370) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 9060614155))))))
set_option maxRecDepth 524288 in
private def p37148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36c469280fd07ba093401e82ed05a61e8c3d087a70fea1fe43f6874b0ec21eac3ad807300ee03441a58349013e028c107851b0a9e13ac6d08dd321db045c2b547b58642018c0f490ed207a1e5c3fa87b4a2833b0c1c98dba8eef1fdc3bb513f810e03dc1788043013d44f604881ff225144ee0fa80eea137426c1695139809e3eea89bc7010dad44d617880f7207544ce03182908107019c0415131820a1484068512f8eca0342896c1c50341435e03190d6a257046429980eea2530464893c53501dd41a683480a2a24b0924147512386a603ba890c6bf0ab9447e3e18746a23b017c046874521f5446e0e2823aa2331d1c03d51178a8616b288ac00700e5444e18d903ca2231f143e8c7f90fa1443e049832701dd1f1e08a823c8ec703443af87630fee1fd43a387c700ea0024251510d8982156a885c07b2213424c10e510583d2022488251078726411a882c11f07264232881c2d300260682880c03d014543fe84887a2a1f7147402f845721f543f602f90fb8976129287cc7d50ab91da63b480d0a1ef1e8c3fa876f21e543d6068875f0fee1d1c03b50f380be05dc0b150eb81ae03748754fd18c0e3f42878d0910fb143be3af80d08f3740fc14847738f361fb43b98166a1cb017c87250ed87ba1032825d04b0f4543ae28580b8a1d303ec873c05f00f5439601f8072a1c705dc07d8315208d438602f9036a1bf10ac1a650dd8c0e1582823c05f20ee1fb43cd828f0026001c823507780be1d3c3b99076a1b7017c0bb81648f6f1fcc3db505181a2414410e50d9881222ca86bc11f03ce022c1ee83930342058486ad06b0ef5415600c80d120aa1cf2869c7ed0f4d1ee60f480890f714346128830aa19f048c85047cd8f761f323dcc40d03421ee43f6877ea0d341a406850cd8ec203427e8c0d10ac23f443af50cba126085a864d0910ead058608f8160859b022c16650c787fe10b2862d06b0f0d430e3f987a4a183027c85fc7a70fda1d6a85ec08f02160c0484550bb846e188a3a1c7430fb91d9e3b380d0a1730d8c1c04ff785720c3a3cfc79f1fee0d22843c24d210e40f285bc2bf075542d615283aaa16708c422650b183fa109a857c367215b10241f150ab8212419a854c36307c5429e29b80eea14b150c2ff50a3820e1e4a81ac0d701ba40d2850c06904020e740b94193832610d4087823aa13f0d8c1bf509d859e426e06890550f4142663fb879ea12f05dc03950958fea1e5a849c78721231fd43a5508f8c02086a846c06101a21d8c3a0c7410ede059a838c7a120e20d2a7f8c04b1fe11d563fc8754a07340e41a5508b80a602da844c08b00c6093483c9087859e1e54842c7f90f41420e118844ea103018c83c50698ebe1fdc3a947cb81ee0bc41a54793811e012405b47458f9a1d0e06887450ed11cee3c9879b0e761d0c3a387cb20d141fe3b180d0a0d341a403b507d8fea1f1a83dc5ff0b4541e61268290a0ef01cc0028160a0eb027c1a490738eaa41c63fc87aaa0df0254836c53101dd41ae3fa876e8f631d0c3d8506980121292833c08f03b240d2832c7f70ed5413e030904ea0c7018401f80fb02ee40de03980d1206e1d1a830c7f30ef9417e3e18782a087410c3c9505d83ce058282dc335075d41663fb8792a0af1fe43bc47c38fee1f0a82ac7f90ec1414e3c18218a0a340dc3c141bf812206fa827c11f209b03443b1904b8e821dbc0b15049824605ca3b8c7710fe61e62823c16100e641163b590438fee1d1a820c7430f3540fe3cd80d10e861d9a0e1c091038540f6126828e838704ac0e1503b869240e606887a9206f1fdc3af503580a202da819c0d701b2109a818c6f90e5940be37f872ca05b0a047fe44218122070a20fc42101d2107a815c6f30e3d096e12c825b0dd940a60408194a04f05b41d7502581561462811c19b0395408637c872ea03f0cec216501d8e121bbc39a83bf0e3d406e37f872ea0333f8c01c50178aea173280ac7010e5d404e109842ea02312b4236500f8e6a1bbc1e9871ea01b08c4311500b815608bc0ed5009845a02ac0ed500786620b9a802c6a1091214422b8c69d09c214422b3c56701b615c2801c701080a0e5a800c01f006a124a7ffc389024e054a371c4630dc53ff637a83c707193fee0c0812302a53fe633086ec9fef1fdc3d44ff581ae036c2ff4ff380da1c2c2584ff180ce043c0c680829fdf1f247f6c7f30ee13fae2588fe98cc219ac3764fe786d60e327f2c0e101ce00e27f1c25304aa1bb22d2c70b0b4a01b429c84b09fc3043c0fa818704753f7e2a180ee9fbb1b8437385a68fcf1fdc3f34fdb830209160918154847f091406b823e9fb318547ebc5350add3f5608a835c9fa7156c3e18fd18fee1f527e7c32d0d791b8e04a853909d116ae2d586e30b493f3630c87269f97184c3934fc98a6a15bc06b85fe9f8f08ec11e8fc58e6e1c9a7e1c5a70b4a1c2c7e04fb9812a11747dc4fc18a663efe036845b09613ef6299856e9f77019c08980829f7313fc29884e89f6f16042c186eb0dba0e34144c28904ee00e238bc6fd0b7e1c5a7dac25705cd3ece36e8fb18d4a1c9a7d7c6eb0dc60f0414f83ae9f5b02c4391856500b214627d5c6f90e293ea609881bc9f4f1bf438b4fa58af615f401c4fa386861b227d0c36707fa0f827cfc257065e0a8a7cec34305e53e6e2a9855717a9) (ReplayFast.packedGroup 6 0x313c2908e2b0a161652771c7851c5b085c0be8e2c9cc3035c028808f02a640d405c838b212d1de6126806301160c5c03481e907ba0b4c3d187a10f4e1fd43fc87ed0e961e5c3b087ab0efe048c0b982030ef203f406890790caa3b8c2158e6b226214ac7338e631f8239a473090eb8082130c03b4ee38caa03ac07481e9062e0d2435982e9206a1af40e28f950bda06923bcc203024601440f48317185e334468d81012262034468b852b0bda34440d2859b038a055487585948bd7022c18b806919c237ec71f80fd03d20f74215812302e6035c1018ee30bd61fe43bc87a105a61cfc009912c8bd7017c3b0878501a217ac10e817d1dc1457e03d915d830243028adc2b91be545662868fcca2a704240479103038a02e405b823d04761a9439b87270db61a5a8a8c1891d8543060fa904980d241223a0c109011e02e405b823d0e8208ea0c5c18b2181453e03481f5030e05ca860c2c31e0d062e03d90c103161e4a8a6c2b71d05425e35283088f270b0c777418b862e022c12690970f26062c69a8de705da446e16787a10ff21eac88d418b849a0c5c0c58d671c9e449607b82ed038e450a88ad12505da359a0c5c24d03160bb417582b71a95062e0c5831701160f7416987a10ff21eac3d187f50f22446c6a080f72286012c88a514381160f7416987a70fda1d6c8818005013d446e18b911aa22b07146a0812302a60df41c58e39008609a23c9d115049a022c031831703d20f7416987a10f4e1fe43f687610f0a1dfc3c99103034a0474161831700d2393c0c181010856086c0b980d10406179c7a94793820e07143c982e9058644963d087f90f560c5c727911b820210ac1a45119859e1e843d387f90fda1eac3ad8349013e10a488d511585863862881c08b03d20f748a781a0a1833adc6fd90971c7e10ac08083dd062e430476150f781161e243c287f30ff21e943bc9102a183022c15b8e7d04960bac3cf82d2a12f01a40fa81872091423e86082d08e831cdc7d8407b80f61d043b950779d320adc797477385863cba3a0c7731c1a3aec7758db3011207a41ee811f00c60c8412683930e81412e74182b71ddd40f618b8eb71bf636ac6a8808b03d20f7408f82ed05a21e9c3f6877f0342071c7f88e3e8ee70c5c0d3903d1c0636c40f483931dde047c031877300c60adc8928e82a07b0c5c8258d97072609340458063207a1e5c3fa87a3059e0bac833cdf3056e3862825c24d01160c5c1ee82d30f461fd43cb8063062e40f4161914082c307a4031839302c11dbe08f847180c2412a0d3c2c31d8501ee23881a71d9e3c4c70f8ef31a0a371403d817b1ee901ee08f81e701fa0934044831500c601ec3b790771cb11dbe084906705d21dba03dc05103ce03f41268089062a018c0e281d91cb21dac872807300f6422c74c8041021a02ac7b18f7309763dac22d865109291dae08f81e70e8e1fdc3b590f2a11703f403d9087059e1e843fc87610f0a034410c851b0c0215342b78f72a10f03f403980411ec601ec04782e90176142c7b984c51ee941de83b9089059e19543d187a10fea1fe43a587610f5601cc03d80d1069601042509152a0ef05dc07e8063011e0ba41758e9900a602dc0868f7302c63dd43b584c50fee44626ecc037006a0a2c802815a8efb44c429086070ebe1fdc3c187d5043a0d0c2af476fa0960b3a357c08922a1069e23881a71d763adc6708dfb1b56022c1ee81e9023e127c8a086af03421dbc71f90f701160c5c169824b0ef70ae473e476f838a017c18b81090e7e1e8c3fa876f22991cfe045808f05a60b4412582e9211639f2357c0fd00be0f7404583170ef61df43fa87f30e961e9416982d1000e0ba485590971c7d127e8a181e901fa017c1ee831702c21dac3fb874700be022c83b87ed0f4e445416942918bda42320d3c471011e018c190849f22820e4c6cb8db3197236c404481e901fa0f7412682d30f461e843d387f50ff21fb43a587910f2e1d843c287ab0efe0a4406886550a36069c2e3873f1bae421c6d0842b21be0d2435782e905d637646d286bd00a6036407480b70bfe07148475087821207e4843842922af07648aac18f0475421e07e83210692372e17490aa8e7f03f406891310a56374c6e58fc11b92010403b84c31ba9069e07e8089034e069408e8005038a01cc0ba805102a60df41c58da505d609a224fc32100c6127c6628e0d1c06365c045824d03da438c81e8de70f2e1fd43d190ab05d20b3a238c4710e7e421c75d8eb719c237ec6d58d51062e022c1ee81e9023e0bb416887a30fea1dbc02f914d82c6450e0bd8ee0a10f0e4c8a18d968e7f11c48438471011207a424f8ebb1d6e33846d58d51062e0f7402f811f05da1cfc168449f83d202240318321093e3bac6d983dd049a047c3a0c2d30e7f1d043d1449f8642018c044849f07ba093416987a30fea1e5c81e449f864207a48a68db088e33b3c7898e1f1de634146e28d7300c60c54044824d01fa079c08f803d05da0b3c84487a30f421e9c32a87f50ff21fb439f874b0ec21eac3ad801900ee03441a580a308e2127c8a9c54f1ec63dac7e08f72a10f37ec7068d351c06018c190808705da421a8a8c1a7229f430c169514d99ce03f4823914b82f63be28a4c5ff228f15fc2f051458d3e0c2a861d0c30ef9450e0f4808900c60c841c98db31972)) (q (ReplayFast.packedGroup 6 0xeca2a6c40d062a127c031807b071e022c1268dcb0ef2341470f8e5901fa1fe40ef8f6b1b8a1e543cc9041210a1e243a78767059e0bac74c816d00a239f40e2874b01fa421c8738219021a15347b947b385a642143d94779849a0c541c78f6b0f2a1e64842878905a60b3c1ee82eb198a379c6f980fd08561fe40f18d970ef239f40e28e2c9cfb048c02987a702a60e2c6ecc70f0755372e1c7824d062a3dac3ca90851b960b3a24fc40d00f60e3c24f87b99e263834775831d07ba09343c9c2d307631e8c84a828e87530ea437283b0893f127c3c9477385d213ac05d449f881a0c5403d838f049a3dac3ca908505a60b3c175877307ba419a206c07b071e37ec7678eb71d760f7418e81e9081a354417680f705a21e8c3d2908521a6424483587b70f561d6c7cf8429085638fc761818f093e338401e87f5013e071439f8dab03ea08ec08b8edf0696154c03b473f823e059a24fcd5101ee3adc1768dfb207a0adc7f08e7d038a092c844440d9bf63b3c0f48eb7063a0f7475d807b071e023c0d38ce1093e36ac034908b1c7e10ac20687b3210a014409182d305a2091c009824b05d200e43dc8e7d038a1cfc05f810d1bb20e2c761508b9bf6127c6d591511bf6127c6d581f503d20f740ec8109063a08ec39f84290f4a1edc206508780be421a3bec1050ef90a460f882909deb017c77a45eb862617aa844c31d228537660118dd8a0eb021c83a5079810e44d2834c08720d11e6e031879a9fd701b47f550638a4a447239dc0650e7541760f090628b4b16942d35035863a440a815c0ff2219401e29090dc9fff0c5c86f4fe7864244127ecc06d22553ed60f090f28ff3078487147f78a3e43f23fac08722011fce18d908880ef017c03b407380be01ca03cc05f00f101d602f8074834302240d0428f80c60a3a051c08701450b3e04582ce834702240d144a580ca129204fc087013d134604684d08947019425144a980ca12a2253c065094d069604481a48527018c149416780c2059a0b1c06102c505960308164899f023426744d3811a134a050c0870141029604380a48fe3155427a42d381160b4a26ac08d09a90b4604582d08fc31fd43f047918fea1e423f7c7f721dd1f963fb87f08f9f1fdc3e747bb8f761fba3f1c7bb0fc91f763dd87dc8f831eec3e047bf8fe61f8a3c4c7f30f1100663fc80188f1f1fe43df473d8ff21e3a00cc73d00313ea607d805f20f13e7e1ee81e9063a10327b5c06322253d8e08f806120b93c8e1c58057031e054a0c9c1f703253bee383902a8fdb024c80347a780ae3ffa3d0c1131f791e7e08b8fd889d3025427440bf811e02fa05dc08f01750a8e03582a285cf024c173479781263ed2258c06d096105ce03481728173023c05c40b7811e02da05ec08f0179194e37886528b2b1bcc2ca438d8dea0e3238fc6ef0e3d1dfe0488fa8837b02440de41bb812206ea0e0c09103811d860c290ce83171bd47f340d180d63e7a03dc07b03163b3c7898e1f1de60c54044824d22ba396408080d11ae60bb40e382cf0f4e1fb43ad809f007a010c83b8d0481a33c4c8ae8e591c3e077c77980890ee6341406881851e5d17ae3cf82ce81a3048c0288101049a0c54031806902e6035c1018f7701a20ba481a81c50bd61d2e0be8f748bd70404845874b0fea1e1c10c86051ee90346126831500c60b3c84487a30f4219543fa87f90e961d8406891310a563dcc7b58fc11ec643ac7ba43958d421c9a0c5c07b00d2062c2f583951c1a33ac75d8eeb1aba02240f4805f06420f7412680f305a61e843d387f90fda1d843c2877f01a2048c7838efb1c8a071c0d2818502e6080c3cb8f22a11f05f410c4efb80d207d40c48172872b0c5c8ae83951bf634d47018de7010e0bb4126911a872b07a477d8063072a339c6ab8e4301fa00f421581c71c5e41e68658072872b018c0f48089062e01a41ee824d072a048c16981730f461e843d380d701d61fd43fc87ed0e961d843ad908f01fa034488a90c12206001403990792215430607e806301120714860910b007a0bb40e38077220213ac2a3856b1ccd442e6a0817d1b05430603190e500e600ec01e81530716352a847c31719a24494655507985da450a77dc089062e3adc6708e3f1aa20f7407e81c7007a0bb484745eb831601ec2f58e0d19d63aec775808903d20f7402f8321049a0b4c3d087a70ff21fb43b087850efe3c1c3b28e4501f603440c2812301f6022403481730406398479181c5034a1e5e2f3821902fa3c823b2c06903ea06240b9801f023a454a2f5c18b00f617ac7018eb719ce02240f480630f2e390c3b28ef9830a3bba77ac609098a442a771c63900711d96091806902e61d94717c17d1df11d961018efb01d6035c21580fd0eca08743028ef88ecb03f418b87870f121fd43f9874b0eca01cc89880411dee3bd43dac50b0ad51e5e860875f83123bba2f5c18b00f6457c2f5875f072a1de60c28e18872b0934031817501160c5c0f483dd05a61e8c3d087f50ff21e5c3b087850f5606147a88e4f19ee03ec215821d21be1ed483c80d10c0a0e54355872a8ebf061476145eb80d217ac031824d0ef233146f3812302e638641018e2f01ae048c028842b03c603f40458317011e39840e28ee30ff21e8416782e905d602ec6f9838b02b244b4068875f0fee1e0c716512d8aee) (q (ReplayFast.packedGroup 6 0x14408081df049a018c18982c30f4e05d468c8779208a345a889cfcb2291411676787611972047c6178051049a0c4c88582e9016e02ec0e2850d0f6a1c9c1ed9044a217093418984708ef3023c0458ce10c121d9c3f790d30f060b3c10c82e90ef11e9e03d87410ec20b0c65c87a7220705e468c4e7d86721af23d3c07b034e1d043b082c31972047c6178051011e04040ef824d00c60c4c7678e7d19c2345c3d381c50f6a0f6c84582cf05d202ec28691028f4f01ec0d382c31d9e30bc02887a69cfb30bc080831301161d9c86982cf05a60bac1ed8cd9208a39f43934ce18a36148428f85231a36344468e820500da338286fc5e702c643540d1508b83be1e943c48f23842e10a420f4ecf871e0e746d58cb88e83069c126808b00f60fec84580fd0e82437c3a0908b034e01ec88580d9022e03f412683131e463b3c7a78d6705da00f416790710f46434c848875b00ee154c3fa4ecf81fa093404583fb0ec23b3c8894f2381fa0934189911b1e454476039803d1acd446e0fb80fd062610d488c874700e6439c01e8d81098a360a88cc24d20b2426488ac28f05a60e3c1ed841ca2171d0484580fd034e0934189807b221605d40c78f239ace0bb401e8f22a21707dc1268e692216359c3b091139a4a44360bd8d82a21709340fb8e6921da352c15c8d66a187166c7f54e6981fa0c4c04582ed007a44623a0c7411c9e1d0403d908b21861d846d0817b1cd11e9e05b80b90f4e425a861c7412116430c7275105881a439a861d0ed057238e23dac1a121860b4a3d3c38b0f6a1e9c18283f7220741143934741a11603f40d3824d011601ec0fb81090e8205d485581d905d208ec21485eaa2033f8c14550c1a12201da76fc5411f7d1d060fb80fd049a0c4c3a090c100a6063c85581d905d23b7c16784290f46424487390ff821232247a890ef098a3d3a717c0fd098a38ba860d0ed031e3a323a0c1f7218232243a050ed81fa0c4c175903ca18304240fb843521d942fe37a86ef07b1422e0d3807b211642fc07b8cab0586359a85fc24d01160fec8608ecf1955422e84590bf02ea01ec0fb90ff185e1d0287fc10902ea43f602480828f270e743c950ed83b208ea85fd0bf01ee43b46a08ff1195543ce22984a4a1db422c03d8ff121d943be05c915904811ee60fb87b8a1db30bc0fb87b919ed43ae28680baa1c7387c7aa50cf8d3e0c2285fc1a7049a022c03d83fb217e433c86fcd411d9f0bb476750dd84024122867c24d0626430465582ed059e1e8c8359095051e0e3c8ae8cb92197079c08f8162a1830fec86082b71ace0bb4126808b1d9d43061fd824d085e022c63585eb05da352a85fc1a700f6422c126808b03ee042485581d905d217ac214823b031a063c67b508ba1163342838c31320e20b3a845c2c31c9d421e19c84229dc31f542ad4e3f8d3a1c9a6d5cf6b0ee23d8a670c33901dd1eae1fd842e8ef7194424b41a78ef638fc080807b034e33843d58d5105da071c01e809f0eae3b0c848807302ee1d846d547ab8f563b0a76fc31301160d242f587ad000e424403947ab8ec21eac6d54ed588b612523d5c17700a204043d582e90ed601cc87380411daa3b8476f9075821a142c05d4ee1898a3b82802c45b092d1ed6028815d02a602dc05f8033021a401414547ab82ee017c08081df0626022c83a800700820b3c76a87a3210a42443d590cd21ce0d2c28d854f1dbe04343da50758202419e0bb904b823e01cc3a390651f69411621b841ea07b092c01f8f23859e43fc0394ef98bce172a77bc04304963bae04f90bf059d11c623882ce98d7022c175824b0bd51dee03d8c6b1d860fec6a8877b01ee0bb4104808b04963b3e21785ea9d77118422f86ec9d0707ac3f74e7d80a60c1434e80ba9cc301cc8228f6298d731ac7614e2f8d7e148c2ae4e1f86721092635c07b03ee31ac3dcc18f0e811e4e850812d07ee107a3afc073081b1d1c1d8d06502c501ee03d840d076238347758f13049a0c742a3c3dd093f0e3c3c943b1893e103403d854707623bcc7778d571c8610ac70181c70ebe3a0c0f4838f0f72339c01e87f91f5236c40ba812300ae0e2c0ed81528f73355c721842b1c06071c8a6875f862a1d2e07b804305e241d22a3c07b081a0ec4701849f1aae1d7c779838f0f72339c777803d01ee07a4044831500c6387c3ca90410eaa1d3c3b380770a3638bc741874b014213ac2a390ed1ded38be01e80f720821d3c03b90590f521e5439e8755062a0924178826b0fea0d2c23c8e2d8aa613d270fc315071e38b23a5c1c50e951ee682580f7062a010c12482f1051e1e5482c87550f52027c1a481c508523f823afcef3075236c41c7831503d2047c70f828f02cf1e647f681668e97048c79143b1881a093418a849f00f60e3c1d88d3505da0b3c2a6c7a3212a3daa1d8c24d062a0ec416982cf07ba0bb46b9449f881a01ec1c787b9093e103403d838f0a9a380c7798ce703d21d2c72187f91b623be4717875e9c5b0a3c70fc2491b970ae47414779838a02da3afc38f0ff236c4779842b062a1de4147800704921d7c7d44779871e1fe46d88ef3085603f43cc90410f121d3c10b90e50ebf071473e8e828e9703f418a874b0ebe0c5407e874b18ea07d43a0c05103b21d023a5cef303d231d41c783a91b62411c0ba805103b21d0473083750e1e) (ReplayFast.packedGroup 6 0x3c8416983030f46421483590cd02c2146c65c806901de080c68d852f1b2e3472825c2bd1e5d3f9e7b181c51c4e0c6c126808b00c63ea46828cab07ba07a404782d30f46421483590cd02c2146c65c8fdf80d244ea7d4ce2706360934045806300f6019c7d48d7307ba07a416987a3210a41ac86681610a3634940fa818701de0fd44084fa98636093485182e9059e1e8c83583551fc20af479781611b753e7e0f481e71b893d8e713807b065a3e7c6558f631e413e7e18d824d1f3e35cc1ee804b05a61e8c83581611a4a060c0414f9f838a3e7a7aac1e903be3962790c1c51e0f014405b4ef780f60cb4074831b049a022c0318f5504823bdc30a8f071a0a347468d83dd03d214bc84d4f0780f60cb407482410c2a3f847cf8d731b0e3614692852f1fcd3bde03d832d01163bdc7908f9f1a0a3c1c68e4f9f869e428a77bc07b1b023bdc7b1c3030d293d561a8843f1ace428c67b4f21811635cc6c38f0787ba07a4291909a9def345c8518d809dd7189c3224eb781e600f40394ea98c2a0902743c429087e3e7c1c7915d228139a6721874700e6001400390349c870f7418e87772132390c00982d29c8b07dc21c832b1c05390e1ee81e90341389e7618e0d857e01ea701c4231bf710946f3c37107ed375620980ee9b930cac10291289b67081415b4db182aa0574093838c9b2f1af4675c6330d2d31d6304855a8327114c251407b832601ec783476b871e3daa3afc7550f0901ee0c9807b1ddd1d0675d84968bd700f40e38fa88a97150c73e4391874e0e8c37642b786723f7a0d3c62d0d2d01ee0c98e19072205d40d3824d062a01ec17682cf21a61d6c07b808b00c6064c3a081df038e0adc3b38c75014a011467b8f3b22723d3c2a590708723064c70c81a7049a0c5403d82ed059e434c3ad87a50f1203dc045806303261d040ef81c704321d9c63a80a50c02146c275854919ee3d3c089856880f7064c70c81931ace1d040d3819300f60e4467b85eb0d5705f47a845eb83be1d7c08083151b7608042f580d90ed517ae100805102020934045831500c633ac7a785eb016e02ec0e2850b1e76010403987470e9a1fbc3c4851b043218042b745eb849a022c18a806305d20b3c2f590710fe61e8c8428429212a43347b586ab071e438a675c0510202446c17480b7038a3d44262860921ce1dbe84982188ebf077c08083150ebe036406b876b821a3d3c8968f508ebf3d4408f805103be040488582e901761dac03990e70082131479d850b1e9d0e460838049072205d4041439183261d7c0c981a70e820e441748049020e02ec18a876f03be047c03d81010116018c7a890c51ea641341028c89020e019c047851b01de0ce47aa85231e9e1434889476f8e82069c0c981c521460ba41c8875f820e43f40c18dba8723077c18a824d0ede0b3a0c9c07b0722064c3af4ce785de3bda3afce0d1aba0b0c67580f3007a1d846d981e70ebe05ec7904c75807a03cc7754193872201ec0d383150326040463a8e031a6a093417682cf0f4642443b08d970586331401e817700e531d663a8ce71aae36c40bb8dc89b6300f40e381df02023ea403987470eee1d846d8811f0ff23e840d04ce7862a0934673803d056d339e3b08d2502ee43b415c8d4a98eb31d41618ce69b9713cc0504c7598ea372c0bc82c31a3131d663a8dcb85861d8465c4c75849a0c54161811f03be040465582ed038e0b3c3da83db0ef10ade08081c705da3baa0c9c1a7062a0e4403d8c751c0634d46f3824d05da03dc0fb82cf0f46434c848875b0326331401e807300ee1fd483881750aa639a408b8e2a83270adc0c98df3038a3bda63ac39100f61d046ab82c319ce31d48a58dc898eb0b0c67380f718ea37263b08db098eb00f403987b98e8e419486541a79bf6069c75b439180f60b0c1c88e0d19d61ee47228dc918e91d7e08f875e9b9305dc6e44c7581f6077c63a8dc98ec236ca63ec609043131d608f875f007e0ae474347b998fa1ee21c8c2c300f60e4463a8e0319ce03f43b08db103ce047c3dc8e431b9605dc206c40d21c9313e1b183e08f2710d40c487928ef31e8c845906b071e3d8a1c8cea9021a43e41268313058601ec1fd8c4f02021de466280510ec2365c0bb87f903c20e446e482e90176142c713804100e61d1c84c83e305a51de67548c4f21f201ec3bc8761209605f40bb8dd4a0971d8402881df021a43b46e482e90176142c89290ed0202412c15c8e9e9b930404086824d00c60c4c04582cf0f464214848906b219a01cc28d8005008215ac2858fb51b9144c621b8726a0970104825512d9dea131421490e722321d1a895c03709293aa6161807b189e3aa466287611b2e05dc876915a9d570d9c1f14ea9989e43e403d877903be040412680630ec23aa40bb8dd31d56449615c8da49d570c4c04582eb007e0b3c83887a3210a4244866854f00ed3aa615c90ed02023aa46d2876b21ce1314755511b8626022c16790710f46421484890cd0a9e439a881c0090945313e03d8741189e1ee46f350c58c0a08648628162a1f3069c6fd50538fde414a822c7ef21f13b3e019828a8f4f04e413780388ef31d040d3807b0ef2036406b81070f4e05d476783d108491e9e02887611972047c0ef824d06261e9c8818ece8f4f109c1ed83f70f6a0dac1bc81c502a51de603d81a70e82)))) (q (q (ReplayFast.packedGroup 6 0xbbc74c4ce78636093403183dd02c20b4c3d190951b5637122a4c115063608ec0e281d91af60c6c12683dd206a0b4c08f87a3212a15246928ce70562369271cc31b049a1ece21f87b31e5d383621f90ab03b2014418183011b621bcc2224291823e0a426f9d0351ee9375e0fb8e029af70ac46bd4dc59ba614846eb4dab87263daa6d0cf2f1e9e3d1428f81608d5f0cac1ae429185221aba3d9c3dd0f663a1a6bdcd7319ce3a62682c46708ca1bb20b0c08b063a0f7484d40c380f6030c090c2bf1ddd030e03d87b502423314079807b01860afc6b340c38242331407d80c301e2389c03d81610eca0cac028843903ee42ac0ec8d0522320c047468747007e43fc03c41618242331407f80fb1c4e030c03d8765049a42ac0ec82e906060b3c3d1906b212a3dac1c7915d02c2352c8a08f2e9a9710fc0c7823f217e3f320b0cf7302c2374a3b2c2bf1c9d11162228726893f09341ee849f0ec9347629984b09a2f15dc2ca4d1183b23472682c1f722ad336618190ea998b01ec16082bf19ed15361c7854c8bcf15d42e5412182423834777447184924394821828e87bf0da41c641219c4e01ec09083df08e2179c69a803d063609340398747213233622f3c4711c32042c21982b11be60cac18d8ce1207911c623881df03ba0cac18d824d198a179c6a0803d00e61d1c82c90991ed60b4c1c783db084d179e66282bf08e20774195831b0872179a662c4711c8a042c04781eb03be033c0ee832b0636331473580691a360adc6e4853f1cda399c731865909761cec84044719a22341423845eb8a421fba238c47107f60cec6b38e4f085a17aa682cd1108e20cac18d843903ee179e88c8747223911c6126831b0bce0b4c1ed832b086634146bd82b1049a0c6c2f382cf1b42022c0318d4b0e8e1d343f791190f12081471c84711b4a345c7564da1807e0bbc69290671a81352e8728073007a352a6bdcd0508660cac18d81f7223210741588747071e43946d58da49a23391418d8d110e8e093484c82cf05d20b4c1ed874d0f1241647b5838f057e393c0858051016e07147914d1b80d208040774d178432047c86f4d11a1ca0afc15a8e8c87bf0f7c3da807a99b30b3c1778df3056238623dac2bf1c310f7e0908e2700f60f7c08581150f6a35cc72c81c70636339c74c82b11e5d334601e84c109e632e603a87b7a19202823dacf55063609341ee85e705a51dae0c2815288e3352c0e38e38881b080c0b943df8242389c03d840d07be07a47aa84711ae600f4039874720b215267b5838f22b911c60f48f55063611c485543df80f6389c090840d06360934045806307be179c16983dd1ae600f403987470e921d3482c87ef0eaa1e247b5851b071e457472c81c70142086427586010a9215b47b945e78636022c03187a3210a424484a90cd00e6439c840851b008200f425086551af63efc6be43df80f6389c090840d0bce3cbc2f3815f07be1daa3bcc69d0d2d0f7e18d824d21ca1d1c82c90991ed64204169870307be0e622f3c31b049a022c03183dd1cd20b4c0e287a3210a42f48489095219a439403990e72102146c02084a10caa3a7c7df8ea2881b0c6c126840d1b8a0f7473482d3038a1e8c84890e500e6369401e85e6881b0c6c7cf904707263cbc08f840d0ed70ac474c45e7a17a3492238c2e9060240f474c41219c4e01ec09085e708e2035c088810b022a32ac66881c70ed6077c195831b049a047c3da83db084610cc67b4471858211c43b5ccb90ec233da238ccf7063611c4655876b19a2071c67382b119b11dae21981f70ed607148aa44718866047c0f3832b063609343db8cd108e21ed41ed8779059e3386174835c88e3047c0f3831b049a3c8417484708f6f079c19581f70ed607143db81f7011e30bc195851b19c203bc68b801b21dd3416100832b08660e7420e4cc583be079c6d047b786360934045806320fe1d9c84a90d322291dae0fb843906560c6c12681e7023e1ed41ed841d071e36aa090ce2706360934045806300f60484088810b022a04646628d0519a232ac7aa8d1707ba071c87b87b505a6390c10c8005210a1d4c86685490141048603d81210bcf331415e8e188243389c18d824d0116018c03d85e70ed63d543db8d111a0a33441ee903521ee0b4c09082190f4a421483090cd1df20692688c31b19ce0acc15e8e8c8f6f0c6c12681c5038e334472c804b07ba0b4c3d1906b0f2205846d0812303060acc0a98e3906fa010c17782688ed70c6c12687b70ed634141ee90d705a632e43d18fa922b91dae18d8ce720ee0c6c12683dd206a0b4c08e87a3212a34443b5914e8f6f0c6c12681c51a3634141ee82d30f461e9483587b702c23a1c65c81f51a3b060411d4d1ba0960c6c12683dd05a61e8c3d290950f6e34447438fe09a230af48a08f6a8bcf389c18d824d0116018c03d8f631dee3d547f38d05195633441ee90d7011e43dc1698cb904321e94842806920c243340d2851b0bce346c101859f01de3444196852d1a393f9e160807a9def3d8c713831b049a01ec77b8d0519560f7486b82d319721e940fa81810f6e0764743823a9def3d8c713831b049a3bdc6b983dd206a435c169811d1a4a1e8c8a78fa9a12a1daa77bcef703b23ea277bce2703b23bda7b1c07b1c4e0c6c126808b00c63d8c7f38f550582341465583dd011e) (q (ReplayFast.packedGroup 6 0x241e48385b1122d457e37a8726a2b7227c2d888a691af23342d888d6a2b3187c45ac5e508124082418c8b51062455e8ae9155811e02440ed51538b623e9a45ac8b522a3038406f80950126453e391914d9b2e1a5245ac0dd01be109c45a51438a8a1b2245ac8b522864574225514b8e0e1cd438f48b5916a452c46248b5a29a21d44498361005a03740b9815f0dfa0f4445a8398a29b00b406e83cb02e522d645a84051125452e01680dd07ae05ca45dc5e91175450e45a889301ba037c20e915d2277023c89d84052283358c0e38e48a27702442028e12a26b015405d512d8e4244a612e825f0dd9135629284570952444426a512788be15dc2495125811a149c3f7511f864207c483f511d849209a288dc051222944660bd8164a22b042c17d80baa22707f41f681baa21b07dc077510b822a07e407750ff9e7e13047ab50fd84a20b9a87cc6a91789437e03490dea1ef016c3a050ed868610b2362c3430d89338667084a2a1d71a6434e84e8a1c717143f18750a1bf01b42d54dab807a13bc05044d38b92133a18fc05702b10b4e33982a28343079c08f81a0801714a418f80f909de02843a990990f9e1344269800b002e36ac0ce82d2a1af024c19880eea17f1b8c85ec69d0d2542c61f5841ea14707dc212504d86561092825c12f084140f6030904c9df3016c01c42cd84960bbc1664ead8c6a1c343764e6386b21a94056830a92770c4c12582eb059d0d3635f834c89ef14e427b493787f624be16383f0924b103c1b883f0921b2434227491b8a863f3a40fc237103d24366e4862291ff189c32148f384f20e3246ec7350e4d057609281ba82af057400f8156910b0cc421248698af21652421c5430d79126e086856c879f3eac49d83cf0e66249424d890d11e616bc756891b126e155c77c873511ba021c308860b0426179442185dd0bb6075c3838d890b4614c427bc4630961126e24d8d16879f13dc1e78868903f188c30f844f1b92112a27bcfab12761bbc27b892f0ffb1a8c39344f791e63eac49d86ef011a021c39386a511fe24dc23c84f6879f23cc24d8fab1276412c49787fd121a0f3c84547fd9cc616521e7cfab127611ec2c890810b6e22141e7881e89373eac49d86ef09361ff443486a5207a126c3fe88690d4a3eac49d86ef0e4e249424d90a3121a122449787fd10d211bc4798fab12761cd446e89370aae1a9432382631ba61b24421833b016a0c3a851c49b0ffa21a4352846f11e6428c8448924a1473eac49d909b8dde40f639987268ffb23cc237849b0ffa243484489251f5624ec2c78575207a246a845c7070e3d42262d785908ffb01643fe80850912120c4979081110a04f401c836d010e022c17a82f704c63ff446e8343126d4206043808b20ef099c17b44f78aa613da24dc8ff08de023404384fa89231244011849aa0e3043405d506780aa141c22e8492a0973eac33e893aa08f0d841bf50438dd2194a81ec7070afe17c418185a309ba136425850358bd218327f3c4e106053f8636986409f530dac1fb4f9f87fe0f927cac087011639627c8c6a70e553dde38783ac9eeb16c43894f738e6e186a7b5c4890ca53d8e387816d07593d5616e83f69e5f18b43484f238462112a790c4e10bb53be6756857f12353bde387816d0b4d3bbe1af83809dc717a42e74e63811202342b985791cc53ab6044808d1b893aa61988422872b1bc41ca4ea38b1a1b343894e9f8d96190274cc46f0c813a1e318862f007139b62bc85da9cd706cc734c57f0bb9398e2e8891a845f08bc11080ee9cb30d0c17a4e4585ba1a4a71cc6f30e4d38ae16e83f09c4f0d8c1f34e0d811a021c6eb4df386aa11226ebc55509f1374e0448087039b084c0e64dc58aea17426ddc33107da42c26d5c08d0a521fba6d2c08f021203ba6d0c0550171360608b8ea89af71d543e244a5894a447c03b4d4b83f2045c8934ce78c661a42670d11f00e933166c386591af91ed602480b88f6717ec3d2c57f0bb51e4e0fd812b03751d9635285168ec317543bf475f813e1d7c10c454d825e0dac0dd454783f6127e0c28172860715fc2f885da834f04940f981d30375069607c804509e6028a090c69b034d030e0dd81bf0262176a03dc07b0242030c03d8e27034a331407d80ff01e61d9424f854702ea359c70690ab03b201441818301047e36c43798fcc8a8f151c2a68d348a8f0c6c126854d221a34943b0915d0a8e35ca2a6c31b049a42ac0ec82e906060b3c2a68d4a893f36047a7849f1ba605ec7c8449f9c560c6c3c9849f1ee51ace0fb82428d5715042364549816a076a148c03f00ed06960d2807b01860a4466242b18c763b8a148c2bf0d56393a0d2c07b0f6a01ec7138549034a0cac6eb41a580f6030c7138cc50a920ac415f81a503ba07d40fc8f2f0636093404583dd22823d4c1488dba834b045412681750476090c0e281d90c2a1ecc6dd915d071e3cbc0d28d67065a338484441a58636093403183dd03d2058416987a30f4a42548308293034a17b43598f948f67047c0bd8df28a930c6c12684390f650ac603d80c31c4e391408a81751c720ac42a481dd03ea07e46738f2e8a9305d411d81c51e5e093403181e902c240d408f8f4f1b4236ec290859f1ea50ac618d824d00c6022c2a481dd03ea07e46738f731eee14843b390d3059e0ba48558d730562) (ReplayFast.packedGroup 6 0x1e6a39dc73b22653a161b883f29d03114c25a84a29cff092473cc3232265383e2ca81589beb156c86087d89be3012408380829bdf3f942584ded8a8212c26f1c6330d3136be2838da388ba13a26a6c31901ee41fa2eac5d508411cfe0f3873e9a8f01840f787669a5f04240ea80b688d7160423586ec9a570354069845d00b200e2691c5d70dc533ae26c87b2927b123c02b865292271a243764909816a1a9428a490783b604942104905841e10ba45ac0a903b522c62bb88a78e1e1bb2451c70907861c7a44fc6d30705227638785a6913711e4320489383b6014405d488189c2145a439c6270c81219604e84fc90931c3c2d148019fc20e0238bc72309b61452381c5e90b951bf635280b50615178e202842e899702540498cea85971aa479b42c98892067e19d86c28137026c04c419d811e024c35182850619026e047809306aa09e4183409981321bf446291511125026621a80990e6e422c04c88750e2e178c21a88711092026c04a809302421a7434b86330cfd026e04a808f01260244482809d0242026c4398920813724d448280df01ba023c018801d11ae244c24c842708fa10246b840998bc61bf421a870310ca241446b892110e2200404a808f010a0074049802f0122048449a88811092053c447828b04ce37c46a38e8d1cfe06740cf809b01320b2416584ca910324140478091013a21ce0cd8d3090cb03840698095011e1a74415482d84ce0bca381c5e30dfa1c5c1b38913105a219404a80930d3a1a5c31286330dae1c0c49e4865812a02442b985750bc22482416c5e30dfa10d44828913125a03840698031003a20b447d485d8e6a3bea42bc5530d81213e04a80910bbd20ee2ab86c090631554305482d8ad2124c2a884771e791c5e2f188b10dfb1cd421a908a8bc710d404a86fd0bc61c5c8a8882d114e20ec4188303114520c60cd8819106120ee39b86f311ae228c0cd808f012234c404e8e3f113920d611b844e903302540498121011e00c400e869d1a45202e23e86408e2f1c5c4268875121220742dc8fa7114d1c5e43a814f217222022f1c08f0122178c41a88190e2e458c2f191588e2f202c38b88049017053c38b90b91015206641a883b0c0221348a98818907720d48a9883a909b023c0489162906b18040478091105a20d48ad889f109a458c406484d811e0244426820903b5213630685e5012a02442ef8ded114520d60a788348bc71bf421a83991cf2178c44f88d71146066c426884f038a180406e80d3012221cc406484f8de6023c04980911a72381c04e82ed05de22747078df50d3a11141598194909b16ec44d4831913a02740e745e38c0220c47d385e3119a241a2f1c095012215fc45a85e29063235c300839901c2037c06e8095012615dc2ff85a71fba1c2c414c6bd0d312026353872c8dfb213c404885d106220a437e885d1eea42bc0cd913a90631bf443a8f7510c9202642784351062235c430809110122134414819b1c3a170442b4873847a08446f1484d90ea1c5c43248319062050c414483191ae2334430443587a637bc21a883110e6213c1e391611099348e24b851690e70d540478093060e098c1e387150dfa427c4394435886a20c6418889290eb023c0488e8090630f1c43a843f86c20e0221ac399078e20c441a83c722aa10fc21a8d2b011e024c6978da3055a36bc1788d23072635326d7cdaf07263aca6d1c08f01263ba41788d549a5f0f1c8aa843f086a34ac0498d2f055a368a697c09501260ba400e802f1d0934ae1748095011e0074049802f1a560f746ad8e851a9134ae1748095003a024c0178d2f1a563a16090828a899b00b400e81528997132c26690549ab70bbc1758d5a9a5f023c04882ef05d634ba6a4cd4905da3a12740c23103b539e62d88ea29033206444f87171211368e7408da3072639e28a0c5750b19235e04a809111ad37be46288b106ce0f1c1c0888e9bdb15d42d9858c9a57023c04980911a5637b41768dee9c27098c84f48d78af21782418c02d003a10761e883c702a50e6620e80df01ba455c1cc916f084e00b406e8173030a452c424808f0122384c8ae9140883b45bc1cc9157106200b406e817301be107446b8185229d197e32f86eca29f453c424836707c6066c8ba8920a2ef066c7095175812a02442bf85e30bca40528a7c0e101be0254049914f2115235e01680dd02e6034c458818521161ccc8b3824111ae228a8b7c83122de225a8b8c3d7211545be1cc883122de1cd48b8516f906203740168173073245bc8b851738a8a1b028b8c409116145be1ea908a912f10241ff8896a2db18ac3765159905a454637e8714a2770254430830310c942b613c830c9bcb450470948d7812220b444b88a70336084c6f248cd86ce066c856487986ce21e21ccc0dd01be109c1cc487983360f8a415c56f0a290e668a8915722ba00b406e8173030a20c42258399029220d443c9161105521e61b3913b070221e241ad0b910e50e6606e802d22ce45b48ae8173030a455c4188399105a227c44b819b0aea072c2e682130bca187c453439982be0d9c37e88cd106a0ff41cc48cda27623342ba915911ae16328b6d15d005a03740b9818522ae228c41f913b11a545ae07080df012a024c8a651698bd217328b3c0950122451a8b2c03d00ea43243fa51638452076a8b0c3670701))) (q (ReplayFast.packedGroup 6 0x33a683e84a299cb013c04146fb8df61c5266fc3610dad335e32c8e788f231d5c3c8826a99ab1c2c33f4ccf8bae06f265ec6dd0db216b265dc087011a354265bc5750b1532761a18430927f185486f493983da3aba3b7c20b069101ce0f080fb02ee1dbc03948e385e2028a46fc6550cfd22b63a1855e90471da43dd85ee9027092414748078d52196a3ffc6e10b591fee3548405205d1fe637586e50b59017602e85e521bd153e25d8f5681cb13147a3405d8ff6039402e8d2088e3099c1c2405d896e12f42a7805d0ffe11c22a7d181192d11c625e84b70976328c7c387270c9a45bc8ba40e59a421fec02e806d00d200ac00d80e508e2130c2628f7f1e8e373464c82b902f6188c752818f0e4e0afc3268f1b092a1a94287880705e235fa238c06d1e923e2c64d84c112723e02072c7fb00d201b42a78dcf1a4211c430a8e6502ee03ec7a488ad10263e04020807300d201b46e786151cca07840bb80fb00d63b6c07280e30e9a1e2410e8429057e3c743fc842b071e462a409c54f0a8a11bc26348038d523d322a7c7fb0986348402e854f00da324c3ffc0d501ce38fc2b5454f81aa039c8c4856a88e3017407380d500da3e3c64e84c3098a3e0c8b18f8c80bb01b402e84710a9e1ffc30982bf1e3d1ffe03682bf1e36131478e4471897612f423886131b123d5a238cf5d057e3c9a02ec0e701aa01ac034805d01fa11c425d84b7097a1ffc4018f5d1f123e5c6ef82b90c3215ac7588e7509d6142c01f81e1232a363a401c73701ca038c03486170c2639bc6ed87f9071e0e4c2128f788fff3b9c3098ee488e301b4035854f08e23b743098cde8a9f3d247a584c50c263d1a238c471062a1ffc07e806d0a9e0ae4753454f82f613142a781ed220d153e399873701ca038c0368813084a40841e0882288e30c543ff80fd0e661cdc07280e300da153c401893f02f61314238838f072610944094803862a41747d588028fff01b40348dcf1ba213143098dcc8a9f0c5407e87330e6e033c2a788e311be1ffa471c73701ca038c03688e3127e05ec883847110260e3c212493f9f1e185c73248e380da01a46cf86171ba1237e18a80fd0e6e0394071806d00d210ac4098425071e1fe4238817d1b9d204e7b686131ee11ffe7d588e28a9f1ccc2a78fab127d1fee690806d00d2019c86f9193232e1ffc68a8cdf1a2632dc25f8d0b0572335c1248cbb0e6e1ccc30b82bf199e33a40bc8103102632f421587fb0a9e237a65ec06700da03940718d030782109265dc06700da30b449c47ffa32e019c86f8cbb1866347c259851f1a1e0ae466d893900d6019c672824900d232f407280e300ba1cdc3998617057e335467781e102060c543fd8d09084a0e3c147909520fe200c3ff86bf20611fee18a81e100ba0e4c215828f0ff640fa65dd19700ce437c07280e300d212e425a8cbb1a1a466439b87330c2e0afc6698ced02f2204c7d588e308560f042128d069027204c411842b204146660338c311273188c0c789390e4e19348b749398056006c49c519780da019c67a8cfb097233e28c9d19301aa039c2b5503985e240e28cac31504920bc483480a309421d5c84a9132a327348486f918923261a747e5519380da019c6198c2d096a30aa8c4d1810a1234847e590dea2df46448b7867ea30300ac00d86f30de2125a8b1c7270a1215aa8a7c1b31d0924e624b84930d4224e2821c5b50e313c9638790429db31b3c1c04d21915a24a68a78fab1251337e036806b1db6337c76c490f8f9241f47f6907f001a058a456c601115a460407380d500da019c487856f1a25338e37386e10b51243e07380d5115a15bc4874939804e006c8af8158921f46048a780e701ca01ac0338ce31a3e16ec8c989390cb21af469048ad915a12f438c890e9d5f0c848834d89857e3c92487c8ad097a46248c0914f01ce0354035856f1dca0ae4757803f04920afc79280fd062a243c411807308e20f441e0874722c64164899490f80d63b9418a80691bb6038c06a817502ee39bc11e8243038a0764214874b1b1122b68a791950b7616bc2de890f104605248ad888b91161c3c21f88aca32b460407380d500da15bc7c551938b7616bc48791918e16456a81bc03d206d46268c080e701aa46242b78f56a31301b48c080e701aa12f42b78f46a30712dc79e477b8056006c3bd518180da019c8c1918119ea13147a45181a31213142ab9180a31f1be4395518d89c21a428c5c4251edd46268c1914f00da019c8c485bb0b7a1824411818f199d46268c1806700da34528c3c5d70bfd461635280b50a311d163a284a8a307155c25c9181a29e1c6449f4e8d84923a328bfc457099d413e0f3904ea2fb099c32344a5a2f633d2003c017000e12928bdc4bb09823ce28bcc7470f86128a6bdcd7b014145d6015801b0c9a125a8b7c70722b5337e036806b00ce12e42628cdea2c7038c03680691bb63e2c1c986591ef2387c7cc513b81ce038c0368069227617fa8b0cda719b605dc71d515b80da01a48acc5770b51453e8a790dea2af1bfc8a9c6a90e55453e07380e300da01a42ff8707227715fc2d44cb399f605e4659416782ce0a4a860c1771ca9236e20288daa0ab101480a504386e20eca7f0c1771c993dd635182851dd3410c1c64eb380d601a41b483ae9d471d343e484bb0946002403a4e8d862a) (q (ReplayFast.packedGroup 6 0x4a4e2cc86eca51b4a3494152918b6216d42dc8998a51f1c04396528d8b6616dc5dc528b961216bc5705289a2ba3f0a943d28716d940fe81f8a93156616bc552503fa51240fc2dd8a86a5132a2c2da8a9ca50f16ec5ab528595de16d456c5283937626842d789ac9057023c04a80d301c220aa940c05d102949fe048802524e549f693783f0a4f7045c81252798c6209c432952778aaa155c54252758e021caa939c3f307ea024c93751558122024c1fa4e5f81a6037412191549cb7396c7bd86091cbd396e30286031cb549c672e8f790c0e3df2937c37706f200e2936c63104c149ae28b810d0add49a61f8868b0dd9499e2e086f8a4cb1bc41bb86310dd9498e15a8652a4c319f4605525f8e1e21fa92ec67717f9496e90d837ea4b31aa4360492f86e224ba92bcfab17d94956365872ca4a7155404e84f8a4a31aa4361524f8d5249361a186c29d4b00e41bb8ea4a4970bc41c252498bd2455a923c5e90e5d491638686370dd9490e21f8b08a483014408580b6a42f0dc490b812507ed48fe058848b0a3148f62448d16a4771ba41f8523986e222c291bc5790b2a48d622e923380b21252918c70b0dd948be1e091fca45b0a6431b8260a4570dc420c83f0a453101421652278dde0dc438486eca44b10941f843f986e20fe2911c5af244311ec2c5521f80b6125a90ec4770b5e32da8fec29f23f9486e1af83f0a433042405b521786e20fdc8f581bc9bf706f46fd83f4a42b11f48f852138e120efc1d552119f5627ba907c3fb203d483610a8610a4171c341d752098bb21bb2903c0e9047548161048430a26f0d8489b5203846e187a900c267208d45b6385916ca3ff0dc420783f2a3fb1c3443f42f7813a0bda8fdc053017147e610985e2a3ef043405c51f584c60dfa8f9c1971cd147c636a858ea3df09f4184516388ba458a6fdc1bd1bf547b6202872ea3d70dc420d83f0a3d30fdc8f3c3f103fa06f269ecd331a7a1ca469d51e58112021c0e74f1f9e3e16aa8f1c5310add478604a8fa50b2a11748efc13b007147761088610a3b703ac21251d987760ea28ebc12502a547562448594a3a7017447c48c980ba23228e8c331239f07f421151cd806a008c0ac51cb806610828e4c5810071471e38091c5880a1cb28e1c1ab03b547063858674a37f066c71351bd82da16aa8ddc6e70dc2168a8dcc3ad236f07ec09581bca36b11a42d151b3822e15ba8cec6eb233946c61fd872ca35f11bc2c751ad842607428d5c5750b1d43ae1aa90eaa3531c1c2d151a78e0e1bb28d2ca75080a297a8d1c03906f246862c186eca33f0aec08d519d8dca168a8cdc5750e0546662f49014a08b041482250ffa1fe33ea8b4c57522d1465e1ac830e91bb1bbc46e519581d2090a8c9c3ff169d462e1aa830ea31312348c3c2870ca54606354902ea2eb07cc077516f84c60e128b1c27d0ca521ee02e887aa23f16bc2d88bbea23b1c6c376510786aa111a875c27d061d43162ab8610a14304940ad508f84262e4a840c1f30481418e1ab830ea0bb19f439c458d8b1a1b5636a8380a07f16bc2d88a92a06316c42d989669beb03fc6fa475f81ea1d7a3d3c27f0f4d3bd60f290c482c307a40b04ea381fe3bd2403c6ff100d356e07f8ea29a93356c6a450078afe3bda6a6c0871a993ffe23c8872869b04141a64f9780c6447a7c7c0fb211d3e3607f9062856f023c15b4d898d3e3622471c04311c522c637988b09f0708ac30f4f4d807e44726e5c0f91b95334607c8cd09e5f040c8034ddb82023ffa267c51d099d37460ff8dd09b0307fc66742d3866e0b4a2a3c12b0a8d33660fc8d809263043466c47f581e61fd243ec69b1e5d17560ff85d48f2f1ccc84543d587aa452a3b0c1ff0ec10cbe197879689f713ec34d893110fa1a7c4358267010e022c17b886a800f196400349238366177a46cc1b3110f177437583f690cf02240458e2690b7150c429c33301dd13ee43e88d910a6221c391808d010e383427c89230a8a4034391887d110e23644298087011a383449184f90a8a13ec85d815689f70234043888709f2151427d846f1c1a248c34f87230112022c311859503f242ac2bc8ddb1a6a1a1c69648538d3e214c2f28887011202340438f9510ce13ec2e7846f08fa217c434885a90a71a7c34d885291b33d3443e4853810e022c429907711b13d367a68923110e1c8c046808709f23dc62a2861a9e9b383444348678d3e1a6c4334923810e022c34f869b10c641dc49148fd84621882443c69b110e1a7447e4887a1021a7c34e885890ff0dc41d5487d90fe0234043887d110e154c27c4f1f9092457243fc69d10fd1d8e3b180030022338278ec01109453c6e87586928e770dac1f94007800e1cea76ec05702b5251e4a389450b6a252a76dcbf708fa2f6a2eac1310ba90ade0338107056d1dc63b881648f6b041c3da4eb18096048c0c181549d5f15e42ee4ea783fe0572752c6ed1d7639e631b80388df31be438944cf88aa13b42674e6f87ee109a732c6671bd9377e09885d90841376e0e9877e9a2307d40848d109ba314ec8c34dcf825642826cfc69d0c72137c348449f8046117423583691c1d0e6e091839b093d363e10084249b130b741844d7f8e7a1e52690c055016d1e3e25f84f3008a03e428f84531d021f1483e878f0fb212042d9855a99db114c28f81a50eae) (ReplayFast.packedGroup 6 0x40ea9f0c05b26c1126e281849a9f27149c290852f1f254f7e1f986df1c7d4f766a585330b4541b60f98091022e41b2890c10522414f6e0eb81bca1eb017c87a53d98cda3efa740c52b1d014f5e28f8e80a7ab149422b84a29973130c2788cb884bf0b9c12f8690a7a718140f28f8ea7a304ac6c053cf887a1c9a9e6c62d0d254f2e2aa860e9b4f05dc6d353c99d8e0e4c79953c785d2027a860c6331c8937066e090c119f9222e264869091071c1c445870b0e1e220c37d843f1151220e37d8882a78b0f440ca4eb38e1e0edc75953c399ba196467a53c186ce0ff41cb53bf9c8a0b7491d4e458d3e39126adc51f1ab50d3618c834ca77b02d43b248fd8e6e23f28c4c6a523113dae3508f6a856f081415b48e381ee238a440c69d11013e0e3998f82a56b1c2439992b4893f11a424f50ef821a43ba3bec1e50ef9207e39b881ea7770cb41ae490f80c2243a9dcc4c1008201d2670c1771ab612ec7f68fb5002a0014670504f8112413a925d24b08610d661ac835101dd4ede0258082a76b016424953b3822e429a9d8c32d2215465e0549196a75f023c04a8516a75b024404a85e0a75713dc68e8510a75305bc9d3c5a926be169a9d2c16f075d4d2e9a0934aa7470e7c37653a182da3bdc3758f76a73f1b94957527f8122024c06e80df1c0649fa9cec13300714e6e08380baa7330ffc5365397852e09824b4c3ff12d14e561028422a517176c2f087b303fe03ba942d28525154e4e75481f703fa076a9c8c1431cbd4e3e06c9194a71b076c092831ea71701640ac538986ea10829c3c039035e49ca9c2c58108d94e0e1b89336a54b1c3c952537d83b604e49be53818be239a29bfc2c7032e0f928d0c70b23414df60488038a6f7024404983f6a397472c17353799ad2181c69f53779e563d043948f42a6eb10840ed5361812a4d829b9c20507e5282e20283ff14150f8e1ff83e2a6e34d04453536f8362458a453c57f114d4db68a485dea6d70c9c1968692a6d30c9c17353679e02358c1788e889b9701146e5536583f604ac0b9536383fa10829b0c45d00714d469a88b270b6a2cda9a8c5b126a12c962048b24a6ab11a427448878c5a221a942d2850b764d5289dd13b21bd4d7e29f84b0a6bb0ffc217535b86d2229a793ce751efa10ac79353599eba1ca47af5357835a17729aacad715b216c4570428982720a22998c70d26821bb2955d33125552b061ff8ac0a6a7116c9a253518b762c929a7cb7507fe2cfa9a6c0d901ae108a9a5c70f23414d2609c8038a68f28c42d88a2ea68b0db41b78038a6830dcc9a0507580aa41d29a1ca3914ae16bc5244887910e1a4a9a0c375007115a629a8568932f4d044cb85bf17414d062dc85b113314aae590840915a94a3679886091c914a0e0b985aa97db4a3494192ab17d93e367ab8f511d8e3ccc7a48cfb1ebe3874191865903d23e3299fc1b10bc14cf61ff872ea6771c3c2c183750dd94ce60b58206a66f1c3c813533582da0ea2945d28b15ed4a1e9438b6116ea16bc5c35287a50e16d42d88b58a6673ccc785842b1ca51d8e032876296332c642048acca66310141ff8ac889ab172426a532f87fe0f82996c12723414cae06d80eb04854ca60fb8422a64f0f141d55325824a076a443c62d0d3e1a5c29e827d110d4c8e09685a8a6430ffc8c0531d8aa61b2298dc5512639241e11780ef0152241a8b1c5870bb9221e18486791f9d00ae316869f05ba1a4c01591630366221c1fa8339040a380a8b1d31b22c54c7e54c855115214c7623b85af1f0d4c6e34f82dd016a09f4186402b8c5a1a7c16e86930d2e14f404a86f1262e00ac37293192636458c378931905ba18b434f86970d2614f498b80b5061a19442b78518a2c70b74316869f0d2e1a4c29e916309d137562088dd4a6374c5c0d9888707ea44ec6d953198d3e3f12015c09507ee0fc40d581b3082203bc01584e9072a10ec37e531781520d641855315856a0e32989c3d30f2d4c4698885b50b72253a988ca2f0b82254297ac02d25e914062808726a61f142468b530d88b64c2e2d4840d0b454c262378d16a60f06cc2f05305a2ba16a2981c5090c454c0606c80d708494bfe52d826715794bf614b83aea5f713b46fa52f9a5ae0e3297bc58108d611b2972c47d25c94bd600e8158a5e717c473552f194ba099c55f500d8e6e40327b8c5e51ee14bbe1e18796a5db0a9c1d752eb84c61912974c7d10fad4b9e20290eca5cb11ec5cf52e38aca158c077501189064042970c70b0dda39e631a8e78a5bf06cc1f952dd8fba1e2a96dc173255d4b660d98e6b0bfa221296bc26f04fe00e237cc5bf0df14b562578674a5371c3c94d52d38b0218d491852d18b023ab2967c5e913654b3626892cb8f9e1d4a389c7130d96190a5cec47d08f62e72964c47d08f62e5a963c5b7196d4b1633d8bfca587179439752c187a6452a767c0571d9d4afe10a85e2a57b1b342e652bb8c0e10c295cc5b30b194ade1fd90ec9db33b6439752b5878a1c7a959c67b14694ac61bf86d30c854abe2d385a90a7e17fa956c05102b14aae2de8ba8a35f15d48d7865289f3181c27c52a9842a254a953c36b20594a962c086eca547065c8b452a18aaa15445d3488587ee22141f9529f864e0fc294ec723089d4a6e1e09026a5330ef47b15297842a10c292fc40f24bd4a5601080370925))))) (q (q (q (ReplayFast.packedGroup 6 0x145a89dc88322754f6e29081f10fdd443619c910c92f304949ed496992d2101420489788bd7040c2f554ff8d7a14f434b54fd811e02c49c354fb89b653e634e8ce6a9ef141c89a54f5808213045f654f385d20d2aa78c4ff0ad540f625d8bec921f147c0f081790972243c008903c921f05e425c81e1121d43ce28f84b321e553be3168652a9db199c7df8e650cfe119c34d8652a9d7194416254e988b63992a73c69f061d539622b84a8865b046419654e38cd21af2a70c393051d537e83e93d49fa307947e843258a460c9483f54dd8ab613ac37190a78b8e17ba196c32d214d4fde07d817d00e9243e48784a2a52312cc0c944d181fe43d2154c1151fbd0a4e28e816788aa1342009c2a9088d003e0f680610726003483f908d212a004c149400d801a003c0b350458d7e41127e8c5211fa1464e35f834aa1ab078c18b87ee9df3022c18e907e9a3f3aec77c4bed81fe01da58fc52d094d1dce17587f28abf041429186bf0abe1dcc1a5473f860241d20d0c73f21aa068232fc6650cbd26a64d48d0f09763e1a4d4c4b3096e347a4cbcbed132e4a442e085bb13512b1e8c98b8c94372dbc1ff8b38941b28345698409163d283620283ff158d282e5058a0d0812286a6cdce53199605ec6cd4ad195a2102458e45bf8b7e4fdaa6dd3411eed53660b8889c82cb07840b254d78a3e182425c8560a9ab0764a69516581e64592a69c05102b551d602a86f10de651d2a68c05902b551d622e9474a99f03fc262856121e201d2a66c05528b540f681e890f002a128aa65c3f703fa0fc24b5c2250c3925a64b4896a9cdf1ba43458e6ea9931bb41f48696a98f098c6c454c587fe101456254c38bfe4db407754c1825e06eaa5fc113276d2b062028ac0a97b008401b8496a97715dc91854b98d4252e2856c08f012642b2a5cc489275d43ae35190ea886b037c06e84270869009646b8025011e00c4016801d005e05549be8158a6db038406e809501224db2a5bc08f01261c8c186409b9f52026a6f1c0950126378a183c263060d52d672481771b6d52ce10984309be71a844154de7812602446f34435886a37ca414c0e101be02540498828a963071c10c47698f9a1da2a57c457295b14942544df3811e024c8aa809906aa37cc391830a886b024c04883bb07ea10d27d4c09301223ea2a55c4f71a3a1452a54c037006a0deaa53c0350b0a52962f094130bb5528e17d832b07ee07f407744d989b217cc2ed41b98c5a00d416e83791c8a04841fb853d037213a2a50c093012a04828c3c6a3091e461aa4fc2dd1b125276186810b0171526e13c830886cb0d941c054998e42188aa4bc2ab0ce9525629e8e7ca92343243fa4aa5a9222a92a49c6750cfd524623e8a9aa91f07146bd548d81fe03f463f548b8f861f7aa44c503021a14c42b5548790e62af2a42cfab1549183e30787290d81520e13388fea90308c430f547f85ba2492a3ec2ab0891325626184c5192951ee1249479862a44caa3bc2b9184d1ef63e187bc9fa73f4c9ea54758a0e1262a39c50b1b4135ee07c93d509de35eaa38c2a305894ee607f93b8a8df1d34a36c7bf28d73eac2e2546989de37d2a33c721044a51962fc861ea8c71c8411282050c3d506e1fd941aa8c30ce4349545f8db61a42a2ec6f50dde1bcc81f86f12686099c88fcbf3223e3042a2dc6f10de64012a2cc3bb0755515e4b382671381515625785aa87671c341d954538e02102439654518d3e513e3198692a89b07cc3e3526987de1d84934544b87a637caa24c1251b01511e9968038a88b178475385daa8870b641fb512b804244aaa20c0fd21c950fe02880bea6974d2c01c53b18a864ec2491c4e112454dce0ff9372a87b15fc9aa543b8c0e086aa1cc05f01fa0c4c8974029806e00bc014802124f94e6e2bb92098e1e05b42d4404980924e6a838c05320e13bde2bb8ef68c5301642ca447388120d9c1f0426ba4120fda00bc2f1002e00243ca87550e7a238c135862908e61902a1bc50300a241c28b1c12522c50f7e1db83de9c4b077c0f281e31c49001e2968006a86b03cc03b476983c6040c3b454338bd24af43954db58c36045c30f4da78582113a677c93510e2099c447479180860bc43c888e299b700fc03a47af8f121eba659ccb302fa05dc6df4cb1996205f40bb8db49963336c6584caf995e05f46d34cdb82f233ba657ccdb02f232baa18c031092950be01e809ea85b4cb40a9542b823e068aa14d12905cd509e29d85d71b4550960fe83ed0185508e29d8da2a843171c0de47eda2521fb2a0fc31720a150763c4821ca837179481054198e9a1efc2e1476b82461daaa0bc03d00e9505606b80eb0ad5503e00f940ea82707fc0dd541181160224696540f806a1252a06c037006a0dec75d540b8f821d72a04c10f03ea090a938c7330c4531f60818c7c9cb7396c93854078096056263ac4b918e94f3634d93cca80b1c8c18454039be20b12a00c4e10bc14ffe2ee85e10a7611746ea9272a7fb05b40ca53fb826a00e29fcc53b09d1255637586e50b4d16fe2df89550b6225429fbca4914ae16cc4ac45bf8b7e16e452047e98bde068c82b87e8a7eb1a7446e53f39f4a1652627c2c7189d4fc620b8446a7df0d546c453ed85024f929f5c4e70bb50b261fd82c8a7d3160c2d453e7877a08a422353e5876a0f7a9f1c1050a42) (ReplayFast.packedGroup 6 0x116c9af55b58aee4e6ca6b845b0b2956ce9a080390c7622c2a18c01d286156c67dc8690ab5f14f427455ad80ba415444c54d98bf25362ad5c423274151461639450ab53055c9458152ab4f00d4011815aab4b006c013815a9b6b4d7c67141898c3e06240fa8db4ab471aec6735599ab321e1aad0c6e326aa16a282dc0df2682416aacfc05b0ca24012acec0890b92149c411559b84da09ec01c47af82020d243d7821cab3341ac865505b8e1e416ca6d559781be108a6dacdb50476187a7e1c5771f861652367c3ff0e5e1b3c1f1559588ee4222a96c21326b93c067988f010d7e3cdaa95c57f2a56176a8f9d015215e17948f9515b8cf613da4c8c68f0dd90c76190831d1d69220e441915a929326e44c882131291423e60a908f140154ae2bf8e690f261692a79c0d105460cdc9e654f18dca16a2854c3ff2151070609781c0a9c3102480a54d7826e051c01c4f7f83be3dfa814c3d12051424e0209092a9770c84a70490f8206243a0b2c17902c9436e0f090daa963040ca6b54a78de652ea26ec4dd294d50e60459438a243148c890517f8a4a45faa40c4ed052509a608c8268a4071cdc90154738e6e5202948c51f252150d6352915ea85f04649dd541781e6505aa08c03d286950260c39408893714c424d50fb806243ea9f9c1d92a554d8e0e9952ca6b7021ca08528b8aee18a20e1c1fb038549fe0869472893f1c3c24f4ced896633b2922c57f251546d623191b49d4705f475150fb803a49fa879c6f526b540e61b9924490a71a4434b854110a5406602b90189eff03d4a584f5187ae1e5a785c15302ae016443447f78c461c8c288479b85da50ba2afc06103da1d9a1a6c05700720c7c145848727e508361a6820d1ad50d361248cd720b21d1c021903d19f6005c1608f0a841b092466b879d0f9a19648798f3f212a1eb41918263051a08347a885071efe3c2c16281050d7e53cc024420d8492335c3ce87cd0cb243cc79f8055207242543d687dd064614b422b90fb0fee33ec7858107020a0d342af8ff10f36083472950398492335c3ce87cd0cb2021c04683cf1ad63d4433c94891eae43cc79f8f8180aa117428384949eff196473f90590e8e1fdc004903d1efd1fde32c8e7f0f3a1f343fb8f7f858233ea77ac53129e1345607b90389a270fb409293629a1b07f486b443b88761c9a685c1791de926a668589a9097a12e425a8d0c9a17345468584c3097e344a685cf7f098a342a68acd151f0112962528f468d5b0cfc35686c2ab270cec8a15591aac23beaac7c67d092156362c586d10c81562e1ad822d089d56262f4860aa31f1a9c8c7490d8e6e24347915587875a46dc1f9558583361732ac1c6a51c71560614f91d8a96b4e3418753c18e1615dc2d152898a8a18823fec6f10ff947be2bb92890b291fce9e087f31f41345668a8f8aa06f1a8c1aa91ee9caf36d42b5861a9b8752d4678473d9cae370c0bb8cfe86cb021c02f80f3206d09a629b856e802f092403182f10086021c3ca80170e7a00641b28268aaff1c2c2d4557d9bb205caabdd28b09ca03bc9abc5fd26ad55e6096837aaaef1384a22858702aa01640288880aaeb1a5c348957386661af284ec08b21394a369468f32a513186c944861eaae316a4091930aaadf0b94130556d8d521972ab5ce3d1b5205dc66e5569858a559e19a82a2a047083c8115565871a1b9438f55638c4e202aab0c5770b2a016424a803508c2116c2d185a9040606140b9839b1161557e20783711ec555661199550a9df1a6ca77555788122882517d557145e556430085b1268555763fd8a18aab319ec51a86a92ab21b02aadc57f1e4155663019156945f28bcaabc6010b5e16ec2ab93430cf6496452255559d3e1cbaa05c0450902502c05048098c4a1b2c4048692aaa711ec2c84b9d973a2e9c23c8bcaaaa30d6c2274cad82ee05e46564ce18a3e3382a82c1e10431014e31695070d4253bc440805305fa5412aa7c7370e660f629a9c06d26a555362948166aa9700840198154a40f03649034a87950a11f45435549829604e473c554780b21d02aa2c38b063d550e08480bcaa8301543a0548b8a561814251948b0b8554fe29884e8a127130c9e9909327ed134e29384d2aa7b40f428f9178aa7701440ed5539852e4cdaa9bc47d0b1d472609491c88027004c8ec5029846640a2a9ac3c10536105499a55338bee187429985aaa3d30b740dc802b23d154c634f88dcaa5f04940de51f780a247daa96c12503e606f2a95c1092a53014405c55278dea4d1437650278e160a7c813933502da4e0c37586df0dd2169c2d4934d0a7e081425680ef26620cac03f80570589549634b830d0a7a36ba8c6c69d2319548e01b82e70666367aa90c63b2a0d547e34f82dd0619547602b93e4aa37160425685a887730da41dc9336a16b1a9418743b586d24f941da90b50891546601a802302a5545e52e8a570aaa28f2a8ac72308914e261b893889e471cdc7915513a36e3dda3a5c3190e9554460f893e29a2b26a42608d14a8fb18cc316867ea4271cd4a3e9212aa1f1a942b5434b8ea61d1c3d487f5286a154c1a54d9b82323f5a659ccb31b3554363518652aa171a9c9e655098d3e0b7434b439f873e10dc212550789c21de2a82c0b7021a15c2a81c0d524f6045c9f08514aa031c8c2888517021a02da245c0b10916)) (q (ReplayFast.packedGroup 6 0x15dc9704f0ba2c63c2a71dc34f1b330d5c0774cc981b603ac11d4caf995e332471d817b1b3133266578cc8abc30ac434c55dfabbe578427784ed1ac9578679d84f31acd577e6b48f4f09e23cf2ae8c6332471564eac99184ab9319ec5da4e47a81a1252658ccb11c8d56d654982671471448e1ad9122ab67042c05e401b803657b242dc01b10b545d600d9174ab5b006caf155a580365782acdc01b2bbd4d2e00d934aaaf7006cae8526580364992aa4c01b2b69549e00d95b2a033006c80c550b8036566aa6bc01b29ad4e8e00d93a2a0b7006c82d54fd80365722429c01b10a5536e00d957a9a1b006c686490d803624321a6c01b0699472600d91c89cf3006c73c52e180364b82a61c01b2a91409e00d9026a967006ca9354a3803653f2837c01b20dd347e00d8d1ea7c3006c9f0432d80360cb2886c01b2219509600d94daa837006ca51533180364cc2743c01b1d0d4ffe00d94c2a347006c8d151238036448a93ec01b24f90d6600d8358a767006c9d953fb80364ffa836c01b20d94f7600d93dca7d7006c9fd53b180364ec29c3c01b270d4e7600d939ca48b006c922536180364d829b8c01b26e14df600d937c8513006c1444dd5803637528efc01b23bd4d1600d9344a5c7006c971534180364d02483c01b120d4b5e00d92d6a4df006c9375273803649ca752c01b1d49478600d91e0a21f006c887510b8036442a86bc01b21ad207e00d881e9b4b006c6d2422f803608ba6a5c01b1a951e9e00d87a69b67006c6d94dc98036372289ec01b22793ede00d8fb681df006c0774039803600e27d2c01b1f494d26494858ea5f319ec4ce52a186d60f2c4795281856239128c8cbc5173e24a48c88bb8a4772f145b090ed1471474e1a194b28187030c2ef51918aaa3e1a8c7c6a5016a0c325d0d2a11741456616e923b2a1144ee34783f6a1bf4dac841c10b06b93e9e1e5818a97332e641f694009d67150c8a44b998d3a1384a8386950c66152a49fcf2112461b9c2709507284a177a494cba925ca2efa47cc01b2bbe4fac01c48e985621bb246dc37906d6054a158c01b0561220e09a881490f713b45cc481580364be23bdc47d16ad1bee05494ba8df30b1ca85441d86760f4422343238d3a14520dfc2c705e9039e34f872680db07cc0e9823a80d3120c2ca405d87da06fa013c01b02964d2200dc6fb00360f4c37d914b0037017415a801b00d2107401380e702b101a6441814f00ba0ad420e86fb064601b4034802700363ff40aa86e522b1193e816867e8647006c013841d02a5001e19180068b63114c240441d8df60f44afc805d056a23e4073c6fb00da01a4a788ffc81ab0f2439b82370895017606a805d23a644ec37d8737046251cca0d844c81ab0174013801b02a6017420e88db2275017602e86fb078e035439b893f089d035602e80e701aa15ba035c285061d019e7a48ec70cb23d7a02ec5b100ba1bec39b806b00ce009c00d8623046e08c40a9841d22be0b1432791910cfd107637d80270036107202ed1d30b620174afc89290df220522d8c87b0df6009c00d85b11e4a236c0aa45b1a3a624a4841877b11d23acc2d88fa68ef721ec841806d00d2019c4d4877b29e20e32841c87b0df601a403380270036056c0ac8229032921ee37d805d07760f1c43d4f258e6e420a47cc6fb2b5a08a4ad248f18d3e1a4a46dc6fb00d2019c11b819491931bc445fc69b0e4d22a628f84a29133171c27446fb80ba1bec47888990cf623e244cc6fb113201b403490df19c617948c74899919201ac03490df0bca40841fd88db07fe22a479288be8df71bec940805d23a60f341e1887b913210fc43d50b5816a42d2afcc149110557de0f28218a7934f246df54f18dd653c2ad6c06900ce06527d3cfa711314a0646495ad25020824034806b0f560ea2940c06900ce06546599280ab5b232486f85e52b59470614082c4a31f01b4035918f238122d611688b4abeb0b941fb55f385ba3d541fa86e906e2081470f8e44abe31bb41f79428aab30f44aac55ef854e524a599c6910d2e0ccca144b2396662c8c2aa8b2c966715442ab8b32a4cb1bc493291a2abdb1bcc9968593203157ae27787f4a2eb02448ba4d59abd635a40828d58abd703dc07c8f08abd3301c2f48c10abcf14e4a1e4d35810e023469a45d38ba614ec9aa5389a7120fc421055e581ba3ea421155e38e1e16a467186eb26974a949a555e18dda577e2c38585007157760f08c7c8ac3148c35f8560abb7045421c835c83131ccc2bf87970e0e17c40c485a69dbb3b74a688652abb3542429e8e44abaf18b4a8655d58d3e18ec16d8692a20b05ec88254bb85ba45123b8c1ed07261dc4a5d485b8126216a741c0891d0553060fe83eb2981001e0798006aba7035c075856eaba318e431d94d69b6b36d47ee55cf8b6a16c4518544780ce012ca2355cd8afe169aae5d18114b541162919044ab93107c9378884a7474d049d141c18e6e1122071d4c10382038c26e93449fdf3fbc86555c781160c4c83f55c5823215ba106cf5f1d223d5c7a4820d1d8d44468bf911127a9348628a8d210a21543613e950ca72f0b6c31d9396ab871384a7c55c1a3aa1b9c7b555bf8c760982aded0b913ad56ee23d8872ab7312c42d655b78aee16549cd95b71ded0c1e04b8306a0e705b41e08f768f97238c83987caab6f) (q (ReplayFast.packedGroup 6 0x53fc34956b586660b9ab59d6b11f9e53fc31c8fe4ad631a4c34a809505615abe02c8496ad5b0e341b6917aa0a303d482856ab9cf6353c1778eb4ad5300d40118154ad4f0364074823cad4b1a842428ee8aad314ccae2518381f608728bdd569089108e639b8238894b12948bd918319f15996b328595090604f4b51d643102903960728cf9097233d2072c4bd01c95a86b3296970b295a7e2448566ad3b092400b94788c6b18d431b9604ad3715445ee517ba2f612cc6794245871a015c12256998aa611dc43256978ca259141c656959eea0a144c556938e1e05b485956919d0e3a7e9a088b08e8b08bca9d445980ca11643a247159d3e1c52576c6a72499274656689d115862bb40cd83e2ad1f52e47b58137028e3a1ab46c093011e0c323bdc4790ef55436743950c9f4f0a047d3568b81a6037c1ae560f8d4252e424491d524f2583ab44c3f7299654bab43d66f133d5a1631594a6ad07083c4ed5681895a4c2ab3fcf6b2cfb053409d8e86acf73dac0a6813b29723a1ab3cd18526c224224fbc67904fa1a8c4fb5593ab2642d2b20c6e52c9d58be38585772c81500e06882c493ef0c2418780d12805276e4ed821513ed4f7607693dc997303cc65c488386d6220ab11c62b2c453ff67d48ffc8ac304142b0479b81e61e6a006c0c9001931d60818c74a68f040c9a34ce181f63382aedc5932c5d01760fe805c92d717e44b555918656576aa25c735289534d60448d34a4d30fb49345525aa4a1a4a909c3bf24250d2e07c834aaa0702aca8153fba75a4fea24fc035093d54f63839590a9db1504a764e6f867239ba822c3192089506e047941aa7bb03849ee4cb9808a32e23f4c1eb0fd1536e2bf94daa93f12eca9e40138776004a006c0c70019435608090d48bd707942f5400f8642003aa1dc69f293d31d628f8c74a68f0794a1d48878d3e221a9a1d347268546d638391b4a4fb455493e428985125932ae7c5531f454d1e9a395cf0b7629024c5c0591b6116e64c585b90b6a26224c5c98b0b822d5ab3bc29d069e0b12b3ac6a5015a418a912d4cb244959b638586e92cda4d12b39c4ad2709126602c84989aff35fc89956718dda3aec2c993b49a2b021c68a4621a5c61882b37c5b50b8226aaaf2c0df2bc959b62568674acd7459c2bf92e0acd30da438683b7053e0ebc37a816f25a24b5ab1fcfa92c7d594601a84ad2ca1599e256964ea8a30f2c9a29450accb0f1c375857d2cc715ec40a566184624c9216cc29905b151469f580331029220e1e58882a6474c8c37642d985b2098285dc7372175263e1aa945092e725cc202898eacbf36dc0bd8cf0acbb07f470f565b835e00e2b2cc1ab05c603ba0dbc1b72cb2177c3759372acb306dc2f0565782d64dcc2d556558aee55c2b29c7a72c9959462c0930aac9f1bac1b7930aac9b0e340a59344ac97081410085aaac4b58941845649890e00e2b23d5192c154996315870b0aee4a2c68b848724c95916243964386da58128b1c6f322c55906b0584ad2ae158fe1e586f506d6062c137827f026a39e4918563d890e477ab1dd32d02a958e601c8e87254958de2c193a8ac6b0a041ef56338d463f12141c28304e200e2b18c44b0c3e3724311562f82524e2a035c6a300d515b606c80ed0ad957f624295fcac5b1114310562b8aee5362b14c6f10c5a4ceab13ca7107fe29ea9d4c70f2751421e0fe9086ac4b47ec18556238c5e36d2b10cd1d0a25587e06d80eb048158768948308ac37007c05d53578afe4d5ab0cc21f0895097e12f8694a88b15e4a2256178c5200e2b0ac051061d584e20c841b01dd58160a89604ac23583c2ca848329ad583e2bd94d6ac1b18dc31a94d6aa831444aa08514ac174a2c24a8d16ac13081407750278782409a8dcc371081e46e48ff5607a6824e940a95605827a00e2b01c40f089558062f984e50bb557fe20783bb23f957f69a0934aabf70d0c8634a37a40228da7fec36b1ffa09bc13f86f52bf318cc918d1c9246155462c092e0847308e4aa84ba1824a05525cacba1172957b62739508ab6b0f44486545187a20f229a8c20f0bc54d2631994a6a5b30dac96c4e139c2642d28f9c409233142ce2f895cc9d5710bc1048eaaa043179476c4eaba586187a5d4c5ab0b4a12b427b40d581aa3eac5708b2f175227944668eaa975303547d58bbf175240845494eab97622c9620490150bca2c9475550219a2e397623788009753053c06a4b25832e3aba58bc3552806462a56bc7372165035606a8fab177e2f145708b2f15260d9ca2986a70d520e0c2398bc328a256d243cca93106b10fc57043c98e6e20d206ac0d51f562b84597840923e5035606a8fab15c22cbc204887881ab03545d48ae1165e2ec43808367081215d436b86250e5a0f8435382c70d261a749a440d5962e1c6459283c9132e51cc2f28ad701aa408256bcad70b7225b2592c90d0282265a486c23110ea2434a3940d581aa16e459240d587f610249a880d512f52c5e58b8ac11f5621e65708b2f176221e44f24b17962e397456095ec9cbb05044798e5d02721bac372836d0d4a4c2c33f90ad095a009a58bcac11cba2c5caf6cfab24752c5e13c8b169cbb3eac5d48bb10aea4d2258bc2bf21692b2e35c86bb01dd2b065608b17159501ce01f8072962f2b042048b169b8f371c68481771cb9578e8918446a2c7) (ReplayFast.packedGroup 6 0x3ff40d98d1305625ada13bc27701321bd404d902d05023edc37286e906da3fc4a238285030616a49a986530e46369a142cff1009658ec041848706b64a743294277850a026437a809b04f223cc37286e900960a9413b428581320aec14247139a0a16a2142c0990dea0e3402586e50dd20a14152c73507aa3becb1d4285ad9609de1c6809900964d147f8818b055e0b0433f966d088e12b419c964b084d02661e38099121a09dc9f6827701320f1c0a7814106d254749f286f5050a452c387874101a603842b7803104c6265c15289a90e1e0a9c86183ae854b23ec38988ee850b09dca8e836901320f1c09c914b0c9509de04c83c704ee0a9414281391eea06747db8141071a593422d86e526150a9604d809902820a9413b463584e6009a152c099078e594c13c88f306aa00dc01a85810dca18d213bc2a5254e5b2c04c83c7054a0a2401b8fb704ee08a43d38bc9050253cc1624bc981320a94b658229043e45741168353205a03bc37289550a7e593a13bd6cb01320f1c15282891f6e09dc223803702821e9cab391c084ef5b2c04c83c7054a0a2401b93690c5e008c01a82768f4f00d4385968084ef1a6cb5f93cd26d60e2413b94fe854b02641e382a5029604e41c696cb0dea192c38387a70b02193e31c86ec8c971bd433f95512ca50a9604c814106de1b9437596cb01320f1cb29914b054918d68bd82c5261619b433f43c997ce11dc5e943b588f211ec5e442a5a62a4c2a04cc63527ca1c3c1e3836901320a9497683c927ca098c38783690f2e1bd40b782450aee345c4588fe308de347c325864e854b18d438780990e6e0a9421c83b4854b18d404c8737078e1bd469393fd0e1e0da49f28245054a0eba693cd172dba4c0c39346359a4e09e431a5315895a19fa31ac099262a5b2c6938057078e1cdc227915d0f2e0a0413791c90cfe1c2c31a5315856a349a920cd17217f116cb054d2781320f1c693809b071a1b943758737089e5ab48ae86358c6a16a2693d0bf06a602641e3838d1a4e17e41008954a17f0d4c1e3838d013208e404d86e50dd61cdc225915d044e16a407784af09563fe69af895481330f1c8a580989dd3137c0904151899657e204cc151013258d433f45138d3a20ac1584151813205449f693e504c659a4047809501a603842b7851308de193e7d5864712690a764fe8c07169e2334587409981323ba40a893c5053a02641e3863484ef1bd413b46358dea0ee402b838904de198491843b98cda0b1204cc1510c6a0a74ab480990c9e0ee204cc01d011e02547d480990a26067480243b989ee0d4c1aa924107720a0413f90050a26574c7ec43b989ee0f1c1c683b926a65882327c29d095e571414e84af078e0d4c1ad835501de490498a8ffd02a20a74256870b0dea1bac37493532852144c33396a7217d0a7604d829d02a2193c37586e506de4c2c0a294511ff20ee61e396a50cfd0a7631a8151053a09bc13f83b8a9db548c7e4c4df0ef10ee638586f50712472497081352ae10a7633c8ffd01aa1c2c1e3838d0dd61ba41b7836d260a4c2c0a294510b4613747e4829d06aa4da4b5e84a4853b0b14223829d07714f167d480990d4a20aa31ac151078e026cb3243b9840a109a0a8c3c702a24f941b4870f07721cd41ea8efb048a4bb21dcc151078e58d433f8369053e0ee4905934904890e4e6de8f3107263b120a8c3c7229605441a9835b0c6a5a84a7682b501360f1c1c686eb0dca0db4b70814527d612ac077816b04464f12b70cdb100465b3e9af84b12d935b3c2d356a18c6a05441aa835301360f1c37a82b50cfe062c1c68fb70dca0dbc1b6942926160514b5f54ed8c6a0f1c04d96a10cfd18d60a883c70c6a026c256835306b612bc0778ffd0e160d5437a82b50cc253b41c686eb28523c6cb53c5fd2a5518d631a8ffd0ace0f1c33c84912d9118d604d8635294e1c2c0a4964e82a30544774cee91ff30a0433f4ee981360f1c1c682c50dd61b941b6867f2ace5a9ca8a8447028a5144774845b260905460a8809b0ace1bd4b708057071209bc8e492e1026a3fe2b70cffd078e0b1433c866d092226a406a415182920f1cb70836d07120b140a896a7aace5a9c1514151adc2054404d93450dca04f42bb81492d015b8609e8151013640b48b1867eadbf1c2c73c8674a6a701649a9549f8082527ab6ec6230c3e0464b6dc5350ad55b667bc84c11ecd3fe63858ff92ae15b5e22d8ff293df18b434d8852934b27bc4d284b709823db24f7cf651a0212ec7b04947928e16dc2e089ee84ef09dc3159230972f13b45cb56d589ee37b443e56d39b4655d2988d3112da329242db8958ad9f03ac8244d43806a125a693d3e50316109a656cd27195a350a8c8c56723215b365e28b9f0aaa2ee2794ce7f22660c547944995933e26542aa89989373005c73f49a59a0612cc683454f8cd20b12072c0e50a9d268e4d289b90aa6268ab5cd6b919b95b2e7d48098ad93129406a56a7ad4e111a4d2c5510aae2692b63c09509be5142b62cec702f636a2b61c69f23155b0626890f501e635a24d0cfab134141be2b395d304d241bca7c56bb933e267435496baa2f71cd433d917aad7f53bc9b08120ad7b12449b08778abc315ac29b906f01c2578298dcf9b17ba2fe498d8c14ad7725eca29896c8a9f3d242a78cfaad733b0425d8ec4ad6f)))) (q (q (ReplayFast.packedGroup 6 0x940a2858f02921b4c137829d101a24d4821890a853b026450688cd053a18cc37a85b5126a2c3c91886eb0dca3e6a14ec71905391b4e0128149028a163c1c686eb0dca1b4c58c88cd967227a45ef88cd15e12c6604c8a0d163216d47cd8b0e96331c648a08c06901b2034a28458f817e1e5c2c749d1a55616d44c5458f8b1e19fa4c5cb1907fe1014561458f804a052433d81450dea03546e0858f0da604d4b3546d38dd60dbc4c5458f8132098c32186d11b621b4c2da92e50b1d1b4e32186d313a2191c8a88b869b83026433d80d5004a05240a2838d026a1bac1af86e5131637046e18fa50b6a4b942c785751f362c027d2c0991b8627447cdc7010e5e1cb42f286a70b46378c25694509b874aac2da915113a1370624880d5083e1c649558b871ecd36c638c8b870c8d20461c681450dd61b943748810817f02fc012867b22e21c1c3918db11b8209bc13f93eb012600b406f82a5105137061c68135028a1ba41b68829007136c637a8037006a008c31c85810d32262c59980e901da118c83d480d806a139cacd94a4817f02647d592ab017e0a0406a880d083e00946d884910ace4c6c7bc8f65170e447a6d8c27f04de5b1c34e8d990c7220ac9f54d998d3a1de4b5a8690979b11dc23d8bd8970f11e423d8bcc817f0e341b686e90dca1bac0128145026a203437a8fab103a026406a92ab083e20444c584910ace02fc14e931b1d363de46ba8f6526860bc43648b9c9317529404a84e728a1225e7cd96cc903b53bc34d93611665204637a96c70d3a2cca406c14900492016b2f8f328f4f1a7428c46138422083c5c345c19376084c4c94025804a4edc03e85c1004a4edc03e80d305760e3409e86eb0dca40b42ca45c1857636c2012c7a70f2e00941b58d27031609fc7d487a7013217040aa96a9024a22141f9937303ee184c30e45c1804a3ea40c5826f04fe3e94b0280690502225a122cfab16c210145704025848a026406e80d30476107c0128399012232cc4b48811100a45dc40d424581321e9c40e824511e609e437586e506de5aa42e089550bf24c2c29f935f2cee36641dc45c1ad2a370406a8db100a2262c20f936522ba4124206938101ae03ac30e94e72a1e15ac2a2833b061a145c346880d0b823ccc6e186c91389370e36496868b833ccc2e089470b6e2dd459f902317c920364b492ab0b824d622d2c7330e3d091640e96a90b4a0a041c686eb0dca19e41228ff92ae1169640e96a90f4e5abc3cb8099103a5aa440685a522ba3364309c6f512aa3f742d58815234234722d2c81d048a2034b5487a70dea184c6e1801f00a2205437585a49b871594b548155016e04a42d2c69d1f96169428b4613903a091440696a92a961e9c6e1801f04fe205437586e512aa14d4309856b2dba036416282a30cda55c26e1c81d1b85203606a881d135243fc04c92070dea19fc7ea86610cd6203413f963aa1ff03544d4881d2a961e9c37a861d0a7e19fc33086670cd658ec011827f101a17c49b48f1aa187554c4d64dc3aa961bd46d883892bf219fa6e0c7332ac922ee7bc8d0909763dba40ec13d11761654b4b881c91771bacb31481d827a1e9c3cb8d17103a225eb17867e903b120cb51480d81aa0b1433f866d09491e9e04c823f0f4e034c7d495e5276e00941cc80e101ba08fc2ff880d1b86370444b88bb11792036406881d102247cc40d506fa46e5112689c6e52ccd0916aa58099048a412437283892c9e035c0748e690772344a816d30d26891e9e04c823f0f4e23cc13c869f0dd61b941b7836b205a430c6d8898b2d2a008c028830d061e0b5c1ab90ff196641bc06a867b2d7541be11f8cb312d2107c37286eb20de3fe4985506f8cf641bc4cb914aa1ff4124ab880eb2ba612c433d899721fe03528a5d6d91a11430e3d388f30dd60db4b0286e50dd21a7c6f6502da76e37c408894e69bdb55c423184ab095a55d25e9c7072ae123be5608f328f4f23bc13f8bd30f4e40b433d826f01321c1c84590c30e464d1401c8583024a452c6f69570a05b091481686e50e461c7a3bdcb5b16aa1dec322514b910a03ac9b995b89bdb12c46f684f701da097a861c27f006a0552816c6f5048a1bac37286e906d64d14b27846316653ff67d591908f4f23bc140827f04de19fc37a87a7268a57e23d3c5810f4e19fa5e9c8ef04de09fc1408bd29cd303a406b835c9b4f06f44424d27a6ca43741f94bd3ac0a18e47d286f5071257e437687070cfd2f2668484b71edd23be477898b1b62012c01180990316107c1c6836d0dd21b943758127047e2f2406b80db02e64abcabb856717a612c469389691cd1349e2b3841f1a4d2f4e04c94ef0316107c11f8cb312d219ec6d34bc9a9de107c11f8bc92aee159c5e98cb312d2369c33d8d1301da12c4734c9a52d75369e2b380d5132e268c7bc4d27894a2b046e14d1386ba51c25e9d365081a39a2334c6690d252f2696d80e901d60b9c1ae8f1b29c60b12477c38d11de5914a7748ef871a0db4b02838d0dd21b94375818b0dea23bc23184ad166619fc3918efa91df59041c647b389ba4db401c469985ce5ada1e3c82926950a9631c96b11fca1af2142c6390d3109de27287b2813706ac209873a81330f1c04c809b05764f9204dc2770282026cb298023006a02646f88ff10106036406b835b089e111c391842703b6) (q (ReplayFast.packedGroup 6 0xae415f80e307960f3404c8387269209122e0ccad22c20bc46584245870e195437a954b0c9e091420f80d5101a190c33086670cd658ec0288fab0b821b4c74b8f691d9a3c444dc8d708b83107c06a880d0c9e190c330866b2c76014400e86ed0d3a0c3c2e08fcd0b361a044a393110dee27148768992848b193caa583870dea3ea47d582450cd2349c30d46699f56193c12286691a4e362434e8fcb1f9a1aac98889470dee27144bb92e713251bde2db8af726a22dd2355c5ab0d0309143338ce729121a0486189c08d0345846568cb105e228644e49351145509164d0824513ca24145b046699352198434e85c08c37186ca0a88852a5e17c42d5866b2165186e31989a90cce19ac37695e70d221c8c2cb861a8b831464028923081c700941e680e30cfd06762e0894a81c700941e68099033a00941e683cb0ace19a44cb849101c61c6498d86d31f0d19a6012870b2ac1193eb5496ae8c974d941cc9049081a3abc15880eb2da5051631d81448c87192c3218bc88c973d8468084bd1ecd0a967f882a48c87130c25a8d02894b18cc1978668844b478c28b41458562089404996b08283213cacd85dc80fb1e5c33f402580fa1e5c012814102720e3413f826f028a1294b298fe50122023c41481db0dce1b842589304894b00940a0838d04fe04e401882810c950ee62f888f887131aa44e14141804a0504012807d0dd61b943cb81450dd220a4b29867f0d3637b21b7c24524750a96a5f8622828b009437a81451f520dac0c5965304fe04e4aa84145804a051409c838d04fe09bc33c870b00fa053c3cb864b012600c4047809501a6037406f80e126fa125c15286671bc50a963cb80d505764c1437395ef1b2e1a74af084a4828b00940a08145004a344c6f19652828b0094333814106de1bac385930a80fb01f4012836b1f52594c31c86f5054a0512169c0ed23b50a962c091a6828b01f40c582811f520dac012826f04fe594c31c867f0dea48c203ec02501320a940a2807d1b3d0516012807d05a60514256846710fa1a4433f872321150b4e03e863905a61a44391908b00fa18e416986910d3e0a14197887d0cfe008c01a80312dbd0b4e1698469004a05045e942d380fa0b4c22e836d0cfd0b4e22e86390ace19e406a870b0cea0abc4d4407d804a026403e82a5aca6050472f407d80fa00dc1698025054a119c0a285410dea12b414e8fcf2aea1c8c8b88707276e34141c482c4854b01f422d82a506db0a04a7742a580fa09a6333867e828b0254231965280fb051403e8025054a19f41b68059029e125c01b803508c2366413c967904d242d21b6c69d275e4ef4b2983238c7253b2152c09900fa067637a87391c7d01f603e867d004a06740a78490833b01f433d8145033a009214ec0d901b61af20cec6f5033a0e34137827f0272089441483b92ca50896158868b0d02037c152419d8dd61ba40ce407d804a050403e419d88da20a4b29407d833a01f205fc6f70e5901f604c8025029e051437a89970ace02fc11282bb276e0e3406980d900fa04e437586e50dd20db4b2982e7103a5af423642258132107c40888ba828b00940a08144840f37442d6419dac8223ca0a2c6f5004a0254b29964108d61c2c29e86bd01d2139c82490a50b5502fe20f88ee804b009405f92a1053a081c7d48883033a116c37a81452a0238fa0cec29d017e3ea40128883006a0dac04c8225033908d604082350329089618196571b4d067605f8fa9004a0514441829d0292026411286e10dee1c1c9c2846f0646060c2d585e5033a4a148f69286833b3eac2c8819c864702640128145017e4a847d48883040e089401b91c9053a00d41b596571b4e176c2d0819524323364191429d840e00940a296c6844b3ea401b91c906d61bd43274207840e1e5c1124207804a02fc10382250132062c7d38fa911060dac37a82bb053a1c1c682429d8ace0524248818b04c60dac37a89a9053a18941dcc70725ed0a763bd864317762ef43fd8ada844b009405f8fa70cfe081e012963f017d06765ba905515ed038e2488ffc817f00940a280bf11e61bac37286e901c619e4351819d1eea514422e845b10fa242caba40e3804a051405f82250d4a42b4a2888f301c6052437286e90dd65b1c7e48d9f05ae19ec1039575200a242a112c025028a02fc13c869f103223cc37286e90292038c85694510cf6034416b8491040e1a4427384e3044a1ed4160830e844b0b141ab910f02d65682103c6e90dd61a3435586bc81c719fc04c8025017e09e40a4829d11e60ee4a1a8145296e51446cf80e32cea107c56582250eca081c2a7476584f250d4a5b94510dea1a943748fc92d8e1b9437582fb0eca145480288cc840f060c2fc82069217150c2d148cd9f96168a1dcc099004a02fc13c8149053a23cc0a2869f215a514433f869f01aa2034248841f119a0c3c3da91f707722692466c69f0dd21b944668ce708c6525a466c3570d722b2c2b5896a9033527418448119f564aaa406ca0d13162744aa946d3970e2f345f9458f8f6a500a14ec0bf0d3e026439c915e817f009405f8149028a5b1c40c881128a209bc31c8d98826b17c4a9540bf804a051437a80bf05020e3409a86eb0dca1ba41b6881c817f02fc3cb829d0132163c50686d3169e30645c69321182d1b4e8a88b0b23022c3214ec67b01aa) (ReplayFast.packedGroup 6 0x3c6e02784969e2f125c9d54eb3816a3acc0ed4f1185b6463a785c69d0a2a1a443bc80ab10b50db61b686909dc3137c01c4edf835e5ac276ad4bb056a547a716ce630dce38b2427d36f109d3a7e05a869d23163a7c9c64ed38d3a03b426d825f1d9b1a7426d85370a213ade2848fc48c371a7430d4e9d9d3a020a58cc35516313ace092938a9d3f08b410f86a5016a0d548c586fd05ae03bc26d93bd12124ecc6cf921e9d3b044c8124e999b3e42f417280389d2f1ba49bd863b0c724e1c02c863b0c721ba434e83f129461a3c28b4e6389c24c1a716c4e1231a248c0d981b71d6537b698b8dd496330f4458c4d9d9b3a4e1a6f1d36502e60de41f949c993ee27242104dc3833645a2656c2dd1b12547c664808f016649bc93e82d3195937061af82631a2536c605984969b4f0b749124d9d85ca49f26cbc7371f6616526bfc7cf1dc124fe270950922b21b9c49f4d7185ba38acaec8e631ba9352616e90c10d7648924f7c37713dd349eb4985f11e1509e668b82791161344e715920f1b113416319933099d7189cab64ce3846e0eec9fe8ccd00fe056a66cc1130ad527be31d956e8c6f52844f742d98c6e0b62666c0352c6d332631c8fc880d315ec0344cb58e6e58b2658c02522012e660f5959c869700f41a548f982063f4216cc37705b1213e42788f8927f2e6449f4cad8216506a5efc6f326312f4e34f82dd1c8a532c56596b686b31a7c1ac47698d52215a1e4c76909450ed61da83c8979b235c2bc93309117215c71686a711152f26adb89d097435284a77862d091e121c74f4b87ada633242fb861d0a6e56c259cc37120e52c66114844e95a315dc24393a91417123c24396909393586c4e449f78462224a4f4d32d1db9277691880390dd612b42d649d1a51615dca8c93a902a52726118966126e926e60b69622934b087c9f849a38e1e4a4c7bb49958d361bc47e2496986aa050c4fb4947a30e58f21acd357232e09dca6d835905ae0c2222cc52b08b124a62a992771515030e270918d2a1255d42a180eb0185242e16e952491e7524475b47af862e10ac3d748efa8760154a8f48cd8e16468a45dc4e1231a55d414e85371a41220e124801719ad20a626486a710f9205616d9524901b1a7c0a8477b8cc2338a3b2c77f236e169a38cc5671ead0ede16384c902410eae373869084e70e34139960484df30444fe82131719009601283b706d209bc14f870b07560264af2826f06d21bd41db829f24164b440b788148def4b8c28a46d385ba5a22321c3390c850e261c489c48d571b4c494468185b62062334c6930d2a18e4274464f8072472409185a68c9750ec028951e87bf268c4ca427f807e40f213cc6251d3109be1ef802504f2192c13f826f06d2026437a870f078e0ebc1d5863902de579496b464b854e0f7a321d1cf272a1772309c11305890f7e1ef8024879b0a341e5c6270cb90db62a195748503114ca4f4279876e0092122d4c515a104f6309813d042a27e209ec9930c262772071c5950c523b52035c8852c960fca012c0e30502026401283cd07960db415f8279083e01ac7d589c517262c549558b5306ce4d741078a01029e04f452e8245058e4cba09ecfa1058e35248338120827318b413096be80d7026401283cd04f23eac071867906da18b434d82bf079601ac0a7848f090e122409e406b8c864aac316869b06de192c327806b0272419c43e957501d6150c941464fa1da572a325c643255618b434d86f50c9601ac833957501d6332439390492a661ce2325d0ed14b6193c4e44643a55646045c8461b99d61384aba413d86de1bd409e864b0e4e1ce42d581350bee5b4a13cc0e306da11bc04c8025079a0f2c13c8fab178a27145c98b1526a2280496c814f18164b1c5fc4279804a0f34071867904f23eac30d8643249a00941e680e30cf209e47d5861b2aba296a321c6a90c85186e04c8025079a0f2c071867906da0a04316836b0c363eaca50869b17221bfc354866925b2053c5bf91af16e919a602c836b0e5a0fec1f981252c922e82327c7fb12ee28641078c9c8c872c4c9738a5a84f30dac04c827905ba36241a792248c3755bc17282952449170604e82f48b7316e40be8179196916e6666817b1b390e1e39c822f03b5038e01283cd01c619fa1b7c4f71dbe1a42122c69f2935038e01282c301c6091401286f5070e053c0a581392d5e00c4aa840e3848a026401280e31f5609e4174814f0caa0f341be82bf055a42d41b7841f01aa4aac3698d011d2e3b347888f4d04920c546bf436f804a0914071827902960e1c37a8fa929860b6491842e182321abc94f835c81c71a041228139029600941c3838b01320f340a7836f01c60f2c37a82bf055a19a420f966b05c23eac955864285c318cc38586ed0b02107c2a286550cce14cc2cd85971bc63c6c91882e1045e187c3918ce726aa50dc2e0861b0b725b4432789c51f46264a2e0c96913a2170450545b98c3659bc2dc8fa326210dbe7d5836e8d03091409c814b004a0e1c1c5814f01c602641e686f5055a19a406a841f0c661c2cb3586ed0ae61a044d28a0d1316274491046818c661c2c37685810cce12bc2cb8de31e36187491882e1045d19a60a586330dea3ea4ab792308c9f5b442db8bf91f462dd230dced31e2e3a7418a82492266005c6bb85031f02452a122c025055a))) (q (ReplayFast.packedGroup 6 0x3d4cad98d6d175e13bc2b38f58975f2f6c8ab8bdc974f0dc49bd83bb23fe103c9b9951304ee448a5afc69d1a41229e1b891ff081e229c94c944c93f311241dd95ff165a030a453c5e506b60cec22483bb06e257fc49282e3058e51fc207910f08961c8c3908b2d0d221a9c9098d212b663eac4538a5d2a2e1b1a453c9f926f2229c04e8ff8914f17a44538bd093f327e42e08bd4965b1b9c37085db237111265968b5f23fe0dc422487371ba22494346868f077651fc207910f174e4f9c22381d511622ebc2df9367176e1ca47498f0d05e235b25dbce951e1e0bc46b74baf9ebe3d743948f32974f0eec56f4b5f87760a9c92f4b2d86e20eec2078f7708921c84492868f06e247fc45391b688930eec207844915bf0aac92f4a91845a03ba4b4cabf183245f452e458f8cf240dc875835504fa25a42c74a37840a435a4cfc6f12c71242e31691890de224fc16e8e452a123ba493e926f292a3d546b894cb1a921dfc68248f78cc63eac5e246638cc6026454888f7165a443c21f8ade91ef026485c8a908cc74c145db88f7133e2d7c10a8663085d23de47b8adf07aa2d7c8b8867b1216415247bc66311ee0f141ea908b204e2f04485901a90bb19ec9af46638cfa2ef43318adf080a2d7c04c8a91146e198c56f840510b9198e1fd9307165a0f0c3848371075a21fc986899f221e2d7c47b85a5176e08541f981fb0cc62e9c2d98e53047e4cac8a785ff175e17a47ae4663a472198c85e530d86e20f147b1530787fe40745af490b8bca1ccc5db85e9175e1c1c2bf85a309ee176a477c6a30c5a00ac16e94ef1216541c47753058f2e0f0c56f8025087e2a4287cc5770e0e345c24396cf2ae121761fd944b16bd0efe1df885c978743e45e151fd878647f249bc93705e54c0e3808396a5ef297c1338a0ea5db2d841ff8b2ea5d30b746fd52e5a73229d296dc28704ea00e296cd55714314b5e1119338a5ab4dc40b952d184a655e2963c6ed1fc604bc9f052af80ca0234292907ea54f0c54409517382463aec80c4f378e461462785cbb3042a2d6a731c5a90b5615fc7fa49db93b60844b418b849ac7023c04a851499fb1bcc0a68d0499ef33dc660ccfd0b923302003cebd19e23cb46b180071e6d38b62cb8fea85170944012828a917713848b98908836f06dc71640c38d3a030c45d49239eaa1ba4a8441b78d3a13847318923036e1b743738fcb1e154a8613392a09dd7099c77552a1804a29aa496c0251566490c2bb862900d21bcc496870f26824a8401981230c9e16a429f8feaa54315dc3148069125a549a94fc59d0b2e3f8a838d28725d2133a182d071060a3f2a94ac0f72b8d4a4e15394eea50f1474276902aa4770fac1bd51958cf24d7a720c3eb20952d9e0208075277203ec7204ae795ce10145b34dc7a6560a748ca86bc8b7316e46e3523785ae0c326a1c01f1a8513a623584e8a4634cac8d952219be2501c7f89324a4335464b0352138a6e1af2907c27d162d465e34d92068e33225c38c519186aa09f485a407380e631227ecd45712b119d67ec8674a2033b042958ec8849b018c1264faf8a7617fa126c24d06370c6c84e48199fc620624d2d20f22010a6e35186790e1e43ac907829b02da3f24adb862d2c52575c1b7805509264d842c0836d0b590a6e1aa827d21d61a8c33c86f1162e0a5c14d9191134a465c05794db199a3ebc74383a5269546468c88156a41f43ac37880b324263f249075213a1d602cc13e86a30de22c5c14b920f8c5a57f4aeb519184fa2e8288fc70f223d2c6639a8b18a20343ac11c8da12bad338e316919129dd2f265e18a5b1836573c5ed45a58e12169247ec8fd0cf22f2467181569ff327944ff8a010ed2279a4e4c6f10d423f1247ec73704623c94ac591012c060d4c8918ff90bee272497188fca41711bc13194eea40f18b4b5b51ed89c252927c8cf9110f93dd67ba9526a2bf457cadb40539c5a014a8f1c32300720a0c8edc48d29dd470629c8852a35f116c1415191a52a1a628c3d36b2d651b4e31c95ed0da545ee34f84e706da213a8bbc4c90d2d458695a80e101be037404a80912292379cad5515f8aee40e4aa44225844a159a5e9c6a72b851bee1b88e2b1eaa10648a58bd306ae1bea8a5c639035e0ac4a8580af2a3d066e0cd8aaca23f0dd49d2510f86e2103c909510da2ae260a816c3732059430e56592d49ff31cdc7fc507b804a430c945907b02a53fe679291011ff2448a880c4172c3143fe1b982971fc644a4adf446d8c6612b426f846ca18724344e8461b8d3a186ca0081b1028911b6241846c952b11ec54a50bd8dde3bec2bb8ccd0e46165431495270562127c22d836d109142ce26f93bca15b05bca9350a580d205348ef507b86ea048c7f24ce3804a243467150738aae4962821c3711c5536d631c8db4a07b0a749dd4897912e3054b4d8bc4903344a440c502d84da4e5a7fecffd10e6296a811c69d1e4213841b64ffda2fa521a7fcc57f2c013f9614f920a9fab015c1454fd189b6097a7e4c3732a711ef6b5886970a7a44322d8c7bd0b613ece16d884e9f5f1c3c66692af0b0200e27d4c29f02da4cd49c18faf29b2565c8134fa78dd618a27d2c01d0062125c9d74fa18642544226cd3ad09b203ba7cdc6a504da4f84a85808f0a293e1e34e923f1b3a3dd634e848309be14427b4d0f121cd) (q (ReplayFast.packedGroup 6 0x1afc07880d70b3e36a4030817903c222b482984ef17932e9c7614427813e3b1476384bf1d7e131466e804f09723b0422d80d3268249bc0878e3d0c12044430e8427088e091475e4bc5813e3b14290808701e222b441184eb09de171c5dec6e31d85109e06b80d901a649bc9a08426934b117434684951d6a194449d8e7a813f027c765811319ba26945de8ec69783444c6fc4bbd898612f475f8bb7a9d23b025d7c59f1d812e9e0e281c71bf2049466749a5813e15144d2476fa2ca1d96176874f8d1a3ad2330c6670539082e0be8ec6813f3b1c3b28ebf02323ae418c811319ba017c0868d4f007a021c08b8e3d01e2130c9fb8747013e3b2429781e50fdd027e0788119022604346a781171c7a1d9475f8cdd007a130c9fb820b0e9a1e243a48755212205f402f8eb901b6036463286611bf2071c0ef8cb90f36028404f82171a9a3b0c75a84eb05d210ac29685d321fa3af476083e908c63faa330c7490eaa1d1c3b28ebf02323ae418c811319ba017c0868d4f007a021c08b8e3d01e2198486a87ef1d7a07846d4812b014613c476185d727a2070c0e2879b07da3ad2051c0a301420bb40e291131d6919860788119022604346a781171c7a1d9475f820b01b6034c632852d0a523b04761846309ee3fcc2cb8661265a4062105c74f0f621d243aa90911d720c6466e805f1cf6238c89f82f109e207140e383491d8637e410581251a9a36042978ec88ecb046475c83190226337402f810d1a9e00f404381171c7a03c463287651d8214b476384bd27ee1d1c3a4874f0f861fbc3aa87b103ca077c0f08ec91bf236a45d38e7b227e0bc43b74ba78256034c2d085990946114480c476581b6116c7f981191d720c640898cdd021a353c01e8087022e38f4763817d0eca167c6d48ba70a523b0c27f8fb90be2159a5d3c1e101e243823b2c11319ba045c71e8ec702fa046475c831900be04346a7808701e2035c76486050a5e07948298823038a071c2e387651bf12e86824956a972319ec5f4489d816a22045a884e10d4a4634aea86950dce1ba436d86e105ae500444e8d1f29cd20260d982dd10112d7eacd933f00712d460d8858728012cb63849326957b09b442749ff8d3e0c3c86780af1f65276e058848d0a2d25264ed8948934b1b0447b490b898a37d2484d3411bb12276484913d0bb5221e4438549024a2274316918929424b6c7888038913b12148594887910e1bc471f919120b9221ea5086f11c7e02d43518fcd110e1c5c16b822e903b00ac48546d5957a269444e881d16a21b544ff8cac8dab20745a889a5157a1b5416e893f242d2af64d286d5103a2d444ff864a94b74dacb1249ff84c600941c28abc93f301a41f98fa724e5269652d89a517ee009455e8471182e270e8f8920b070926960128abd13f2009455e916f134a2f6c0128abd14b622745c886d513fe5a3c4e18b13841e492c0e849a5913a2e442758bc891fb0b1c90d48d9858e0fec92d4809abe6236238cc5af2aa51b5638c8c1b103a2d4440483fb113a2e442028b1306e20fc41f9819711fa302436a85cd0e52269460b802b249a296a4d2c37d103a2d4416e89a491fb0fec40e8b51113a2e448a784051625202660d889d17222cb45af8c17085a0cec8768a5b101222745c890ed0d3e296a404c81d16a223f416e8d8910124baa5afc89d172220745a88c1b21da00ac52d4b2d913a2e4460d90ed14b62c56216833b15bf45bc85a49f9982e269697f8384931f431c19d8e1292d3495432049258812491a47ec46f1a2e3b6a44ec025157a227421f8b12913b103c5a8881d804a42e455e4719804a2af234cc577215a2272265c4ff1dea44aca078d2a866f132c56540d1866e0344b5b44d38bae4fe2253c45509e2134c96580a0889314d4b044417a4b225921a6c29504b2489214dcfab162908e611c94a100260eec012829a84730d34b148239004a0d34387869b0de249e4aed90fe869b1a6c31683bb081e54d47e486790d3108e620794a123c619f400983bb069a0a0c33c8238869b2e847d589970e3108e6b14869b0c5a5284378870f077600942078037004616049528239074a483c1a6881c8473008c37894a1199a1c3c1dd83a1006e08e4ad683a908b64a4a1d0c03926824bf211cc4150d3618b41dd840f006e4a9434c83a1241d01f60c984a71e86196475f40138776004c20b89250f2e01f41ad9123047219fc492802500fa0eec1aa88fc80fb11244928013082a0eec2078f2520f601f4316869b0cf22694b5b89c921fa338a11cc70f12d101f6492870f0026105c20a823901de01f44b4c633053e430a03ec3bb00f908e61dd8238924b1124012801d005a21d40a94449804a103c95a898f08925284453cfab118a33bc84f888e88930eec40f40138776004c0128f2320f6055a009c3bb02da08dc0098194881f103c1dd8449114e3c8c38783032371229e453840f07762b7c22348a7a3fe074c7d5840f0776229c22391ff03e60dc4aff8925053a4a6411e4925a21e51fc1b8937b0776103c45384472a2a27e4aa18025089257fc49282e310fa1a4459685e51a962ebcaef846f1ffa25a48ab8c1693f311241dd837126f657fc49282e328fe27e43488b2d1a9614540848b5e93f3484c14e8b5e914f443c22483bb2bfe51fc8ff840f114e3eac5d38bb713f246dc15591d8976f) (ReplayFast.packedGroup 6 0x3aec80c827f1d810b4606980db00ba036410d8e3d22163ae40d18cdd010e017c2f28427013e3b1407884eb09de13cc7618ebf08ba508c2698df905a23b2c29183190d7e0d2ca0b87470fca1fbc35b81e920350d2e0d18cdd01a631940ba96c500b21a2409182b085a313ac02e809f1d8a13bc76184f31d7e11742698df92846174c06980db01b2086c71e910b1d72068c66e868d0d063ad418982ed0c860b4484c834a8d13035c069805902464b52321cc6507b60f7475e93cf0c85086e0d18cdd007a3b1c02e8427013e3b1430493f702fa1d243a687510eaa1e243ee8f7f1bf2086c75f877709d613bc3444777884e027c76280f101ae02842ad851d1791086e0d18cdd1d8e00f421393f70ea21f743a48755013e3b14304805d01ae372c9438bc883473b1c02e8427013e3b1407880d7020e043c6a78e3d0c12086c75f84f3034607140e38df9174e54bc76185c70a3a35fc26741a3820e353c04f8ec504363afc27981a31d823b1c0878e3d0c12017421380f11b961d643ae87890fba156c0678c7d02f2167c6d4421b83463b0402e80db18ca116c71641a3820e353c043810f1c7a044475c8ec700ba027c76280f101a631943d18ebf009e269427584ef1d8611742e9942309a6171c6fc81c703be086c0d1811d023e23a42d08da88437147c03286090f0241843bb87dd225e1e0ca58833f0435269604f8ec50a3e043c71e8ec700ba109c63a87d90fae41f43e88755220619860838d4f021e38f407880d7014219840e281c70b8e24eea978df88f47043c71e81071a9e027c76284f318ea1d3e3ec907d27ad09fe75c8e7b04fe432447146b59bf21a26a138ec28cc303c406b80a122fe2f222cdc10719ba3b0421380f1008201d43a3809f1d8a1f0c948405d813e3b14764805d059f180c763412b85d20bc41768e7b1d6a016c3a7405d9d920174760859b1a9e198471e810f01462ef476140a3821e337401e80a3013e3b1429084271bea045475c810f19ba021c032809f1d8a148421380f101b6035c0698c6509d613cc34686891d7e3ad422e8da306260b3c3d1908521a642448668d47282e09fc0f58da902ea016c6fc812b25a90b3e176831300ca0b3c49d82471cf64f84475929503d607bc6fc812b1b511986051808700ca027c7628521084e03c40f286610bd641fc86687d5074e42142ad8cdd09d613bc27981111d863afc75c804f13491986051809f1d8a1484213866119ba044475c83131d6a1ad43ec907d0d1a4f5476146b5884e027c76280f10ab613bc337c68d1d8519860f2809f1d8a148421380f101b60e9c3ec87eb0ab613ac27784f31d863afc8538da2874f00f421390910cdd028e76580a31d72044408a8e3d00ca109c04f8ec5074e1ac479787d90d6a198247cc5c71b451986213907d163d0e9e66e803d1c7a021c04f8ec5084e17ac3a3866e8147021c032809f1d8a148421380f101b6035c63283190d7e158447c87d90fae1f5471e90910eaa1fbc9ed8e83021e09fc0f78ebd1bf233745de8da9007a505c761812b014605d427584f302e63afc1d3943d1fc64f822cdc05d1d823b242cd8ec3020e337404f8ec51d92109c5ed86611d7d2f6e290804125f519867618457021238f40f2810b1d72019404f8ec50a42109c07886611d6a33a4ae3466180aa3b0c083809f1d8a198413f8bc585fa1d3e328828a84ff337413f8e7a8cc3115c04f8ec50a42109c8bc459b821238f40f2810b1d72019404f8ec50a42109c078859b0ea242443ee95c70ac21d3a2cdc1091c7a07940858eb900ca027c7628521084e03c42cd85611d961a3475a95c7178a41f43304bc5821238f40838cdd084e00243374661884e027c76285210945166e0848e3d00ca027c7628521084e1f643ea907d178a3c742f5405d9d92166c02e8ec30cc2353c5e2c10b17891986764859b00ba3b0c3308cdd02222f1675c831906261d3e3a78eca8cc32f1475c81150cc12f1621382a90fb223ae84894108cc3017476180cd013e3b14290842701e219843a387510fce1f74a6e46619c7a00f4213866e80bb027c7628521084e19843ec87d721221f443aa805d1d72042c08a81111a9e38f466e803d0cdf4fdc763405d813e3b14632831706320c4c75e8ecb1d6a23ac6a784ef11c639ec128805d1d7e016c337405d899e372c2e385c9038a01746fc466f81b6034c22d803909623fcc337932c91d7041c66e8ecb013e3b14a7494f51d7d1986213809f1d8a03c42ad84ef09da353c75f810b1d720c645e2459b9d9201dc6a781070216042475c82a919ba38f404f8ec5084e03c4105805f0fb21f5484885eb000601d2154c427013e3b142b086611d9501de04f8ec51d92148421380f1010e01dc6d4806103de23aa03bc09f1d8a3b24290842701e2036c06c80d30b3638f408782a919ba3ae401e80771bea1d4427987dd1d7e15845e2d4e91d952ef666e803d013e3b14290842728d1166e76481e5010e027c7628521084e03c42cd88eb8fde208c3ea85c70ab613ac2778bbc8b370824213809f0c3a23aa213c09f1d8a036c6328ec7098a12fc25c8cdd1d7e3b040888107021e116ca748eb91a9e38f476586bf0c120c645ed8ec9084e07947f58bc50b3601846d44bdb813e3b1476384c519ba044475c84b91d8212fc75f94e91d960c64291810f1c7a18240838d4f010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6940858eb9020e04ac76480a31c7a079404f8ec50c0e017407880d7268e086421581751d7a0e8c5d0400182563b240518e3d013e3b143038521084e03c404380cd0ab61f5c3ea87db0eaa1e24084934701420004021803d0bd639ec66e82b31d720cf40524109814638f403b80d7038a071c49d40cd813e3b142798ebf00ee027c76280db09d613bc6d18ec2814701dc0958ec926c637e40f5805d0146094c06b80d901b636946a78087021e337401e81151d72027c762812b1d92148421394112d821d2418b831906261d5475e8ecb1d6a0fa4173868d05d257ac76140a381ae036406d8da51a9e021c0878cdd007a045475c809f1d8a04ac7648521084e39eca0896c105e21d2418c83130eaa3b2c75a95eb0cdd01de095805d0dd6171c2ee8077038a027c762812b1d92148402e80d7025e53040dd8ebd07de0dc40f88eb50146353c083810b0212337475c8e3d2872181c2158789230605d45d040a380ba01dc0e294c11d7a04bc06b81bb07de3ad40958ec903e2027c762852101e2028c75c8115022238f466e805f074e3be2051c05d00ee071409780d703760fbc75a808b29823af418e812b1d9207c404f8ec501e2028c66e810f1c7a181c140842b043a05d402588da8147027c762812b1d921484213803d09a101de04f8ec502563b24167821b1c7a043c13f8d4f02563b2416880cd00ee2ef476080a31d850b4604f8ec5084e04ac764852104fe353c10d8e3d021e33742f788eb0fd5086e04f8ec502563b24290805d01e2035c30381e505a23af410d8da90bde1eec3c5821902f23b1a168c12b1d92027c762827f1a9e0a049a3842b1d72044466e93d31d8d0a060958ec903ca027c7628607010e148421380f10f061e2c3ee855b0e5213bc7658ec30d1a0c7403b87ef00ca3b0213fc09f1d8a04ac764852100ba03c406b810b02123ae471e860703ca069410d8ebd08564d1c3c187e70bdd086e09681e5074605cc2f781750f761e2c10c41a5813e3b140958ec9021238f4303810701e236a4ab595050f0e424410d41a3823e36a2095c05d013e3b140d18ebf04fe069466e93b90e8e1d343a887c320ca1f3c3c487dd25223b042cf8ec71b5204ac8658ebd1bf207b409782811c7a4d8c2e385d7099e3b0a140c6091f1e4a1c0e28d811d85069613f81a31d7e0174213809f1d8a03c406b8111020e043c1408eb91a9e38f4760808709e6167c7638da90c1201840f090451d96012c0d287570eb241ac3f087892196170ca828df90b1207142a690a0834b0174372809f1d8a31946e581a5038a071c1768df91d6a49a4753427f84fe043c71e82811d82167c76381791b510a060d18ebf020e353c022809f1d8a13cc94887c50fa21d54330427f83463afc04f8ec519ba09fc1408ec084ff167cb6241a3813e3b140d185230a3e2edc765421b99ba109c87441a39d8e068c02e827f19ba086c0be96c51c7a0e8c8ae427f80ba1b9437580d3009e09fc2d4845b24de4d04819427f80ba1b9437583a3025a167c0c1930a8437068c02e8427013e3b1466e821b1c7a182413f8da9074604b42cf8ec100b2356c3c487bf0b86162416881df1bf20fac81942d198fa0714154c02502b509fe10d8e3d084e04ac7f6822d8e9a43a2095c21b1c7a078402e8427013e3b1407890db1f6a432c1c780051bf242c4214812a8437017421380db01ae03646d28d4f282e1d1c832821b1b52432c6fc94c107d608b48e7421b80ba0e8c096840d04664c020d1c05d0dd21b943758427013e3b1406d80d901a6319475e81a31a9e086c71e810f2216337475c8317055207a40f68df91b52167c76082d1282e1d1c3e188a927aa114476184d3258e13ac13f42d182ea4d941b881a68553337401e8087084e03c487a421b9d7a082410d8cdd0222013c2238ec7043633740888eb908560c5c0f181a31a9e021c02e8427013e3b1406b80d30c120aa40ba81791b52167c8248ec12682019422883c88553021c46390508437078c0d18d4f010e0174213809f1d8a03c402f803d1d8e18240be812b27ee1d1c3a690650fde1e2418e84011efe3e3c88c8df9038a36a41f787928347027c76281070216042466e8eb91c7a10ac0f18ea31d8d04ae304817d22124fda02ec427013e3b14078805d1d8e068c66e812b1a9e042c0848eb91c7a18240be82d10552086c9fb8ebd0e9a10ac0f1941c85a33194291851f0a3a3b2c7608ec30b2e1674489421b8256353c10d8ebf00aa3b1c0d18cdd021238f40be809f1d8a18240858eb900ba109c0788c6505524fdca6787510d7e1f74765855b0a9613ac893865e8553086c75f812b1a9e042471e81a319ba017404f8ec501a63194002803f1cf60aa47608ce11b5216842cc9172855304ac6a781091c7a068c66e8ec700ba109c078859f1b520784882421b9d8e068c66e812b1a9e042471e817d013e3b14304810b1d72109c2cd8b670ea21f74154412b83463374763805d013e3b140958ebf04365b143c78bae843704ac75f82d101a6036c02e80d9043638f48858eb9034633747638427013e3b14a0b91650e8e1d4417687cf0fba3ad47178ecb0d1a5204761412b85a2034c06d805d01b2086c71e910b1d72068c66e8427069604ac8b245d38a3a3b0a1a5c2d101a6036c02e80d9043638f488581a319ba027c7628c652d8a048c2d0859f0b32) (ReplayFast.packedGroup 6 0x505c0e441ed819a3b040f6845b0b26016c76281eb19ba03fc76381091b520694005800118ca18243018e3d1d9214fc0fc935f1fe6082c6fc90cb1fda1d34a0b8cdb1a9e39ec04781d9253e535c11e420b80b202440e981251d4a3a9a0f6c1eb19ba016c7628ec7019a3b040848da9034a16240058ebf10d24ee43a3906503da182410541ed801650649dc41eb80b63b1476380cd1d8204246d481a500c23fc471e81030c12078447681ed1d7e07ac2318069172e3b0a0f6c05b1d8a3b1c0668ec1021236a40d28ff11c7a182447681e10206018422d81eb8582399475c8ecb0ac2148c18c8742834b018400084bf098a3afc66e82bb058253a49db8ff11cf63ae476581431c7a041429183190d7e18240f08d151a9e36842758507115a023476141099d8e016c76280010212131466e8183276d0426763805b1d8a0334760859f1d92180c005899903063374763805b1d8a13140668ec10b12002c2cf8ec90c0626642e181810f7e08b471e40cd9d8e016c76285890016000425c857703da048c0f586090c0638f47648ff103f2043c0c0915d0b4233746a78817047a069401e801d038a053475f81091d864d0406641ed83da15dc763805b1d8a12e424e80011b5216a4387821b19ba3fc402580831c7a0524304890f15162b6420583612605086e0058d5b19c23fb4105ce3d03eb432c9b18df883db3b1c02d8ec50972147c24e800b0002235c0fa8da90b5617f42fd80ef0622243c71e8ff119ba03fc3b1904f03da37e475e81d31d4e104484041f590d2016446b8ec700b63b1400081eb0c12180c71e8ec91fe207e4087818122ba17ec6a78243022203bc20a890883d73b1c02d8ec50972162400589990b86060c3df8d5b19b90696948804509e616c202dc5670002016c7de8ec080b7345c763800b0a1613fc6a78ec300b601b404fc1832271016e27f8ec30a4a142c65d8d4f013e38f40328ec709d616240008da9034a06ec25e805a837738f46d481e101ea002c09b8143032a0aec1608e7b1d72010c47182f10eae1d4c834906b21aa0c4c8658ebd17823ad20d2c4570016522c9ea91111d921f242e385350bfe3fb40ff80a3a19637e204fcec70016345c28584ff1a9e3b0c7f8806d99ba007625e84570a4a45e4a0b400b800205d40518e3d00163b1404f8cdd1d8e5b140fa915d0e1e0074121901d132e15dc9ee91b2803b00940518e3d00163b1404f8cdd2d8a4574387800102ea07d409181a518ca3f340dd81c500da4e0430a8ec90c3237e400e8d4f007a03cc8e6938b1d7e129c76185012a7d06ee30c86151a2e15dc28493dd1cad069611d80992b5101b603681d324be06ea096c3331d6900760518e3d003a337408796c4803b05d46f8400b801605d46f8801c821f01440ec8d1101323fea00ec00b014638f4855805103b24fcc66e810f02ea000400e81f51a223f6c6cb823c821f002c0518e3d000231940ba93f303b2143c7e381f52d890076b628cdc8017002c00e8ebf02ea0004087412b89de3f4a087d6c500b7339466e400b814638f40fa81752092447c0518e3d03ea016c00e8ebf1a9e05d40008c6500b23394088810f0122024c04a8df91d6a3b0c00581c50476054c21c83692af9002e66e803d01f215146d5800b0eae3b2c83e94e91d825ae49ea411199ba00f402c854508be118422e845b21e63b0c76096b9291e3fea087c059223e1c3c0fa803912120cac21c802500da576c8948e028213319424f845b1d8635ec76040cd812a016463288e880b7007475f81750002339400e8ebf019a00946a780f9014638f40ba8c6519ba0b1401e8bed00b619443a487552d8a45747fd95db0e1e07149e38cb0819b05d40008ce5009b337401dc4c51d8d00766a780f902ea0004279801d096613047608cdd0576020c1608e7b00463ae417888e31cca1d6c76587b10632464a00ecd4f09e6011402680cd0076042404a8ec308aa12040128589005a00740ba815882130cec66e805f09e6011407c8087014638f40ba80a529ea37d43a48751212218043aa87dd1b961fd42ae81c505d21f1cac881dd1d7a0c94361403b809a33746a787c1007503360268cdd1d72353c47584f30eae1f4c3ec87f522420bb47658eb50d1a0a4c761404d9a9e0334011804d1cf613cc1608eb911c61d5c3ae907d0fba44847658e6501e34a4476040cd82ea000404140a58a46148476593b11d91028e1058cdd013f05d400093b680ef00940ab405d804a056201dc7512821000606980d700ba1b9405180011a9e041c01d81c500ee05d45d0836900a2486203bc0011a9e041c66e805f02163ae40958ec9014638f40f2809f1d8a181c03b852100ba109c07880d7019a3ad405282e921d21ebc3a3874d0ea23af43c487dd1c8208747978df9067e3a0a066c05f03ca1484ae3909121d102960008d4f020e337402f810b1d7204ac76480a31c7a079404f8ec50c0e148402e86e90dca1bac07880d918ca097417395f107d237e475e80890856507a01dc0011a9e042c75c810719ba04ac76480a31c7a079404f8ec50a42109c07880a50f0e1e2484894391d6a03345b38cdb00ea3afc73d803b1789033602e80011a9e041c66e810b1d72027c762812b1d9214840518e3d03ca02943c494391d6a09740d2812d01ae03640ba8ba106e20da402882e70152054a052c0011a9e)) (q (ReplayFast.packedGroup 6 0x1600481c50c0201f475f800519ba013471e80cf1d8a00ec079800b282e07b43a68ec90f1257da067c0cf1bf2013471e800519ba01f475f80091d8e024407981c50c02002c000810902223b0425e94170e921d343aa878904324f4c0f18ec91d7a14d46868dc91d6a1e6c75c41118a6615aa084c03d01e63194275850901423f2c3ac8ec90f124f4a067c04d012e065c0ed404d800a337401e807d1d7e01640e28009001608ac0e98df9019e36a4091915d270204247628111009a085c27584ef1d86025437194230d323c7c0ac8fb7093101360268ec4821308ac079805f0c02002c30a8fb91d923b1c761801d173217247608311103614cc11740cf8016079c06786151d92432c3b690572856171c2e48fb91d85033e08f81e700160ec47628cdd00161d1c01d9416800b01f475f80090002001471e822b19c900160028ec5001201f475f80cf00023b1c04b81c50c02002c10481db02123b0425c851f02ce36a40c18ce482cf0784a8280150f05042602c81090286020a002c00900fa3afc06781c50c02002c04f91391fe236a40a18e3d2a0a1e1c83580051d820424051400580fa3afc04f8da9038a002c0048601019e3fc471e95050f0a1d543c3906b0f060784030913902860004486808702c600143af80a105d213ac9da845d1d8615ac29280ed0a6e1fbc1ae8ecb06323ae2067c0f901ea3b1471e822b227101f6004807d01f203cc07a8ec519ba38f4025822b1f7501f6763846f038a086c6d4807d008a087466e40459bf2011400486010016130c10b8cd11972505c2758ec51d861d3429887891efe38f430a915d0e1e50f49c086e30b4501f610d8da908de07140048601001631940e98e3d02ce3b0425a8453041613cc2788ec51d86087466e9093282e3b243a3874d1f961f0c3c482190d06033c03e421d9a2e0172105c0450016085ca058cdd0b1201720b3c1d31c7a086c6d48045038a0024300800b02ce13ac05087590f1208640f2820a82cf074c71e8045038a0024300800b043a02843a987590f9e1e2410c80cf03ca3b2469181671d850876279822d1d89086e004890d008a071410e87c90eb2086c6e580a11d823b14275822d8a6600042b5421d838a0024300800b1fda1e2486595051bf2074c71e421b88a612d4022860100164f5c74084a327aa3b1476480cf0a5a3b0c30a8ecb1c7a1d7c174942f0eca3ae210bd41701e61eda105c59f1d9107d6091802529a501e666e800b00f100563e19065094600540b141ed8206002c01e94170e921d343aa8789014236ac7bf84eb0d690176091804b030601720e4cfef2521016e00084eb09e654a46a7400980b600247638025207e265c1c0843f06be4cdc942400983921c4476380091d7e002c000908b0e6a3f5c76284bf03da33749dc87470e9a1f0c83287bf2522171476086090b3e38f46d481f9219609040e98df883db422c76380091d7e07240008fd71d8a12fc33187351fe238f4304867b05822d645da8eb9085646020e4c7111d8e002475f805b00023b2484587070e461cd40e48cdd1fe2012c0418183057638f42d585a71fba194c302867b0f42160427b93ab1d8a3b0c1da8b95259221ea0e4cec91d8e002475f800b0002319402084c3019a38f40e486031d8a0894ae9805103b243ba0e4c00b1d8e3b240048ebf0082130c0668e3d133217140c087df1b52573483281f4819b181487193f68013082c0e48ec100b6002c0008ec7042e337425e821b09d607b47f6821d1d8a147c11680ff1c7a002483e87cd0fb21d442ad94170c06353c76481d929aa07e404c8240801313ac10581c91d82016402d800b00024f542518ec308a20024833850526c25abc03a8d4f0c621d2406687551bf2028486581c51fb636a2116c51f097a31d43ec907d2122128c00493f6843b002c28584ff1a9e0074761421b83923b0425e805b001600049da845d1d8600749ea8d4f0f924fcc6d081d70f1238f40e28df927a6077c7648c7d0ad23b1210bcec704160724760805900b6002c0008ff10106060c71e80251b5216ac0f0815b038a085c9da856908ba3b1476184b918fa417c9ea421780b2016c105802502b607140f08ec703923b0400584eb042e3b1463a92dd18f9085e0008fd684170724760805b001604a40918125200236a46fc84eb03ce447c865877520d63fb43ee87871d8e16ac2d485e50e0e4a140f68cdd1fe238f463a8ec50a16353c0e380f520aa085a0f6c74d001612f46ad94171d8a142c6a741c980b2016c6329005039207ac09381ed0c5646820f6c45b2da907ae01294d08393016c02c845b092640146f981c900b60164802864900b2401422d84930d423194996866b06dd072602d8059200a116c1448493110e07246fc808909d6002c01c81591d8e53a476581eb1fe2060c1608e3d0cfa46546d48eb926861e84764806106321df476241eba35e53a47658e7b1d8e091c22d84eb0c7a337401f81eb0cf24654ab484f71d923b147c98603121507ae66e8e7b09d6002c75c94410f221d446a787dd0a1638bc76241c980b6042602c900501220494743845b09261a8408481d70cf252aa084c059200a116c24986a1004a3b72066c12503a6420404c8edc80b7002c2c4805b1d8a3b1c0668ec1021236a40d281eb19ba07b44cc8143032a277c10485c30fbe1efc832874d2196) (q (ReplayFast.packedGroup 6 0x3b2a04fc31100121804005805100ae353c73d8087282e03cc3a38823213214bc166812d1d9501f60368ec91d8e005475f8005001638f403a8cdd00823eac06640758096345c154406d82be005400281ff1b021d84753952f1d8616542e3805b00da065402582a880db005475f80090c0218540c68ec520e2337202dc15702aa015c0c5404d80824fda022c045002a345a022c005008a353c02681f51b5101360af805b000200140228d4f1e0e1a9424e80151d7e00240058c650b5617c42fc89791f9637e40e48ec4808b127400280090c02002c0268ec5008a36a42d585f10bf21854a978e3d00da37e2022c05b002a025c022869d0a2d016e03a8ec30a4a016a03ac001000a54a46a7804d1d8a12740048601001601146d4805b2202185471e806d289237e2036d5991efd01160268ec51d8e005475f84b5000a00240058eb119ba505c3a387c31d023b2430a820327a238f45d3804480b73b1c00a8ebf096a0024300800b032651b43e4404d9d8e005475f84b5000a0024300851f00b603e43a7855a802b3b1c002800b00ea3b0400a8ec524fe353c0268ec300da01f403a8ec1009a3b0c2928005002a3b1493f8d4f00121804005809f1fe236a471e80f502ce071c18185ab0bf224ea03ec0751d8201347618525000a0054762927f1a9e021c03280591d8e0024300800b097a337404f91391fe20aec1608da9004a38f473d8eb903c2010c17887af0ebe3af40e38df9214207f4a9781bb1cda17cc2758cd8809b000400a8ef51d89005603a8ec11d8e001400580010a3e12e403e804d0fb21f5484880a51d86033c6a7941719ba017403b818d1b5238f40f08014819f141ca94404d80ea3b0476384b90012180400580cf19ba01346a7946f282d033e03a8ec100fa033c763800500ee063471e8c7509d64ed2067c005004a569a052cec70972537a03ecec11d8e12e428f800500121804000807d08ba01a47618da11a9e03e4095407d8b2616247608ec70972147c2a280090c02002c2e187df0fc21f0c3ec93d51d86028c2f8807c81473c7c30e407d8a764fe46d784eb1a9e03e42ad407580b23b1c00280090c02002c000807500fa33740418ff103d6060c2c48da9014a3b1430e81a50b861f7c4b585f120ca54bc05140a580fa337402c80010106060c03a800503d60024632822d1f8614247e5407d80fa353c03a845b00b200140058c65014a3b147e0870b03d6164c11684eb23aa23cc1748cb12d563fa4049825d0071029603e8d4f00ea116c02c80050012029427584ef1d86025429c93610dc63efc0f5912b24ca04d2052c00b1d8e1314a0b87510fba1d343c480f3000a0024300855b0a42148c28e8ec91d963b0c6c080950ede37e475c8f7f014a38f203ecec7000a002c93f8ec500fa337407f84c51ed2013203ec00524fe3b1422d805900ea023c01c80012a523c1c763800918ca020c7f881eb03063e6c30e92712c1e164c6d4935f034a39e499882d901a901d622d8059000a00240058001006600b408e8123024a36a46fc81e700ea353ca94927f02c61dd43ee804d19ba020c7f896110c3a465424b404d800a49fc76280012a523b1c004860101fe1314026407588b6048c6d481251bf2079c0948127023a3b1c0048601001631940b1906b1fda1e1c3a68f7f1c7a3fc466e9417098a011e762803b8a663faa00cc00500121804005805b277243c481540059d8e00240028d4f00ea002c01d8ebf00323b140ec8e3d03ae37e40ef8601038a040c10c878721224ee466e878b0fba41f43c184bf0c3a01f407880470dc6156c2768ec280fb002c01d8ebf00323b140028d4f03b238f40eb8df903be002430081c5020608643c39091277233743c290570b8e21a4a15805d1b51011e291851d1d96011c7614075801600ec75f80191d8a00146a781d91c7a075c6fc81df001218040e2810304321e1c84893b919ba1e2c3ee878309d63b1c30e87f7097e156c2918ecb008f0adc3468ebd1c863ad200cc03b1d7e00146a781d91c7a075c6fc81df00120714300800b0032337402080fb04321e1c848807509863b1a00cc0051a9e075c6fc8051038a002400080190a66020c0c18da90ad6047c3008c650a0614347618fcb1d92172429387e8803300146a78051001200046328ec1003214340418fcb030616aa00cc03b1d7e114c76384b500ca00146a781d91c7a075c6fc81df011201440e280090016000463280bb00fa24c418091151f9639ec75a8ec9008e092c740948b0f8a162400c805d034501f6300800b00023ae408082190f0e41f474096db1d9100ee0028d4f03b238f40eb8df903be071400480010076142c088807d19ba0b0404f8ec71d7215ac6d481010a6a047c6858ec880fb3b04300800b01f608643c38789212201f473d8cdb097a3b1a03ed0750a16319439f82fd060a3ae475a9101287100ee0028d4f03b238f40eb8df903be0714004860100163b1408182190f0e424401d807d19ba5ae4874407d9d8a00ec760851f000a353c0ec8e3d03ae37e40ef80090c02002c0e2810304321e1c3f08ec70972059c6d4805d0b12170a01dc0051a9e076402880090002116c01d8cdd0c3a020c9af81430cf2401201dc0051a9e076471e81d71bf2077c004860100160714762810304321e1c848803b21d1013627585070ba6156a01dc03b1d89) (ReplayFast.packedGroup 6 0x7c019802d0e1e4fa4327853f27b10e8e7828f2d085639321cbc70b2ca10da63b0862923ad0cfe6ea83f2867b0cfc19e40b98afe1dfa05bc0b7212e02e21b2c58326450d2e32890f6867f54640ab84b126be15dcb64433dacaa055a159c2b3176a16cc5d243258c66199c371869085db0bb4a07431d9f163e6432c8ee485930b243964007823a001a189c02504e90c4685c818a860f36b432c8dcc860b18b44789207053a296a180c02515410bb6019802d2c22350a167c2d90e0e0b3c0c582ed0bca17a44bf857f0b46456c3d242ed930a0b6433d910c859f0b3c4c0867d05b10b3e1768025009a11c416782d885db25f415b82ed130211e4012804d22fa253434f81eb13090bb615b897d05b226142a992590cee260a173c69f03d50b7e01283d885b33eac4c342cf859e1a9484d42cf856e19ec4ab8873059e11bc68b8950859f11ec439867b12ad0ade47b89a10cfa1bbc167873501ce253c04c804d056e07b2167c989059e19ec3fd899c859f0b3c4a78025009a07bc15bc267056d0b3e4b68989004a0b3c4bd83ff0d3e0134168c42d213e0cec1318c4f06110b3e1e1881720861bec1fd894520261e5c4cc42cd8bd21cc215bc8ff25f10ace2de85b7007507d62029229085e0d1c0fa42a99a2e2b4487c406fa94201ba0c9c733032503d69bd80f4852704bc91d42898d3e48da143c57708d90a063198db4822f0f148b04015822e005213fc3c11f9109f61de955e84eb3eac55f42738d7253ea127c70b13b9092eb18844e8487092479442418d3e205211ec5810e2508ee8b383b8845b1bcc5e641458c66051210ec657072d08661638f9c83df07bc10c81ec84372d841a18a388433086433e86792c525284207862d06e21bc4952828311de23dc7d58b6114722f0c92642198cfa3eac10bd0b9165d07be0f6867d1f562b820f6c1ed16b6026454681ef15b63eac5df910f21722ca2105c5770e6e187c94594731ff6169a0f7c1ed16b6026421f8a8c83db07bc56d88f703da085a0f7c1ef0415085e3fd8bba841700945d98429042e0dc410582191e16084c4cd89e1229e0fcc5d5819722d2050c5d1421991ee082c1b88c9d1c5628ca10bcb2921722a32105c3fb11ee46040f68bba83eb0d848e39055208e400c29781e51d1907b67d581ec83df3eac9778bbe83db19ec5df41e7960a10145c141df8376077ca9881e683d7226c23c86251115079e7d58ab303ce19ec55741e7956229ec0f387fb14c9079e558918103be0fec821962683bf079c53d8ab103be2abc9278a0683cf2ac40ef8aaf1f562acc9fa8a97125249620efcfab0cf62aca0e6c6f30aee11b468241c987760a7c34f8b1683773eac55941a58d9e0f8c7cf85ed049e4272037c06f11dd062e7d58b4d0cfa062a0d1ce5d2b25062e0c58fab1699062e0c593f50cf62d245938b470346062c0128b1d034a2d2c5a486a9249a287c35283c30e121bbc45e85771df656dc4e88069199a429405a9019225a0c320d1d5bb0075062e0d18b4d164e2cc45a5855324b2062a0d1cb271662068c5a341a5804a29c421f8ac4834711e438a41938e6a09120c5c67b1691059ea63837e81e703cc50c405ba81a48ca026c95f12ca059c4b08557009a016a0b3c05b0e0e016c399867b1146256c4b18965201e1fec4ae404d882e0132030c8810af20184a004163860e07320aaca0923e22922096c9b317ca16dc5d8412b804a2a4a08ecf331e5a12f467841118c5e194a084c4130899040e16f922a81f31bc48b640f59baa0fc2079d2a1161d03c60349616819b5844a8c40a5804a29a204fcacb218101f62ec877e80f309f447740758de258ca037c62d2a1209d414381b909ce00e2036c56520490186028812503ae054a02dcfab12cd013633d8962808b02bc1854041a78633fa01dd25700822db433d867d00762f9a020d2571722495c0128a9d08522fac0208044808f1be417940458cfa2f9a020cb6d2562098c1338a41087e2bbc9908b3706e2344a01dcbe917d60104520803b24ad01060129483153900ee5f486a90dfe46c4a254019a556392200ac6150ad1002e6ed90d50f51002600f83791eaa02da002c1f106c9000600a80091a2e00046d48123002a3afc76380051d623374261804d00b638f2004c0011b52005475f8ec7000a0024300800b0e9a1efc68b8eb119ba130ca354001802a3afc0058001024a37e400c803b19ba01043dc80788077000401d80451d82002400a81290b2a001403b818d0c3a049c01a801f005a00cc63295f926bd00ee0008129024e00d40228ec118ca00ea00cc129024e00d40228ec1002a3afc7638c65097e011a000c0151d7e3b1c0028001098601b2000c15f002a001400c8df900c20004036c07519b9000671e80151d7e3b1c00280090c02002c000806f009a06543a687891efe353c04780511e0e54a40aa815300d2590c1394061803237e476380050012180400590cb0eea3fb43f1874d0b86162402d8cdd031a01da02dc0151d7e0014004800b00024ee4a0b8ec51a9e18647839529286a534a00cc061002a3afc002806d1d9207bc03e9363034e21a402d818d19ba027c76285210031027e00281a7002a4d8c434805b031a3374004823707b6171c0f980451d821804005800118ca14cc8ba8311013e43bc7e68d4f010e505c0798747224a208c761852f0d06)))) (q (q (ReplayFast.packedGroup 6 0xec610383590e4602bc0d78337828a5422103c2071ba202bc55e8dd1016a0cdc6e8837583861b8c37787070ff216b427480eb1bbd0cde05a83c9015e02140d791b50071081e1ac8723010a081c04fc0a9015e02d440481ab035e0b746c4809f079205148c3420786b20cdc38d84e70386118c2348206866f02141ac8dd10e4602bc05a83d9280a0cdc42780390dc6070c1d881290ffd0cde05480b506ea57540d684e5066e3f3a1ecc0af0dde0b6c3478039025204bc88e43b991c20e9e7cf88c086b31bbc07342a9804a0d62137c26f26260aa21acc4fb21350aa61548351a3ca211a154c26f010a0224045835106b2009444693190db60aa4aec83738d3e0b746f6435990de09bc4ca8933004a004c4469201115d0d461378ad706aa21bc1378ad70676021c04582f485f3219c164426f85f209bc9608325923e0c0e044808d1dc50be6960892a84df09bc8f2884712560be40db89031c1a250217cc025111a219c46142c9804a2232154ce27118509be01284fb11b9094e16e869f22b2248cb2e8694848315f42bc857b0792053401c41bd93fe015c42741b981da3f420a4c69d0a22146405883b4826b3eac355411d8de6265c646410f8d520b22072c1ef1525007637980191a2e4a2c00e86a3247a121c31680d50372049c09b91a1026a2e1a06ad4a10d464b6c3408038803b007404a801b00d23f9c9458d17033a15dc379867f0e1618cc9a48241265a468cb21837a803b067400c801b1fce007407285f92a5e4a2c034808f29fa27e406a85f7015a345c28586a51f564aac33f810f2c1a0b7c9db8f3319e21314798410f8e164a2c2bb86f3265a52cc71d825281cb006c68b850b0aee18740878cd50b4d007600d86a50de614547e5801b0d4a145400c8fe7033a3f0c091801d0126037406f8dfb0731007600d86a50aee1bcc078867f0e163f8c17c401b833a15dc00d915d003a345a00dc01b1a2d020e92181de8037006c0ce82df030a15dc00ec06b2afe19fa00dc19d0036345c919806b246a118400e8fab2a12035420f92ab1e5a047479984b902923cc200ec0190aee102c00e80e51f5609bc0418fff0da90396035957f0306159c072408393ce2dac1098bd4803b3eac5dc89e504262d8200dc01b246a345a00dc01b1a7e393c00e8e5109de020c0de8e4d0972394a0dece5100d6392c25f8e5280d7116c919401d803a4904726401d9c9e01ac2b3801b1a7e00640ce8d172516394ca079415037a052466584bd003a03540ba88db11090526a5f8183022654cc2b540839f562e7a035c3030acd00a62d596d70b4d006e00c87b5033a4fcca9491f701ae006c01490491a2e48cc659845b01ca0ada014c01b003247dc3da819d0292345c919845b01ca3eac43c401b9a2e067416f8019030a54a406d91f727e615dc9198f8108c2116cabf801b0c461c8caba401b8b5600647fa950920dd006602d8577005205340a1819d0de604ec0a780830b2a01ac34f80e7028a006400d83250886076c154826d05fa478434b42a980521bcc073819d0286016c0a78577029a020c2ca806b0d3e04ec0a2801900360c942218549086a0d641e489470cfd006e0ce806b0de6050c014805b029e15dc0a680830b2a039c34f813b028a006421a870b0552503400d8358864b016c33f819d00d61bcc0a1802900b6053c2bb814d01061654073869f0276051400c923d0b1d0aa60ce85770de61c2c9a4824106f5006639c93811f56107c16f869f2556006415b804d13260b6408e898f064a0dba00cc41f25563ccc678880502fa457400c406b8aee165409d805b005205340a1819d00d622d49fd82a924e60dcc86e841310ea4e7c9bd42a98aee16540a1813b090e116c66a930a80d743ec1b9845b26161b940354253833a15dc379870b294e0dec129961c847702d4112918481073fc4041810703b5016e68b8143033a15dc383957108b604ec960814f0052053437984010e66397c1d38373203244a48c7805b0cee0aa2014c143033a15dc379809126ca053409d81d700521c1c68b85a908b6100401c90190e460be2014c1d70de61a7c07380290e720d442208ff6805304ec048814d05621a7c0a781d3028606749b286f31a2e54cc01482dd05b60dec01c83b904764b4cb694029828606749b281d32a662f7c09d8091029a0ac434f81d70aee451434b96b126d647845d4965d005217e41ec4351827602440a682b10de6039c34f81d7028606749b285770e7210448a28697061a5ac41a88dd129fe1c2c7f1824e88231bcc073873903a606746dd910684833f8c31d824088173eac09e4401ab061ff4a9e419b833629ca1f1d0d1061d006620f8018879300dc1bac69f0c760b6c1d84373807249bca2142f9a2520c32016c02d02a506762bb8025033a0dcc1ba928b05f202549b0803908c64e6c70742f9804a0674374837306ea4a2c1dc83710d3e1c3c2bb86910d2e024c16b80391a2e116c90488490b52054c2a1817110b602a41ec90630d3e1ba4348869710b60be41e443d98be2241a1e4c54306e2159c8a481a7233d0ee634f83b50d2e024c01c96112a32120c9de43b5812a3b821d8c6932b5e1a5a1d3c0391cbe054a0cec8b102de1a7c945814482df15dc09d802d0b2904f609e819c805b00b42c1816f06ea1c3c01281570de64fa47f489d0805b0f040b7911f006a) (q (ReplayFast.packedGroup 6 0x38646b381ab12f1030600680c105ca0dc4384800f0dde07140428089010e11ac3479447265a00e40288059078632a46988d6507da4d8c4d18d3f1ada424c6b540c1801a0f0c1b883f7010e022c0eb8d52801f003437780c10e120f0c00740c1801a000c0db805b0182218c49392e71149030606088591c1a21aa060c08d010e022c72c88ab12021014380872f09f2178a02dc00d11aa016c46881b711963834470405b86062352007c371010a0224046808725be06cc20d84191c3234c41fb84e51b4a0b94347953b2b49003600783c3001a022404680871ace075c70c400f801a000c04680870116107c007805b10a222442028ef31ae623041a18f13064e420a02dc1a5001f022402d400d81120034007805b916642bc44a400f801e1794006805b20aa2242006c003004a0304006885110ce212a060c8b310ce21da006c3b100060034197800f1ba21794044805b11820d0c216929707f6203c1e28b2d1c1609749b4400d801e3744044808b001a030445980890116107c44a84091c0100360078dd10112022c00680c5083e22442028e00801b1794044808b267a0ffc37f87011c02107c1028423066a37fc6fb839d001a365202dd33d0dfe032a007c0c703ae031c02d8707010e022c0078d55083e07f40d88ddf1aa6373c2d3400f8262003c0644131880a4362064c89507fe2242007c0870116003a02dc0c70006032409883b100b61a1c37787270d1e437c0ea91d10e3a0f247938e550c123d6202dc0030d1a032409883b1018e47440438d791b26362c02d85570aaa1afc6b09369064e39a4010867b1bbe472c30d88e682631a3c34680c70a62000cae98567026215ba064c003018e0324ae98ddf0d1e1a3437781a9231a412c8d341a99bbe1a3c377856d0e0e57c2064c1a901921a3c00180c70dde06b49b48e6904ba377c8d341ad8762474404381ad0c06357c6bb86bf00b506b604387291ae906a60eb80c681931a3406383b10352075424d80c90c0e18147cc41a987621a3404381a91b1a180c6c841a9818e1c1c04383b10d1e1a340d48d4520da07cc2b68ddf231a070c2d341a98d1a021c3028d90826303648c691ca819339cc3018e76818f031c34680c70006022404386870d1e04c469d8e37093638cc86f8e110d7e0322098c1310112021c0d4849b1a5234e430283b0835314c48d941318112021c0988d37076206a40ec8de8835302243028e308263031c3478003076203242aa81311f2a232c2f4918d11a104c642c918d0bd2217a065c67b079d031e044808b1c124d6c24d8e050112022c1d886031c0d0316045808901830f0c6ff400f8786354a001c131018a06a469a8087011a022c6ab80c7000635cc9a68d0c800702340d48087018a000c6c381bd0359000e0988003018e03140d48d35038606f40468087210e35cc2d5808d010e34d40e18d250116355cab980c10196023404386550ce6003c6a841318006031c06281a9037a1a7c043808d0116355c69a80eb084204c482586ef03f21a2c8d341f99a6a070c7ee8690835306f40638003035203b4075853d0846081c26d8374835306f40638003018a07e49ad80850512463c37e8e3b035209da144c37526b509de26f950a83f31c1c06380030d1a1bbc0fc8ea9040e412c6ef8990840f06f40628089010e34f20fcc1bd018e1a340628089010e07e49c98d3d1b3e575434f80d7010a06a401c8059047507e600193550dc646a40dec0c5037a07fc0fc81da837b000c06380c51f5e1c1c3778d352096175437685ff010e02342a1853f0c660f3c6628d51055a359a0d8c08701160f146a941ad8e523612063c0c5018e021416e95d922964d6a063c08529760b749ad81ab1c75000e4048003018a1a94042808d010e022c270889d0a2a355c199867b2425016e02d88e080070314044808701160f241ac80031a5a4e4c699805b1c1a104202dc3ff1181000e04680c7018a021c0d6808b1aae3aa46b98003034e3502001c3c9085608240d8805b018a000c063cdd1018d000e2bf808d010e176c6b38d5d057a32ac04680871a8202140458d5705ae491416d869f0006004401c8027027e0d5ca5a4011804618e4b39917a8007004400180cb010a02340438059028a00e41b6845b0caa35f425487cd0ea2360c25e93f6818f15fc38381b1018a1bbc04287a509ce031ca6d90190511031e3d284e704ee15fc062869f0362016c04280c7040e0b6c1ab81bc840f081c18640c78bb6139c34f86ef027e213c1f182db2baa3f3c063830c840f18d418f40c78e0a4062062c08901160bec06280c7040e2352062c0c5015202bc17e8f5506e20dac45282ff887e077a17ec0850112022c7aa869f12460b74374837909365ac470283f50f7a36cc6f086071c110bee06283b907b20bec4708089011620241d342fb816a0224045880907920bfc20a8e051c420bf417d8331272a27fa20ac089011615547cf88b685ff02d417f855508230ffc45b42ff8dde02240458e0505fe1c9c38e8e1a87b3126c8a343c98112022c4598e27004a21da1dcc809076323541acc0890116081e7cf818a818b0d643918207018a06b40d880a9015e0514348869705b6216c42741a58112022c7cf40c585d20ec406380c48193022404583b8818f0224045830311a23e7c45c40c58182031406380c90112235448a81a50315) (ReplayFast.packedGroup 6 0xdc4b098f552bb206bc158412b834a077a072cfab0256085c5b088f711f603944f2821b0d3e0bcc57086fb05a10bce3fd80028437085c47b835903da28e410d826705e50d6610b8b6106b21a8c1ba82d1965e4bb4168437581ca27940158359842e2d8447b82fb14710bce47b821716c2427c87682f311b22cba1abcf6b02760a0a072d0b9165e039451c835715c20dc410b8b6122de344a072c47106ae0df40724357842e23dc5b08357043648a21abc21716c2101438082dd06ae085c5b0901317721c8c75543578e02085c5b088f70ff6471436a86a7289d085e04c8a93042e0264549840f1069024e04980950ef10d46055927b03b50cbe1bb95f4855316d4154405b903a016a183c3071bb90c96ade89ce863f2d3c1338a7284e309c414a82c485fb0ae417e430585860b0422343038d36498a17ec2b5088d0bee92686a901190be69958fde859316ec2d78be48393471c82a852f080a0d84216842f208e400c08081e503910af616482bd0cf62dc2082c1050a4206f215ec2bd16ad0b6637f86a90c4e23fc953865c857b2dcc35482d9057a0b2216cc24116e50af69778b73159a2d5c16c8b71057a2dd437782f916de0bec39986a910ae2d8c7d88a25004a480453b42fb96ae2dcc01d82d920e62dc217cc2bd0cfa2dd216cc67b05933eac5ba42bda2a22b32088c48702210aa62dd803a85130f047d442778b02118c904426f8de63f8c7ea4241907600ea103c6f113d107d636d86f12925000e00181f48017000c00541f9800611620f9c0030abd075600193e28393000c74641c380063e5a0dec0030ecd06de001908c8363000c81d41ad8ace124444b86ab1e7906a6591818a834b49dc98f41898d52513c36a413d8e0e16042d44131950e11e454a4109944e4aa452540cb8cfa26ba064c67d1809030633d8be080f319ec554406faa8a0e2c7674061882606ac08481db27be446c1fa4047808e01ba029c55529de11bc3f888290d81011e02389c500c227044d38025009a45bc34d862d29de11bc44582b6808f011c4c98061138227244dd807900a611bc24489970b2226b203cc9c500c22704967915701190186012804d070a009431e8fd904c6011c4c983551b120b3c03080cb28a607244bb406180c2252c03c89a70d3a18f4012804d0d4e0e24ae1863313661a4c16380c91fb20b748df82ce80c301e44d3863d008e264c012804d104a018474f80c08197000c4e28025009a011c41086d50712460431386ff24b219748ab94831f421b0a030c577138a011c4c9869d0de63f144dd8825004a018496791570daa18cc4d9814d01961a9c6cf869119fa13244bb85cf29c246640cb82d907f649ca065c9c522ae1b54412872b0e0207344bb40618d3a13840308b510af2122c24185132046458c5af825d2a0d01e6012804d00f21a7c31e80c08117227c3224079938a07ac15b404781961b5402389a7004a022c16c882500f2270447f88732ac6098c7ec846f135a192c120859480f3011c4d389c501160b6403c89592b9e0ada065c0cb008e2714012804d0c7a269c95882b705ce3f62062c3ff05a1011e023806f81160b3a023c9c5018a1a7403789b3004a011c4d68131027a256405a86fd231e0cec902938c827b43b41fd83f507e2065c37491771b8904c60628025104a0b1c16e895906860bcc87682631fb20feca7791db090a3672023c8250262011c4e041318d3a38e421487390262009431e8fd9018a0134412904712ee04f417290a4827b0dc4062869d104a47ac91583f725c606bc91f8f748263031416e918f04c60326012838500990316012804d01921b5406289c108e223fc4ac82631dde344a062c9c5018a26b441280478c5a20747b5895904c60d0c023924c81930324065c67913810326012806f009a11c44ac82dd1dde5a22062c025009a03144e0847112b2031e1c08dc10709031601289c3009901be012804d00de2704062847112b2022c16c893f070a098c32540c58852022c16c806f004a013440480c19fb20e12037c4290de201bc39c88be80df01bc04592f305b101be04582d9104a030440e808b05b201bc060c9c512b20d0c060842d080a25dc0128d26818310a409e8c9c811b19e436a408b804a42e402640899536273c04e8a0880073eac00140878d3a136c7668690810b45bc477405b80de47a2007c2dd103a0c12006c1570de650b2001d1e504de000c419800d104e3e54422400da3ca016c0018841001a1ccc0078003107a02240468dc5080220e202dc00f00060224046805b1dc620f202dcdd3001e09bc044808d1dc62342007c00d0dde000c137808500b62384007893f09c215fc8a38f2123da04bc2f28033003e57e48ab83ce801f003c02dc08b1ba6022c001808d010e016c49f88371bae2112045c69f001a000c84d91e51081016e001826f0112022c4178f9f1065003e13788cb11c209bc001800d1c1a062446a400d86a2000e001800f10de09bc006400f80b609bc4048003001e247a02dc00300b6230a007c00f000609bc044808d1b8a0074488405b80060be2007c0030592000c495800f10de000c43388c304de2024192400f84de000c006c8e5010e022c72c8940800709bc154800d001e016c00188a10cf60f3c3fd891c8007016c001808701160c0c4318e59124d0036006800f01820f0c044808d010e))) (q (ReplayFast.packedGroup 6 0x39400840438086047401f86f10dde004433f8655037a30946198c2102fa30ac25a8c2d0a66199c3368c37184651ecb4e8795183a1f4408694890ad607dc617417d984230cc01f8c2500221bc437786f30e4a124428584eb1f4a0c3c60e817d05e2238c2b1856526221d5ca31909501de51ec19a8c22837b1bc4377811d0cfe195400881bd0386318426181ef18b5070e37886ef023a19fc32a81bd038607be02c945a8387004437886ef023a19fc32a81bd0cce19b410d84c30db61c940f781c329121a4210dc533007e32046538c6f04865a743ca8c450fa20434a4494cd0ad6328464b81f789d655320dec011007e1bc437981bd03ee086a07ec2ad184d010e07e81ed0caa047401f86f10de600440de80431866086e6408c9b096e325c248850b188a3234b4e82ad18dd010e008811d007e1bc437981f7184a30a4616831700ca12d4615849109fe142c2758c2f183a149402180f705e241a40f181f1183e1e7c61a41f7802200fc37886ef0de61c9426184bd192631ec248850b09d60c3c62082f111e605d498841bd9842317425e8c6081fb047437886f3002203f46108c610986043c62d40fd83da19b433381bd01f907be01f8c25098631e20dec011007e1bc437981bd184a130c0878c78837b07b400886550de21bcc0de84ad2d5e070c2618c232d3a30720e1cc672d3a30fa0ded4890e4a517a07ec03f03da199c3368655186632046488ca718de03f418b8e7f2d3a42548208c452912328429481c303e632942cf8c4a82fb004437982a928b9047615c811d190a309c379959f0022321c25e8c8c823b309c00884c3191903fe25b801080e71bc4377826880c732142858c3c807f00fc36c86df00c601cca2c803f086603fc1608c2681ff018c01f8439086603fc0b68c530dde32340be81059f56011a07fc07300c600fc0f686d90dbe0ebc21983b280e7018c14f81ec80c70aac160803f06a607b4008806301c203ac25782a7057e0412031c03f0dbe018c0f7912280c707b400882c1007e0374031817507a2207cae980ff1915018e06e82c1007e0d6c1a9872104ca180411382b5057e3164613821b0896314c0e28d1b00e500fe08e86df0dde00fc15f81bd02320b84357806281ff0ad432a8c270002316407f84bb21ca321c3a3866720b239fc64741bd80220b0415f8c8b037a309a01fc28f03da04741598205040207f40fb82b5057e0b0415b86f5189231646138c53189a05dc01f80fb009a10fc73042b780221bc437994672ba605ac65e8c8b095a309c26096af19090ace1a78424851f0afc0f6811d1f561bbc64186df1a924aaa08ec11d02e207b436f828e823b1b6436f811d06560ca485b411d83da1b7c37986f5023a045414f929b00220acc97a80ef095e0afc1608104823b07b436f86ef053e4a6c159949902390ace37886f30e4a046415380e11f4a15aa153c6db0db20cb433a428f857e3f92132c6ef023b0afc08e421b8de61bd40ab41efa6f610d20f6c6f10dde19fa02ec6f300b906f62628c8c821f01648024105984e039664584bb190d018e4088c8280230044072838b21350046008810500c603940878359077e2d72087c8f700c60d640878011020a07b415b8215193a06f20f6c10500c60d6447a801101ca1bbc8af41bd833a28d2087c06306b22ed2008c35905a207b40088105004a018c5da8a8f174a2eb408782b7037a11c451a41bd80c6009454780e5037a2cac6e189e303de2c645ae41ef871603120dec0e5078a018c47a870907161bbc1b8816d199a4e0c11e82ab054e58541d0410f80c600445d68ba505664502008c0e5002219dc008863d020a00941c7806303de2a3a008c105004a018c0f6801104360d645da8a8f16ba11c41098a3526ba10bc59583fb2085004607280632b9207b4082810f00c60d645d289e325720adc2bf900704fe48242fd8471096213dc7df80111469043e072802500c619ec547410586b2018c56e821b16ba00940e48a8e801f45ac015800e80c7018c10d88f70d521bfc087802514ea1fec3968a5f07f6410c972406386ea23dc35486ff021e0ba447f92590e5a1cac13281f107961b0c0318321076204141799041051d043e16881ed077221541d3810f087e23dc1ce86a90d864604356834705b2101c82081bc877307b4a4183a7821e0094501924f11ed043e07283a70e6a1bfc1e9810f11ed0ec635486ff0e5a1b0439581f107961b0c19081d4874f288c16881ed004a520c53a439d8c4e1aa437f865b0a56455a1c5c8f7004a0e2c39180e50dde38fa1c5c38b043629d41ce83430d3e280a1cec69f0716280c10d8a7507624adc1c58a03150a0e741d3837101ca1c2437783f107e60b1c1718685032e57c42b985c11396453c2e68a888763086c1c58a7507621ca492643b18716086c8768a74874f086c1c58a750d3e280c8d290ec873b1a7c10d838b004a29d45368a0307fe43b447b438b86ea086c1c5839d0d3a2d521cec8f707161a7c1ce869d14590e76926838b0d521a74072867b17350e2e47b821b06fa1a7c1c5839d05e60e9c50792f721da3e741bf83fb11fa2b021d3c0e5078611c407285a514610e7634f821b07390e2e2aa838a873b11c4511438b8d3e039436086a908e24aca1c4c7232a790dd616881ec86b319ec07242d18cfa039210dd2c101c9085e05480af2086) (q (ReplayFast.packedGroup 6 0x7d60fa87391f5a596c80541f5a01206bc69541d98a8a3ee436092590d4e53e436a418f808e564c0c741c3843e470a04ec6a70311021602b805b0e46011c31e8921010a294c1458cc91b3a49bc1fd83f7230206bc36a96b10d4e1cb4926870116fe57fc580408580b61c8c4908047016a0b74a5d8cc9067649bc3618f550d4e3b7a02dc03d1c7d011e7d5805b0386011c5808c0b05e60272023cfab00b6070c0238bd1010a2f948f88385242a11bc13194ef180d021602d8fab013a070c85c8b4518160764603808505f6294a0f7c5530021076602d8fab038611c40ce8a52808f3eac02d8921008e076413f961083b33eac02d81c3013a42e45a281d9180e11c40638a5283b33eac02d81c317ca0e1413191f108de011c35089b90ca5016e0fa804700b64ad40ec8aff0e66070c33e8afb08e2004498e81ef142507d604e804700b64ad40ec8aff0e660d0c509867d15f619ec0088afd1ffe07be0de8ae483b310fc0e1c025008e016c7d58aad256a298c0ec809c82cf04b48f8409d80c6009453c8fab16fe19ec0b34047813a26c40128063013a01344c6804705e625c2023c09d1f56016c9778046825b11ec008409d8022070c096805b00c600740e18fab013a301c0be81f4813b07d48b7806303863eac0f78b7f041e07d409695c117a242e45a281d1013a23bc52941f5804a070c0fa412d8386009409681f5a4ce2ab2096c17503863eac096858d17c907be0e1926713e9070e02d8733004a05d433d870711460cf20b3c06316f6233c02d87330cfa228c5be8b79159e48041d8405b80b6059c0e18b4300c62df4a9689f28387018c02d802503862c6c85c8a788387059c02d81ed13aa0ffc7d589f50cf6070a0f6c213085e00442ab860e82cf00940ef831100b7059c02d8bff00c62ddc01282f303bd0766555867b0ff62aa20b3c1d900b6018c012843f23f229e202dc1d900b6059c57c41e18cf62bf20b1c3f107ea0d7c0cb816306fd059e0128a6300c62b3c57f82132026474c1fd8a131c5610c41af833b02cd076602d89d3004a273403189d905e627ca02dcfab00b607844fa870903b20dc4ac341e187f6016c03189d903de078487689c683c300f420d841907f6018c41f83711eaa4ba43bf801f006a34140e1d18113e1016e01e81ef00c63eac1b881c300b62dfc4698a2703ea0fec20c841b1eaa4ba43bf801f006a34148c08b7a80b73eac1b8805b18021c240fb803d03de016c7d581c31496245c031837107f6106420d8f5525d21dfc00f80351a0a46045fe405b9f5607bc0e1837103da07846f3805a83eb0dc41f991b70e1207d20f0ca530c7a07820f6c21303da294c5268709085e0fec1e191fd10fe293c14686ff19d507de1f991b703eb0f0c1d641c380c600940e181df23a629e20e1c06303ea11c40e191d3249e49745fd41f596fe474c60041ef804a2aac0f78a5103ea11c460241f59f5649820f7c06316fa2ffc4f981ed84261eac82141e18cfa29320ecc3c313e9070e33e8b78837b00f47d84063a5823eac0128aad00c642e45a24063837a51fc03141bd94a600945568063037a08e460341bd84ce23fc84f86d52bfe2d120c7c025155a05f62388a52811b00443b4808c80e75a64008406380c64b047d5843f1601018e01292c11f562ab202ec20926b900fe31d803305ca0ddc197950723cd00f60398063007a05f46458113031e00440f78533190a0aec01f8c7718b200f41578001049205d437886d90dde1bcc39286dd00ba31242d387711906081486b830918e63eac1758a5908f629220bec01102fa12e425f8c8703de32120c7c17d007a1c8437786f3054a265a031c063007a1b6437782af03e905f601e82c31919018e0318073858600f2031c01100c6322c37886ef0cfe199c64384b91919018e29b803d022600fc63b86f10dde15ac15d80730cfe316464382af0caa0004b4e947b187a018c3ce948908a61f34a568c8882ef12fc008411d89720042086c4c5002103f67d586d481cb3eac5c9406f9f56423a021cfab182900f6008803d01ca010c37886ef00de30c461180fd18560434610867f04921954a3c969d0f3a30743e694cd28ea30b4617851f29c90436037947681fb010c0378c31097e30ca037c04300de03f464a8ca281fb010c03780fd0572322a07ec6f10dde010c33f865501fa32640728c6d007a317ca3d969d0f3a310c3e69475295e327a07ec6f10de6124402180e518da00f4392845b299a487ca558c4318be1954b4e406f807a039437886f3098212ec0378c6718d21244a66959f29d213ac61c8c5518e20c6435f87ca80df12ec260806f05723214379959f190d01be01e84c50de21bbc33f8c610caa12ec26284c128f61e543aa8c970de21bcc24884eb11c6326ca668c44807b010c01f8c7f184a5234037874d0f121bbc01e80fd038a31dc082803f030a063c6408c472bba314207ec043007e31fc61280e518c6523401e86f30dea055c01f8c7f291a31dc0c2818f1902311c628893903c210b4751403d80de1d243aa8175007e1bc437986f5239a055c0e280fd187600f46e580a118f213ac24c40fd82ea1bcc37a8157007e4ab40ec812318a205dc623406f807e1bc437986f529ea31e407e82912822439c62b8c3b02ea31dc03791cd02ae02d424c40fd807e131464040e583da03f4021866d055a) (ReplayFast.packedGroup 6 0xecc1ba814f13fa031c52c8b1313820e2c60c82f321da05f458740c7818e0e2a0a7c38b08520e1c0a7801905aa2fcc1c880b50a9206f430c839d1e6d053e1c58387183229641a18429085a0bcc1fd8b0f06e20fcc1d3814e876b492c8d643b3971a10fc2078b0e876304cca9d8038870f0ec41c38a5921da30621d8c3b1070e24d410b901f29750ec658780250e020e1c6089247070e10a402390550afe17941d885dc870f0fec2148ac7080a2c3c1b883f3035e24d438783870aee0534185438787f610a45638405161e0dc41f98197229e011c6088387202e2fca0dac1b51b390ec66088b8d1572065c1d68047036642a45a743ad8bd24af492343a780b62e3439c802521da2ae40d981ab035e24d41fd8405161e4e2417182e525c63e1c0a48bf3073b11bc8f842d5829e4bcc023801917e61a9405a8b8d035606bc0cb8935004a2ae421f8b15161e0fec6e2938909920b5437b4391872230645c6839d161e0bcc1ba439d971a1c8c1b883f307f643b40738a5887234bcc02381f9171a0e741c883fb080a0fcc1b88b0e873b07e40a7cc19171a2f649798047126a065c0d781ab029e2fcc2ba85cd1b8a13241ce8a5921da0d0c1fd84050e522c3c362938909de06fa1ced14b2a11053e49a814f25162ae4158843f24722c3a1c8cc1903f22e348768a590b8e57cc4918f550dc646721c5d0b9169d0e1e30085e51cd657a21bac02515710d9635281f886b3164cb5743579e823cec2e48e14869726a40084347836a48ca01ec03d1c8d0d1601e834a867b00f41b24335807a2062196c03d22bd0cae01e90f6865300f475b4317807a3412073c03d01cd093e01e824e862300f4406430f807a2332185c03d11d10bee01e954085d700f4b38423d807a08f2173c03d078d0b8601e8fe882a300f40a842d9807a4b4a168c03d23410b3e01e9130859300f465a42b7807a2cca159c03d2b590aa601e934a854f00f41c842a5807a4e8a148c03d08750a3e01e92e0851b00f4aa3428b807a5322135c03d04d509ee01e87ec84d300f43a04265807a4cea12dc03d2549090e01e932c848300f481c421b807a127a0fcc03d1f8907de01e825a83c300f489441d9807a3ab20e1c03d088906d601e8eba834700f47e64141807a1c9a084c03d0dd90326064838481eb0b8c07a40cb807a1ce439340c9887e03ca062cff30ce214e443e40c18cf21224a5c967d010e1a841ab84df2ae9021601e931880c717d40da8140808f018c0238b7d007a00440318047010a03042a9855716ca2ddc3998e3e8183018c0238b7d00c6011c04292590cf62dea023c0250182011c0ec8aa6808f0094023407983b64dfc18540478182021455580470d5201e2023c0c1010a01e437f83cd0182011c531808515560f0c8c080850e1203041fd83ff10fe29ba023c02501822aac02392e71409011e01280c1008e29bc55582e90e021fec3f94047871e10a402380c50dd2391435391c6818b0b7434f83f1244a0b4c19c8668808f011c1bb8379071e10a406283b504a5011e02380b5071e10a46d3834f2975031613d8cac818310fc04280c501924ad40608bff0346011c00881430e322f8a060c0c50192068c08480cb06864ac41318085256a00440e181e10c821b44060922325890306060808483c3011c237847908f62f1cac98a3e83871aa4439847b048104260a180468197021406280c9078a10b41fd838106be3d8a064c0c515fe02140f080c915f21aa441d8010819302140238f830cf6179457f915715f903160658471018a042495f80c50192042410a80cb193a2bfa084c1090347021421f867d03f1042608480cb010a48040e1867b01962bfc9278afc8213032c13380850cf623fc5fe40cb819607dc5ff80cb0212011c00c81d9087e07e40fb803b23e20e1423e826303462f3a0fcc0c915f507de0848047003202140fb8be30cf600448398be083ef4ae406241e58b7a0042084c03d010a1c1c06584290212292c43080c5008e4ae451f85771a2e016409d92bf26ba284c50e837111d1032e06580850e6607945278a51002200f435488571c7e28ea065c03d010a1ccc07340c5810a032c062847112a50316023843f12e2206c34f86fb018a0b3a064c1d9019229340fb90b9168107de02389190df503260e180c9068607645fd81e518061bfc35486c525761caa0f2c67b0109076633e80848193032404241c3a5de02120bec3fb167102360588514810b3eac008808d180e302c0428bd105ce0094556808d02fa301a0c7c479002102366058085011a2f42042cc0b010a301c31680470d4224840e18653010e098c0c78b4500b6079439c806d03ea2c0482381d883eb0dc4b0983f12cb20fca0f2c085180e27246008679002241cc36a418f810a301c350862d0386194c131818e838700f40088047010a301c4438a530d4211bc24481c31f8a0bec5bf41c397ca30042ab82c920e643142c586c10d92182c0f286b1068a07e42634085810a2d1401290b91559063e012909f155902160238085031e070c05a8a5308de45f40ecc0251559070e0c781d900b61c8c02389210a2a07d438b81f705c603bc0d581c3070d07de02d8723008e063c0ec87170a2a07d4a8f8a530c7a248404e924d16fe070c07a80ef0dd219fc35d869283eb137c02d87231242011c06c81f505ca18ec1bb922d2d6d))))) (q (q (q (ReplayFast.packedGroup 6 0x115c25e844504120f241e384e510ca11bc68b84e788ae053ca4244e58e6e4a22270c4bd088a137634e81f8898f09d435386a901fa0c44a7c44bd801e0f2425e8275098e08241a191430c39131e0078c9d0791130e10b82fa8983085c02344bd801e0f241e381df0426327413a4011898e0042250c4a1002112ce25980108977156400844b58976004223dc4bd002111e6260801080e301c40084421898600421f2c5b700210f862ab801087ab12d400843658b5e00421acc5c70bfd0d3e2e38420808f1774023434d8bc2011a188c4e1008d0c0e272804685f3139c02342978be6011a13bc5fb008d093e2fe8046849717c402341b38366011a117c585008d08b62c38046842f15fc02340cda71e0be2016c059005901e612b8078818b0314b6a408f811e085a030c21f00c100c601880cc83731a740dc421b9bce1bea0f5c08513ed075622f835881eb036407a419b8c5a0c0a0b8c70b2a35045e35089da81870f5408b40ad8af64042049ce79049d01e614b834c80bb1cdc125405581263a6200fc2770435003e13a800f00ba031c34f8079003e18cc00881eb08ae030c49f84e109ba1b04220854528a615c428a834f08760154116407980ba01e406188ba80f31a7c00780c708ae07ac008405d80f207540ef804709021a7caea80ad0d52027407e82c705ba18cc6738441099211cc21d819d290a179c6e28729032e066c1f083c706be0214154844500ba54ea056c1d503be05c42228365015a115a0b8c07909e2460423d80fc80f3007c35381d503be1ae435d84eb0c661a7c0ea81df008e52142ba84fb0882514c21d83e50bca01e41e3819b1b8a132434b82c71f3e0c4203cc63304ca110434f81d503be1204042822f120e11140b883ff218e0cec8168079015e093a1f2c73109e20c46042844483ab011c24085e922ae03f431983110d4e0b3439583fb09e21b34380844509f613cc21d826503aa05c4ac043118d3e339c86084c90882466c8f99485033a10ea0eacacb084222d2061c6a70d52570c07e40ad90ae004200fc00f018e0ba423c80fd0dfe189c35492590cba46048ab86c3064207c427881d4801f19e400f86a3001d01d6833950c803f110400f8075015a09d200fc01f08ae030ca4281df2b2a0042061c0c308820674592843a818709d402384f903be110404280ad888a4c84255401f8c5a4624443848104ea207400f81df09f2011c27080ad01861ecc8a3812f0621007e4438481103a11043169189078e01d400f8445008e066c1ff801d290a371426483e5058e1de200fc69d09c2030c26e95a3003d0a1e0ef82870a0b17942f48374850f09d40ef80110aae455c07e869d0d820274143870b0aee0784240860b0b7a535c08241cd84ea077c0088557039a011c83986c117a603f20e6c1df04ea0044220848120e647cc07e843b25160732281c55508ad140633c80c689f71a7c16e809d09f613242e881971eaa0fd41b883fb251e10ea27dd50922b218cc1fd918101f913ce1e385e92b0a13cc22044f98a0210ec27d84f3033a13e4a4244fb910e115c27d801929091406380850100562494220450189e647cc22044f98aea13e4443845709f7487400844f9888217a4ac283c689e713cc22285e905ba1a7c207809d24ea10ea279c3c7042617a49e584570d4a0b7404e82cd09e30fec1ff91c70882410c21d447b8cf2031c008847b09e2215c22b44f186ca20ec0ef447ba182110422283ff10ae115cae18047059a077c00e948508f625a2277c46f2112004210cc267249a1a9c10c944e89d72f7c00e44e9804a0f1a26ccce701f9007e056801f0071135e096887289a73ffc00844d186c60d841ec44cf8792131621f83cc897f115c1338458897347ec3254009807e02540598039024a002225bc551002112be2488f3e819b00dc06644ad8dfe12aa10ec471018d0726202870119be07241b0821d0e5912ae33c80fc818f3eac06340c99f56032204ecfab01390c7e7d5831e864b3eac19241899f560622044cfab011106b67d581ac81073eac041419b9f56066a079cfab01e505567d5815489533eac96c44a79f5624b2251cfab25e1127e7d58aa489333eac44b44939f56545a245cfab269d12067d5888e88f33eac44444779f5621b2236cfab128511ae7d58b2088d33eac57544599f5628f222bcfab153511567d58b6a88a73eac5ee44519f56279a227cfab140111167d58a8288833eac539443b9f5629aa21acfab15a910ce7d58af6884f3eac524441b9f56297220ccfab14ad105e7d58a2a882b3eac43844119f562c22203cfab166910067d58a2087c73eac5a943d99f562b221e9cfab167d0f3e7d588c4879b3eac50c43cb9f56275a1e4cfab14110f1e7d589ce878b3eac5fc43bf8956135c9c2429185221aba1dcc3ed23a10ece9b78046874f15e4023439186e204221c5c3fb28490e1e1af82a881eb03b407a426b82125764a8493552a120b741354375aab6011a18bc5df008d07660ec8316869f1a9428a8db10a210b5e7f38046815b0b6ca904063869e0b5c8678cc92a15007e00f86a509c2566c03186f7015a136217dc5db008d0b56757804684f318f4387837104f20b54036c69d1bce0dc403681f50ac6136c17d42d586e209e423786410c4a09949c5417d8e3200420a7c4770021031e0638b4f21720dd2063c0251572) (ReplayFast.packedGroup 6 0x106420d842906e2028404f924901574d2407e40a18056031c20d8429084e11f492c80fd0e1a18cc1c885730b16105481385be813700ac020857508e254dc22c408b86e201040e283f307e2065c163809b018e099c045882d202e11f423f84750682371483b8527259a028204dc04101360dc41f981970082371426481af22d647c4237814f24f2114c08b899e81370dc41a190ed07f60fcc1f88197058e371441684c9018e2bb443e40938056109c0129485078a024c07e809b03f20af41a180ab018e099c823843306e224dc01590ed084d02ae25580938056109c1e286ff0d52024c0fc924d0579026e3198041007617a404d84c90d221a9c395873128661c041fd81971d0a10ca04dc041007617a42e58ee30ae61b340cb924709e210cc01a84050579024e01d80410bd2454a024c049006a032a024c1410e72011c20782c9032e01041d680410bd2103c0cb804908661c043958ee30d4e1aa426484d880934a8c0204047804a0104a4281df02821ce49518034808306cc0234035a3fe00ac117832f22d6050402480db0126026c0ed953b112609cc15180ab07e60b3c01a8133273a0ac41df84850cfd00d613990dd006a1b84113836d0b5500d608290dd239209cc07e80eb015a042401a813b0c5a39bc78b8df1008102b615880390616117c04340ab84e61bac37286e9044e0db42d1409b8282024c07591ff087a08a41f98de30dd61b943748227222e1a42049c0eb01b647fc01584db0a7214ec449843d04520fcc6f187f8809300ac117804722d608040ed953b0092126c04980ab020e2264231845d0695010639e8001008219647f08db881270cbca7b80bb067e0de40a44049805645ac11782012a76076c023804906b2035c209820301763a5c6ce81712ae90126117916b040254ec1978049239208bc8a683e92a760cbc8b5809302460544aba86e10b4d024e18582b12aea19943484049a2d608bc10081db2a76012408580d7065e0fcc22386e906f20e6c0499574809300ac8b5822f01de02ec19f8dd501361ba41bc926f2aea02b496b8158808f011c04a80d301ba037c07090fb05ea07e49ff4047828208140fc8243065e05cc02386eb045a0fcc1fb803906621d12023c29702e60cbc0158047069a185c18881db2a76012405d938700724c040918133054a32cc08242978dce1ba489d834c84870a5c2604205828208bc102830305ea0d342a183aa845f0b8c1fb83f50dd25182102c173065e08bc0ed953b270e49bc01c83f7076608b40918133146e08141a68105020e1a3c121839f196508be39c8201843e2a420b9c22f05f20d32054c41b09261b0204fd391011f06cc1d3834d065e053417c91de808b031ca4180fc80570b34042802b035606bc04783b904361a7c87d904d1c3e0112047ce2b059a0dac007835f005602148fa869f21f6027ca8f402b80560b741fa402b859a0da41668085003a0b3404290fb00561a9405a8549004a068c11591cd0a3201649378f54805700ac1b88f5480570b34042808f045600ac21c88850dca0de40b985a6811f0b3404281db0152023c169856b0c3900ae1b982cd01d60884100854900562264491402b859a54ec04290fb005600dc01a80930cfd10e63758f5487bb3e147c485c91c510dce26082cd06d30214af942cd859a06cc16e892301ce0fd404a830306e61ce2166c36907ba0b747aa83f50dd20fec72280430d4e0b321eec3690d3e0b747aa83f5013a0dac1b883fb001e0b34164436986b60da410d82c8875b17a480b83c486d3065c1b493bf0d4e50ca1b4c19707f60eb21adc025001d0116022928086a7144c7a742f583660c5a164c43f0821089e07580db01c247020e7d5b50179072e20d847104e902f639b80bd0396004c8f741cb80ee02f4a3941c1870a531c29540bd810a2654012931303820eec2f280bd07f6089c0e780bd8592009498980c709ba02f439b8ad7089a08240cd82f5032e0da40e59211242a114217aceef07e50b2698981c107760094164852b0876102422042c9a62600942f281c107763b64113d015087507ae263872a838302f498985e503820fec0f580250e5e1c0427541eb817a07040e7c3fb2041066e27283c6817b0094989833b06aa0d6c1a98227057e0b240cd83c904ea07ac05e83c701120bd416381d1039e08240cb84391bca0fd41ee8440887302f424084490a3907ae012848106b607ac0ff852083374c4c1aa819b087e42e41c28679018e03cc23895ff08010b26012819b0e16082c15f890d02ad089e39b82c9044e5192164c2c90872133443a852e899b0b2421c8025099a14be1a98737224617dc31042c986a6009498982c90a5e4b8c7b9452f804a4c4c16485208a5713441c042c98902455485c83ce838710fc14d419b8a560d4c1ad873705921a6c0cd887d03863bd431142c99236484c34d82c88a574c4c1aa833b004a03f429580c72906494420d452d90e6031a295d25104e914a612592028a4317dc891451f84ea07bc22b451d88ae02240f78d688a2f35a478482f11d1d144e7ac85c91c35143ea59800c8a1b031c25f80f3087e0f2443283c689f74c04169856e89f3009427c818f0c8113e622b847108b113ce1888d99069a0bec019941289e31c3c1c844eb802610ea272c08903a1138625e844509ba003c04484e103a20f1a270c00f09c2)) (q (ReplayFast.packedGroup 6 0x15dc0358848802b345c08580ad00c2067409d80bb01c203d40d3821f114e050c082814d0e1e15dc919912b246a01acab080151fe21184159834d04b60a9c1ac835f074a150c1c08f8d03ca077a085c0ad00c2067409d88a70aee03c4120867e81eb08240a181050e1e15dc2d3884902be01ac25381e502fd0386030813b033a02b4453814d0aee0384424845b2a4d03860ce80ad00c2229c09d80c70aee179407080f1048203f48ab81ca81c3018409d814d033a02b445380f501c21c3c2bb8277021600dc230845b05660a9cab095e2821711bc2bb91df0482040e29680fc81eb1c3c0ce857701ae07fc10188930b52120c078824126bd03860568061027602ec1a781db06b202b40ce80db0a8606e489a40bb8e1e067468b962b041608c4806824b20ea0d3c0ed4061815a031c0ce80bb01c2345c77b816d2736051c23785e508b60f0482d8061272a11c420a9424817702ec070c02d1a2d03061e480bfa172100205dc0c70e1e067468b81371dee05b49cd8147077a11bc2f2845b00c211c420a83a080c312041c58060815b011468b857709e200b40b6877b2b6d02ae24c85671ad102a613a83c9015257ec22240a989ba077c023817d290902762399453058e0272049c27509c2003c1e490ed28e61112030d555018d014e022869b00690126029826324a60edc17b404180c2077a01ac035008207e4024406d86ca5622020c06d008210d4012843f088901060208035012601b42ba80a90536072418940a9808a008c045c679013501b6022862d06e201b48b5804504ca096c33c82830ca6016419782e680db022c1b8825b00d9022e316804480db06bc0d58197006a024c020802b22d601140368395081e1ce480b8dc50bca132408b803902064b8c37b8d2f0c3901b60d78197008200d4049916b008a008c056840f02963714264812110fa0ee4353806d249a022c13a406d808a132443e86a7006a024c207844501ca115436084ed23e100d6022803504c604448b5862d0ca6123cb3f8041027602b201ac025008a0304022806d03f218b401a81af008202ac49e837707de0fac05496be815703d431681af22d65a148cb893d07da02b408880a983a60bf2036c023070a111413a90ed1f3a0fec497809e808b0114012806d0151023e23881de80db0114036873900b501862818274808f0264143404580da0094022810b01760a1a022c047261201840368047008a0414012848103be115c13a808f0bd207944184047804a01140368047017e02ac2c89484817f00940238061818e45f401140478046031c238849e808b04fc0368143109a08a40708023025218e40308093006a011c0cb8dc509921a5c1f782d9008901860948581005601b431c81430216213411483d10e464a7403095590896448c44983fb07da0fac271828502121a9c05f412980da050c085884d045203841e8939d006618ec056929d056a0aac4f7410b8d3a0122070c1b302e60cbc1d840ab83be40c4a42406d839e0094036869d0151027e21d8405088901b60558025018e45ac0a0802301c2042c23882750686027c139922908760dc438681f521da01b47d683fb0369042e07080c70046042c094813324020a6a099d24d04321aa407e4129a2d6008c13a843b0ff6471c07e8fa30d4e062431985451b3e0b9491f830e8217031c07080232ba2027cae880fd2906008a070c1f9088a02ee0638471004502b601c82e52d621a5c29e8898815700940fc80a9818e008c2388275088a147c7d1409f84ea026e92780fc804f009422240238056008c05481af0136009c20d809f004a0f2420a80bb0e4602ac22c80e1087e0f3438780ad084e0e7403640e18c5a0a0c329848d007249bc03c82e524d902ae20b80250792105417983cd015a02ac069c0c70cf203f40f792588177105c20d8025079210540a0805b0d36116417980c7079a02ac056d28b2a4d02ae21385752a6d008e015809b082e106c01283c9006e008c31c841505e60f341b882a8815300ac20a8027065e02a422c805b214a1a748058025013602ac11582212156068c8e685190e2e01640fa94fd1b3902ae0158025065e0f24a9d80ab0c72105421f8381070e0f32055c0272a76076c0158415065e02a422c805b004a0f246ce8039025204cc09181050156031c21f8279079902ae012862d1be232cc152954e815300ac01283c9083602a4213838106be0fcc1fd9181015502a601283c90143053c8f8409f805600941e4841500821a7422c869b011e031c90a84268137073c013c02b0832027c05085e9004e026c2138035032e405a050c02b0136027c34e84590d36031c213847d083610645178cb6813f00ac020869b018e026c213869d08b211f424981b3042e0d3426484f4813700ac20a808f0836026c07e802b2492106204dc02b004e103c04d81430926106c20a809f0e4605349a486c901420fac19d81d308990286197813b072e00e204fc02b004e103c1e687010836106402080350bd24d241f7809d0e55026e01580270836103c1e684190d3a010401a85e9035e1c04924872b01fa1a9c319814d00a9009e39c802b00b6009c35380a8804f016c04f80411c72024c2ba802b082a0284264869510fa1a4417280c70c72026c01383c881431c0c20c409f8056116420b869b092600ac04f83cd087e00941e4409f8056) (q (ReplayFast.packedGroup 6 0x1ae00f8029018e0304034c26703990166008801f00520114012806902a6016402887a680d3007c014867f024e4d2202ec01f020a0094014801505be0174022928b02a6048c034405d802a007c16f802c8023009400f805d020a00a400a85770106004407180a302764034206806a802300a400f8083008a017403d8105018e0054048808f03ca026408180bb0caa10ec1e4844106ce13f4305864705de004427a84d507cd0266234845724021162048c029003e020c02280c7031e0382041c05d00bd01ee00c805f8052591a02ecd17004a020c85d846f003e00a402e810300f64f0202ec01f028611bc01480c70852503c89580150aee179402e86470c8221cc36880fd0b9a1c2c9a4807b0b520dec0b5864b09460d6425f86c90d82146c27e80f705e21d2c18c8477033206c202ec029225650c400a824f04ee01740b9805f0a8e16848ae83470526578a041c46f003e050c01480c7002a006c286864680f700a485f405f8052007c02e81710cfd0176b0580299a2e194491e805f06be007c014805d002a25542f28381004a10ec82a844480d70b7c034405f80be0174b4285771a2e121c9d396230d3603142d580ab049622641b6405f803e00a439c88c8805b107c4088f308053007c03d810507a2007c03d81051a2e121c0a3809901220174041802912aa53c429f806b1fe21ed4016926f1d4e017a035c05d003e01ec082802912aa53c429f85771a2e121c37293a70106588c09b8147032a088c1198487005a4ffc01c82a100d500a600f805d00f604140418d17090e588c09b81470aee00a40ca8223046603e405680ab005a03bc01c869b26d609c2056cd17090e15dcb6a8f1e8053007c02e807b020a345c2438137028e3fc401480ab0b565154b6a40ab8a8614ec43e40298106345c2438577005200b401c96230aee04242ce8305055e40a4b2590d704c1020e11b90bb2a6633640ca407b82ea02f400f805d00f6026404881752a3215dc3148153024a020c939869b059d020e00f80990122126400a808303ca4774192409180ba007c2bb814302760534082967b0c5a1a6c02981110122265471c8567093201ec22182c3055a19e407e93a72daa1b942d5813906da1a3418e830702f205ec6694091803e041400a82df083e20446db88051e663fc40bc8e4880f7159c24c80699b7a3d5c0bd817919f23fc4728405d803e0174029805d024600542bb8069028e345c24394a1007249bc4f782e501f201ea034c12326ca437439d8153091e53ba02fd69f093202ac1928e1b038e394202ec05d1a2e12242478069071a017c0a18123090e035402e8d170912123c034838d00be050c3c980150732048c74385770122036c17580f90b420a7416a88f910f9024600f8d170912123c02e8069071a017c0a18183002a0e640918e87090e00e4237809104c253ac19d832706ba207c24c86c908a6106c432844e8123123c00a83990246121c01c8257053201ee14a919680bf00548ae812326ca41240a980d700bd01a600a915d030a151c82480d7004a017c3b5405d8aee345c244848f002a0e64091848700721b9474380692092050c04881830736096412e915d00f6017433c94eb207a4f32048c6a3066901ee68b80150732123c24381230072097403d80ed0cf2465a03dc01f1a2e1224b4f80150732123c24381231d0e01a48248143287e060c8ae807b0236448c32680ca80f7345c24480150732123c24381231d0e01a48248183073600e412c80ef00d71a6c9b594ea80d31b9400a915d0aee035c0fd816b0a1e017e00c8892807b111404f92c30979007e33e8707002a007cb2a8d1700d615dc2ca80150e0e007cb2a803d0b4e4124075867b1f7d00f603480150e0e007c42e9654803f3d4433d809105d204dc0a385770286009438392c1002a00f40188d170d4a4e9c415876b02d606040c180f12116091c136912d2cea0c3418481f7019e49fc71d904d0a3649f40ae834d015a167c00f80d100f6017c7188e231bd638d4303819280bf017c2e48e751efa3bfc7738e2501f60c8484e40d19982346200fc0d1003e330c6638cbf0c12064a00fc05f021a007c6fe8e051c4a03ec18d40d181a2017c086801f01f601ec2e48f7b02c23bf2068ccc100f502b638385770b46246c7c680ad1e8e043467a403d812204dc0a385770286009433e8707258200548b88723066a345c9b08253007902b608e809588f633e2048c1470aee009433e8707002a45c41eb867b0e4609bc68b8091012a01ac24a92350b5211840c182c501a21a4204ac0910aee009433e870722e209bc391867b1ea20f5c09b8143006220ac9d380f1030607dc1624091a2e21c1c391867b0aee4b0409b81472d1640f404880f1225a5ac2048c67b258240f48b88d170e46051c33e8495246a1184348402d812202540164061835242e4095402d81ba452200fce711cce17246f4401582de00542bb94a11416165200ac025002a345c056802d003e4bbc9608e5e803f005468b80ad005a15dc02c813b00c2007a056c0c30659007e09d80590e1e06742bb952705620c8c00f8389056d01861589226802b031c05680610276053400a819d0646549c20a8471090102ee23880be811f023c20c4015833a005405680c70e1e345c05d85e5068e0d7c1c084f908821114365933c81c3115c85c84068177) (ReplayFast.packedGroup 6 0x1440248035068610b41ff848b0142101a024c05100a657ec024403580a200d4012805500ae1114afd83c880af42e401a4055804a00d4023d0b9001d00d60128051008e00d4200803508d6110404d869d00a9011e0288887018e011c07e86a911fe098c0cf90b4808f00d42208385016a00d4220804704c6463c9c990b51dde0a7c38690b6806b1a7401a40518626014c85c83e2808f014c02890b9008d0146023805107c5015610c850080a311ac17983d8808f011c0298049804a1102023c025001e111421d827507fa43b41e44043a17200542354041802a0f4a01fd0b907a500f620780088063031c09a958c805b3d2c70b85c91e8900a69f78009805600241b88f550052547c0928057005900a6004802b005100b61b88f5505ba48ac8f5869f22d60ac419b96b700fa0762014c3711eaa0b74915869f22d60494369805100720ac401f96b70e1a09aa004c02b05ba1a7c8b580290dd20de434b802d07ea3b5400480d7014e508417c926e805b0b7401486e90d3e1a5c9808ed50013002425c402985ba1a7c6d38e2b2996036482683392c4a52ec34a800989be002200ac0530029006e1c1826309de53ba00ac01b00520a6c21f80148053006c207841b00360054014846d089e039423880c7005a2c4c082402d86e21c3c0b683c1051208d47bb823d2c2617dcb6a91bc8053113c072804300de0ed200dc015070a00a400d870f002a0df40068267018e1a6c31682068053003400a842706fa05541c2846f04c60076a77812d018d006e00a801b003a0f341798416803b005400d843f043a022c21a401b802a003400d801d070a098c13380c729de11bc8d5843f08650076014801b002a00661c28267018e12b413380c7003219e424c801e803700540068427079a0d84380801b00524d0c2c6401b884e15d436b91ab070611bc131863f29de031a00cc375062217947c84015804a006400a800d290a0f1c1e4801b03be0844082827d08761c040168365003a182a016c211020a082413a86070bd200c4263802d10ca115a018c72d0d8e0fec20e402d84ea131c24f84570092031a00dc00d002a006c014c24b240602f200dc737290a46ac02d84e68033005400c873700b6066a00cc0150032077c00d80290c2214140204029801a0d94a42401fa4b203f200dc275001a52149e5860d08ae40c40f5827d0e0210ea00cc1df001a52141b29034802b003422284bd0bca52141e383c920aa10ec13a91d3068643b464e81bb07f6092c80b8197038e06fc1fc4011a562031a006d309001a00a400f8263002100360128019001a151400d801f005a0094007800d002a070c1f082c8805b007c0068545004a006400d802d08360f8420c402d8052009400f800d0a8a006400d821d003b077c1f08274803742ec05e4019803e00a400a93090032050c00d80c70c8e190407986cb087e00f200dc029003e006a00cc029003e006400dc01b0d4a00740654019803e00a400c928b02a619fca3e812705a1006600a801f05be345c0148045001a151406385771022107c33f8e891e661c2c251810d2ae233c416094e91e01004632380c6801b009400680290aee00c400c802d1a2e18a417684ff0a1200442b1916b028a584434b95750e160782016c02d003200c40068029003e005416f80551022107c02c8d17003a52fc284804680b348c42058e4880ab006400f80292516236c9a4867e805b00c400c800d00aa345c27f850903f2004668b882b2c2200b44159611003e129c68b846f005200542bb957b0d2e0b940084055806200349878d17017a003400c80310a1611bc014801f002a462c063807b0c8d0066018800d003e00a400a80190286011402a930f1a2e0ca427f91392ba601648d980ed0a6e097a02cc105008a41246598caf059e01ac2dc4055801a00c49878031029a050c006805522723a7202ac0150286007c16f8029001a006402280478cfe1294162811927760d74193944e806300342b3801f0052031c00a8047003600c421d8445013e0f24380803d0286011416f841f1f46128c7444047803e011c0188456808f345c23780470286007c018800f011213f2023c1cf00bd00c60148d1708de007c40080c6805b1a94b4682db2af60c3428386968023031c279864701e601ac8cc400d801a00a40088d1705da15dc3148025028600c400f8175002a011c34e8d632c2255ec0168191055a0afc4f78811083e3c546838ed11d363de4a20847b0e8e3db482c836f0caa51ea016cf57005a01544f78e65055e02547a34047801a42ec008801f0052005402c80c9008d01660148d1705da15dc314801f0d4a0d546b183090cfe584412e828e801b0044012801f0052005402e80bd001a01a402c80830a56003a041c01f0052031c00a807b820a133c13381df078e07948ee407186aa0702034c0bd018e4ac4023400d803e00440128029003201740228015001a02f403481cd09a20dfa034c04500d601c446f806880e310dc02d4069808a02f42148105018e0ab416182bf1da2341c78a947b062a01c484a87ad00d20d22035c0f30952102418f400d80220174012801f0052031c00a85771d1e016405e800d003219fc385806b1e6201a4254406ba06609ec9db869d28fa1a4c148854e801b007c0148011004a017474780bd00b201ac1aa867f28fa539c38580510019)))) (q (q (ReplayFast.packedGroup 6 0x3060088f2a810f1a740a28086812f15bcae28612804f569c01396ae803f02540968096802b007c00a40bf803e13ea05ec01f0199002609e80088177007c9c740b98326002205bc01f03cd01e600f8078815f007c6e340ad803e2b9a055c01f12e502a62d28008814f030c00440a3803e0b4a050c01f0489027e00f961e813b007c994409b803e252204cd1710011025e00f8a0c812b007c4c54093803e397a048c01f2811023e00f93008117007c995408991460022042cf830011020e845800881031c74004407d8e66002203dc71b001101d6384800880e71c1c0044071803e2e0a037c01f057901b600f8b6880d7007c20f4069803e2e2a032c01f1701017e00f823e80bb007c53f4059803e2a0202bc01f14f9015600f8b8880a7007c5c74051803e2b4a027c71f0011012600f8a28808f007c5c2402b805627b2022c3d70011010e00f81150199005e00f86b280272c444398b0c8017002433d80091eae010c005800d09ee005c67c84211e7a3efc075853f0e0e130c1a9803f0b0605a40978012807f002484587232842075c28a958e802f002400584f70086422c391808100fe005c01f869122d60ac40b48280807f150435e4017801213dc02180df01d203b4258917108ce1c8c429400b80123d5c0218f4708f60f5467c8f3d05823c2400b867d055e0aec7c080011d1e3d3c005803f254e011c798833906623d6c77886590ee500fe0048f471eae11ec67c80430cfa0abc15d8e8f07aa3cf47c08f4f001603b407481070582013c012838f031a49c4006870704d2125c37594a90b460d648a481b307de02da005c01f1eae11ec67c804300920e3c005818721460e4a005c01f00920e3c2928f5708f633e41608f0900020c54021803f1ca204040058dbd0726413c21281fd1c35002e00f81010a4a092418a80651b1e3cc4022800b19ae1b02024c01f1eae11ec67c82c11e12000418a8043254e1e6484a8fed008e3cc40c68e51020205949578dbd03ba363c9c18422808f0c540228101031a3942022d041212a149495781f303c636f40c38e50802f3d5c23d8cf9058235646b48f0900ca010c15d8e8f0a2e0abc000831504925a7400b881319ae12847ad804506660ce47788f31049a100c6354045803e0e3c00083150d7a210c1698f591e620e4c0f8818720f210ac72840439eae003c0218f4708f60f5467c8f3d1be233941608d69055e0aec14e8f0900023a3c4418f5a8087010c012800d008a488467c4045801e13dc0068f5708423cf47df845b01b603ac31b96ae80870094006815680831e5c004403f801200343cb8f57007b0f940f2803a8057002400f803d00560af40118af107861e5c5f8803b23a6290c33d8bef23020fec8218a1a807b00ac01e8023003e002415e84050cf646045f7403d801219f45f8402b804a0024015803b0f2e0f0c00f8009005600ec15e803d14c210144828f51009900f600f8009005600ec15e867b1ea211c421f896f15e62bd4400820f0c4e49640e88ced100d00d621f8af309a62b8a018c3c3001100ae012801f057a084c01885e3005500c600f82bd042600b4004801f057a4d742178b3d07f60dc41e18f6300ed00b600f81ed057900ae00f82bd0426298423890b9085e28442188ac307f60cec16e81628053141482a401980320c5a013c649040d008e33e8008803f4b04004401da4d6159a00cc01906ad006e00d801d1a0610847b7401d87aa03fc684401b9ece340423d8f60803333dc07f802c802b02e44424013847a0b849d3401187460f54999400f8cf6002600680250022006400480150882003c06380a9003610ec1dd80130359006e00880c700320054220948501521024a7085e5012640fc018400f804a0044220800f001208e434d809d087500661ad8011803242e400e840100120d5400d818b001e0f4c00883cb070a098cb61809703a20824108810507a2111c1fd9181006900760048015081e01c200cc2e9002a0e1485c801b0316003c1be8019063d006e00480850036004c004401b898a42e4020837d001e006c00490b9017a005429484d107b215d48d58383226e11bc131831f0c4a01cc32986a1080d006e00890b9002a0f2a00cc3e10035004600780090022021401590b903160f3c1e98019110e43ac00e80af06ca562430582170bca0bec1d980748033004401590b907a60024042818b001e031c00c8407003a0d9430585e5003e17a426484c2803f11f43f84019802200241aa8ade8023002400889950031006e33c801f001d006600c8363001e0044004869b0472008c00d800f013a10ca011c09d08210066007805307a610040c583e100da006200ec18b0aaa101a008c011008a031c13380be801f003c00a803d053600a41318025208e09d2007c3e3004a42e413a4009801e0c4c00e800f217200241f1401d801e0c4c85c801507c5003e00e80230086003a011c00f003a42e4004846a803b00741c2800e803b098c007802323e211bc00e40238046003c004842708e20152011c03f001f008c2748027004a008c25e85e5001e0f248ab905501fa10ec8768c9d2bf60fec1078441245e041201ac0fd0cf205f40634023804a012401180c1006a0124011800f008e02841e940358092008c01a80e080930ba400a8049006a1154028802708d6427c13380d280ab022c063404980a6) (q (ReplayFast.packedGroup 6 0x3b5459e40138046003c00180890e4602a4000800b000a00941b28e53042a00540098f3f001204b40b689be802b33340068fc1001205b49c54007800602a400680010016159c011800f000a00940379259008e01a402c8365025a520c7298f3f00923f04004816d1d66026a001c0010046003c0018007001a01040379259002301c40be8054800f00040058007008202fa003c0010016008c0078025001a01cc02080832ba61c8c00384cb1f8252f400480110b463f5c29a8d9b06b2452406c811305460b14013828d03664b42008c02303a9001e04187230002002c02085672ba601cc00680050046003c009800701b614c429a8225098646ec2d1833d270a00441a7801500360b040604015810a007c1ee40118dd6005401094a2800f000400580052b8a004400340138a6613dc00e400980e6398c7eb85aa800f3cac781842b1c95000e00180010016003c02080bf001a001c004801318260d945fa40138002002c02080bf000a000c003800d00121014724856700460094009803b15462fc4302904729063cd41318a472cea3f5a009c003000e0104000800b017e0024012836505fd00262028f32800f0034011800f161a2c4426b8af48007010400680470046004a000c023001e001c00680410002000c004803b002e135c0324017880a135c581400987c200340118009002701a40be806e80130f840038001001a008c2028b0d02fa2bd2001c009016e0f842028b108003010401280070a8a00140078017007a0024000928d1826000c5824001801e001c2a2808f0146004c73e803700020b0415d80192c96083486b811d1dda3c143b98e8a8033003c00380a300d6020c39180730065005e041872300e6001c0078017003201ac051802f006713dc258846708ca0a2a017c00f000e028c73e8013008200140118067005e04744018c0e8033020c391800f003201ec27b84b108ce55d200cc01700821514002802300f6150429f8e5b0596303a00bc019096e0034020801701061c8c0038545000a003c94680a3002639f401784f71f7e14445e58b9d06ca3cfa017c0670c1200ba00cc00d0082005c003802503be10fc583401787c2135c01d401380d601e4ab3400980a60f840384007801e33340068025000e4e2ca038008800f02a4006800f199a008c04487230a8a001401293fd04fe05b4053804b055e0acc6f7938308c640142888060800b008c00b80ed001a001404480a90e46001c00980191a8600cc2a28043007e04340878f488067008c0068017000a02a4044872301da001c009801900ea00cc1b8828c8067001400b80a901da002c3cf808b013a4e8200cc09f01b6002411d800b0f3e14c42998225016234bc00c4013802e03b400280a9000e003401185670922002c004c00902ee043467940099e7e11e467d400780ea0abc048804e800b005c076800f000a11bc00392131d9a00240054007800a11bc00b8041013e028c00385670a624ef406d869d0d22367c76982250c76528a003c005002e002c00484db000d00260068041000a004c0bb80170146008c0078025025600240568f328027053c25b803a801304b401a400788de1a7428840058082005c0518005000e0024005879f0a663ce404380328013047479c85410a7e4dda003c00d0082001400b808b0146008c6a18013000e002c03d811d021a401403f803e800f005c076800f00460034a5e82a30922010405185370a66142c003809100123c6a009c01701da003c011800d297a0a8c020800500be002c3cf8533010e01cc9ee86eb068a0b1419d8013080a01bc1b280b710e60192009c6c90025021e04885aa80bf005c011800d1a86151408e810d1fe200fe0758cf50a7214fc261803f19ed001600b8041011605d404f80a3001a03b4011800f1e7e3ccca5e84910546000419080990e46017c0c38cfb000a002c0218f490a7202348024005801a008c24880170a361e7c2858f5d000a35aa02fc073001a008c6df877104923a44195959f29e1010e08e84b519f500f60ef83e11575005e00b8041236500ce1ea847b19e5005e00b800f0016063401b4017801e00340398041010646cc02f87230126002c00b8ccd00660abc01bc03719f611e425a8f3f1f7e3d2201bc177021a04746798fbf19e900ce05d804f012202f4019809100860b1405e805f006e00f4a8183de809f0ebc1d48371013900de02f80230086024405e82c519f6540c23c84ae802f01048d9800b0176003c057800d0046021c01b82a322ba005a01bc0370962013a043c177007a021c4db88731369021e1f083651355005e00b805f038a074c0008f331c3a3d7c6df93c9064207a408f8523034206dc1ed84bb0141005e047801680f73cb408e8f32809f013c1a582bb00460b0c15789ef00d601ec00f8083010a3cfa017ce53023a3932010c037005e00846ce407b80f63dbc7bc84b31ecd01ee03d8f6d07aa3d9203dc177023a3d82027c023297900ce011800d01b600dc00784b1006652f41a58087009e01ec2b34087804a00cc010815a810b02e41b28094809f01cc03e804f00420094019808680f701cc0118085297a01ec0108025009e021e022815880f715bcae9800f0e46020403d801d06a20a74043809703ee01e46ef408784aa094434940858a6614d407580870ace01f404280892505021ea5e8021010d) (ReplayFast.packedGroup 4 0x5c00f805b0921007e78c8d0f1dae3a841a1831504923d343c6905910e644ca00ec01d03be01f402c800f00ba49647b89156803b0034011805700de04b4006806f001601342d980232b1a015a00dc0a5080a0162003c00900361aa40058023014a25d4586801d025a4ae47758b07000e285a00ec00d15e9006e012801b087e1aa402c401b887e0094354800b009a003455183e50036077c01481a52419006e0068aa30032558c0968a99196e0b5a00cc023156d00061618000802f02040004015857e0002009c2b900010046156800080170114000400980620002003c07d01cd00160de8a148007189c92c88730a8a11bc403849d0695000600180a90046003c0068007000200440374001800e000c054800d00460094007800103be00ec0b38c0c8003004c0038003001a008c007800117de0c04016847113d642e4522821b1675000600380030152008c00780890002002c2b38723105600141b28e53042608540be89bd13f64ff413f80088027001c00680030152003c609805300262fd2004c16d027e1e841594007800249640038003015200340078ccd00460224000800b0ace1c8c4158005004a005400981df181e520c52a902d00c6484c6cf8d1d2a1600e40049675016605b41128eb300ed00560158aa317e2520c523898f016a))) (q (ReplayFast.packedGroup 3 0xe00391c6800300440008003001a01bc01180090caa00d400940038016163400840018002000c00880070046005c00a924d0012471c00240158046002421f80508017004400a83e5003200541f280230012002c26b80ab23010066004800b002210fc4ba4015801a005c0118009002a2fc457a920101ce291a00ac00d00de000401180090006004e3fd8af08023003c009800d0022002c011804d07ca2a7c551887302ee4962009c00d00220c0400583e5009900460078023001200740088a6700321fec55a4011801e002400980111576006c003902e8027003400b805b026100460068013002200540008023003a) (q (ReplayFast.packedGroup 2 0x40088009087e000a002c00900220004002843f161500160b38010800700345794001801a008c0048011002e00040018b0d15ea189c096880b1dd62ba40de8a168007000400b8023002200140018069240206f40244005801a00040058023000a2fc45eb814f0b21001600680010c4e000c037880b00d9) (ReplayFast.packedGroup 0 0x94011800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37148 : (runProg 6 (evenMask 217) (s37148,get4 s37148 0) p37148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h84 h94 h100 h107 h108 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3966,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R Z5054 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,Z5821,Z1558,Z1558⟩,⟨Z2454,Z7334,Z2454,Z2454⟩⟩,⟨⟨(R u84 Z184 84),Z4288,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z905 84),(R Z5349 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,(R Z6518 u108 108),Z1734,Z1734⟩,⟨(R u117 Z2746 117),Z7503,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4543 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,Z5486,Z1114,Z1114⟩,⟨Z1953,Z6848,Z1953,Z1953⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7688 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u74 Z573 74),Z4820,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5632,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7022,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3449,(R Z7799 u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4041,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,Z5233,Z788,Z788⟩,⟨(R Z1602 u127 127),Z5974,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2504 u110 110),Z7365,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z269,Z4339,Z269,Z269⟩,⟨Z956,Z5377,Z956,Z956⟩,⟨Z1771,(R Z6658 u108 108),Z1771,Z1771⟩,⟨(R u126 Z2815 126),(R Z7542 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4644,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1146 7),Z5519,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6877,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),(R Z7719 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z620,(R Z4847 u100 100),Z620,Z620⟩,⟨Z1378,(R Z5665 u100 100),Z1378,Z1378⟩,⟨(R u107 Z2234 107),Z7196,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,Z5270,Z808,Z808⟩,⟨Z1650,Z6074,Z1650,Z1650⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7418,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4411 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5419 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,(R Z6769 u28 28),Z1831,Z1831⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7590 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z478 74),(R Z4723 u120 120),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1196,Z5560,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z6940,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R Z7745 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z650,Z4892,Z650,Z650⟩,⟨(R u84 Z1428 84),(R (R Z5699 u100 100) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2262,(R Z7254 u28 28),Z2262,Z2262⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,Z5317,Z859,Z859⟩,⟨(R u65 Z1695 65),(R Z6386 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2642 116),Z7462,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4459 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u117 Z1062 117),(R Z5452 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),Z6812,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2955 121),(R Z7619 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z514,Z4792,Z514,Z514⟩,⟨(R u57 Z1239 57),(R Z5596 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2055,Z6989,Z2055,Z2055⟩,⟨Z3384,Z7769,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4996 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5763,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7295,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3984,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5206,Z758,Z758⟩,⟨(R u63 Z1566 63),Z5830,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2472,Z7340,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4305,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R Z5355 u100 100),Z910,Z910⟩,⟨Z1755,(R Z6546 u28 28),Z1755,Z1755⟩,⟨(R u117 Z2757 117),(R Z7522 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4564,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1124 u94 94),Z5492,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1962,(R Z6852 u108 108),Z1962,Z1962⟩,⟨(R u121 Z3048 121),(R Z7692 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z578,(R Z4826 u100 100),Z578,Z578⟩,⟨(R u74 Z1322 74),Z5638,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2136,(R Z7027 u108 108),Z2136,Z2136⟩,⟨Z3472,(R Z7812 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,(R Z5244 u120 120),Z796,Z796⟩,⟨Z1606,Z5994,Z1606,Z1606⟩,⟨(R u57 Z2515 57),(R Z7373 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R u84 Z1002 84),Z5392,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1791 u43 43),(R Z6721 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2830 63),Z7552,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4666,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u71 Z1161 71),(R Z5526 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6917,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3231 63),(R Z7729 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z626,Z4861,Z626,Z626⟩,⟨Z1388,(R Z5670 u100 100),Z1388,Z1388⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7217 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),Z5275,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1654 u94 94),(R Z6194 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2589 116),(R Z7444 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4422 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1025,Z5429,Z1025,Z1025⟩,⟨Z1871,Z6779,Z1871,Z1871⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7594 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z482 74),(R Z4748 u120 120),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R Z1203 u20 20),Z5567,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2032,Z6950,Z2032,Z2032⟩,⟨Z3352,(R (R Z7750 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4935,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨Z1432,Z5710,Z1432,Z1432⟩,⟨Z2310,Z7266,Z2310,Z2310⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4235,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R Z5324 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),Z6422,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2646 116),(R Z7475 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4474 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R Z5461 u120 120),Z1076,Z1076⟩,⟨Z1919,Z6832,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7634,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4799,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1265 121),(R Z5605 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2078 u100 100),(R Z6996 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3390,Z7775,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z5015,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,Z5769,Z1484,Z1484⟩,⟨(R u63 Z2404 63),Z7302,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3996,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,Z5212,Z771,Z771⟩,⟨Z1581,Z5841,Z1581,Z1581⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7350,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4315,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5360 u100 100) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1759 u100 100),(R Z6586 u108 108),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7527 u28 28) u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z5500 u120 120),Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z6863,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3071,Z7697,Z3071,Z3071⟩⟩,⟨⟨(R u74 Z586 74),(R Z4835 u120 120),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z7033 u108 108),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3491,(R Z7833 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4068,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,(R Z5251 u100 100),Z800,Z800⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6010,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),(R Z7388 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z291,Z4364,Z291,Z291⟩,⟨(R u84 Z1007 84),(R Z5400 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1814 u100 100),Z6753,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2834 63),(R Z7561 u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4683 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),Z5535,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z6922 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7736 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z632,(R Z4880 u120 120),Z632,Z632⟩,⟨Z1392,(R Z5685 u100 100),Z1392,Z1392⟩,⟨Z2254,Z7232,Z2254,Z2254⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4199,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u65 Z843 65),(R Z5289 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6306,Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R Z7448 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4439,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1047 u53 53),Z5436,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1894 u53 53),Z6787,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2945 57),Z7600,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4774,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1210,Z5579,Z1210,Z1210⟩,⟨Z2041,Z6965,Z2041,Z2041⟩,⟨Z3359,(R (R Z7755 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z4956,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1437 84),Z5730,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7275,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3663⟩⟩,⟨⟨⟨Z159,Z4248,Z159,Z159⟩,⟨(R u84 Z894 84),Z5333,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1713,Z6446,Z1713,Z1713⟩,⟨Z2656,Z7480,Z2656,Z2656⟩⟩,⟨⟨Z334,(R Z4494 u100 100),Z334,Z334⟩,⟨Z1088,Z5467,Z1088,Z1088⟩,⟨Z1931,(R Z6839 u28 28),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7647 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4805,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1274 121),Z5612,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7001,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3427,Z7779,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z725 7),Z5031,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5776 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2428 107),(R Z7310 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,Z5220,Z780,Z780⟩,⟨Z1590,(R Z5860 u120 120),Z1590,Z1590⟩,⟨Z2500,(R Z7356 u28 28),Z2500,Z2500⟩⟩,⟨⟨Z263,(R Z4322 u100 100),Z263,Z263⟩,⟨(R u84 Z947 84),(R Z5370 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1763,Z6634,Z1763,Z1763⟩,⟨(R (R u117 Z2771 117) u125 125),Z7533,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4628,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z5511,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u110 110),(R Z6870 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7708 u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z603,(R Z4842 u100 100),Z603,Z603⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5657 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2228 107),Z7188,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3503,(R Z7845 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z804,(R Z5256 u100 100),Z804,Z804⟩,⟨Z1640,Z6050,Z1640,Z1640⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7405,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z295,Z4391,Z295,Z295⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5406,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1823,Z6758,Z1823,Z1823⟩,⟨(R u117 Z2863 117),(R Z7578 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u74 Z472 74),Z4702,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u71 Z1175 71),Z5545,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z6928 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7741 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z644,(R Z4886 u120 120),Z644,Z644⟩,⟨Z1423,(R Z5691 u100 100),Z1423,Z1423⟩,⟨Z2258,(R Z7250 u28 28),Z2258,Z2258⟩,Z3611⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4211,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1674 1),(R Z6362 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z7455,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4447,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,(R Z5447 u100 100),Z1054,Z1054⟩,⟨Z1899,Z6800,Z1899,Z1899⟩,⟨(R u121 Z2949 121),Z7613,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u74 Z490 74),Z4782,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1222,(R Z5591 u100 100),Z1222,Z1222⟩,⟨Z2048,(R Z6982 u28 28),Z2048,Z2048⟩,⟨Z3376,(R Z7760 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u74 Z689 74),Z4983,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1443,Z5741,Z1443,Z1443⟩,⟨Z2339,Z7282,Z2339,Z2339⟩,Z3691⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4264,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z901 84),Z5344,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,Z6502,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7489,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4506 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z5481,Z1103,Z1103⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6843 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7674 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z553,Z4813,Z553,Z553⟩,⟨(R u121 Z1280 121),Z5626,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z7006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,(R Z7787 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),Z5040,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1499 u125 125),(R Z5786 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2434 107),(R Z7322 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3967,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R Z5196 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1559,Z5823,Z1559,Z1559⟩,⟨Z2459,Z7337,Z2459,Z2459⟩⟩,⟨⟨(R Z189 u100 100),Z4294,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z906 84),Z5350,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1743,(R Z6534 u28 28),Z1743,Z1743⟩,⟨(R u117 Z2748 117),Z7506,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z343 7),Z4547,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1118,Z5488,Z1118,Z1118⟩,⟨Z1954,Z6849,Z1954,Z1954⟩,⟨(R u57 Z3033 57),(R Z7689 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z574 74),Z4821,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5633,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7023 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3469,Z7800,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,(R Z5235 u100 100),Z790,Z790⟩,⟨(R Z1603 u127 127),Z5978,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7366 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨Z270,Z4340,Z270,Z270⟩,⟨Z969,(R Z5379 u120 120),Z969,Z969⟩,⟨(R Z1787 u43 43),(R Z6674 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2816 126),Z7546,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4651,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z1148 7),(R Z5521 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6905,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),Z7720,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z621,Z4852,Z621,Z621⟩,⟨Z1379,(R Z5666 u100 100),Z1379,Z1379⟩,⟨(R (R u107 Z2236 107) u108 108),Z7203,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4103,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z809,Z5271,Z809,Z809⟩,⟨Z1651,Z6082,Z1651,Z1651⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7428,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),Z4415,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5421,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1833,Z6770,Z1833,Z1833⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7591 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z479 74),(R Z4724 u120 120),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1197,(R Z5563 u120 120),Z1197,Z1197⟩,⟨(R u71 Z2023 71),(R Z6942 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z7747 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z651,Z4896,Z651,Z651⟩,⟨(R u84 Z1429 84),(R Z5700 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2264 u43 43),(R Z7256 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,Z5319,Z864,Z864⟩,⟨(R u65 Z1698 65),Z6406,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2643 116),Z7468,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4462,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1064 117),Z5454,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),Z6813,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2956 121),Z7620,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4794,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1242 57),Z5598,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,(R Z6992 u28 28),Z2058,Z2058⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4997 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5765 u120 120),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2347 u125 125),(R Z7297 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3988,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z761,Z5208,Z761,Z761⟩,⟨(R u63 Z1571 63),(R Z5835 u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7343 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4306,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R Z5356 u100 100),Z915,Z915⟩,⟨Z1756,(R Z6550 u28 28),Z1756,Z1756⟩,⟨(R u117 Z2758 117),(R Z7524 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4568,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1126 u94 94),Z5494,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,Z6856,Z1963,Z1963⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7693 u28 28) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z580,Z4828,Z580,Z580⟩,⟨(R u74 Z1328 74),(R Z5640 u120 120),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7028,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3475,(R Z7823 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z797,Z5245,Z797,Z797⟩,⟨Z1614,Z5998,Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z7383,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z288,(R Z4359 u120 120),Z288,Z288⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5394 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u107 Z1802 107),Z6725,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2831,(R Z7553 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z424 65),Z4667,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5527 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6918,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7733 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z628,(R Z4865 u120 120),Z628,Z628⟩,⟨Z1389,(R Z5681 u100 100),Z1389,Z1389⟩,⟨(R (R u107 Z2240 107) u108 108),Z7221,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4191,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u1 Z817 1),Z5285,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u94 94),(R Z6218 u108 108),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2596,(R Z7445 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z310 7),Z4427,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1028,(R Z5431 u100 100),Z1028,Z1028⟩,⟨Z1873,(R Z6783 u28 28),Z1873,Z1873⟩,⟨(R u57 Z2939 57),(R Z7596 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z483 74),Z4749,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1205 u20 20),(R Z5569 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2033,Z6953,Z2033,Z2033⟩,⟨Z3353,(R Z7751 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z4940 u100 100),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1434 84),(R Z5714 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7272,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),Z5325,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),Z6426,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2647 116),Z7476,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4485 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z5462,Z1077,Z1077⟩,⟨Z1924,Z6833,Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7637,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4800,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1268 121),Z5606,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z6997 u28 28) u108 108),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3422,Z7776,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),Z5016,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,(R Z5771 u120 120),Z1485,Z1485⟩,⟨(R u63 Z2409 63),(R Z7303 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,Z5214,Z774,Z774⟩,⟨Z1582,(R Z5844 u120 120),Z1582,Z1582⟩,⟨Z2488,(R Z7353 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4316,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R Z5361 u100 100),Z943,Z943⟩,⟨(R Z1760 u100 100),Z6602,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7528 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z5501,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z6864,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7699,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z589,Z4836,Z589,Z589⟩,⟨Z1358,(R Z5650 u120 120),Z1358,Z1358⟩,⟨(R u74 Z2171 74),Z7035,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3498,Z7836,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z801,(R Z5252 u100 100),Z801,Z801⟩,⟨Z1637,(R Z6014 u108 108),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7389,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z292,Z4371,Z292,Z292⟩,⟨(R u84 Z1008 84),Z5401,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,(R Z6754 u28 28),Z1819,Z1819⟩,⟨(R u63 Z2842 63),Z7567,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u74 Z467 74),Z4687,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u71 Z1171 71),(R Z5539 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6923,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3302 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,Z4881,Z635,Z635⟩,⟨Z1393,(R Z5687 u100 100),Z1393,Z1393⟩,⟨Z2255,Z7242,Z2255,Z2255⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6310 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R (R Z7449 u28 28) u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),Z4440,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1049 u53 53),Z5437,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1895 u53 53),Z6788,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z2946 57),(R Z7601 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z487 74),Z4776,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u84 Z1213 84),(R Z5584 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,(R Z6972 u28 28),Z2042,Z2042⟩,⟨Z3372,(R Z7756 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z679 74),Z4958,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u84 Z1438 84),Z5732,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,Z7278,Z2332,Z2332⟩,Z3665⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4256,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z895,Z5338,Z895,Z895⟩,⟨Z1718,(R Z6454 u28 28),Z1718,Z1718⟩,⟨Z2658,Z7482,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),(R Z4495 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5468,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1937,(R Z6840 u28 28),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7654,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z540,Z4807,Z540,Z540⟩,⟨(R u121 Z1276 121),(R Z5614 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z7003,Z2083,Z2083⟩,⟨Z3428,Z7782,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z733 71),(R Z5033 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5777,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2429,Z7314,Z2429,Z2429⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z782,Z5222,Z782,Z782⟩,⟨Z1591,(R Z5866 u120 120),Z1591,Z1591⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7357 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z266,(R Z4324 u100 100),Z266,Z266⟩,⟨(R u84 Z948 84),Z5371,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1764 u100 100),(R Z6638 u108 108),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7534,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z386,Z4631,Z386,Z386⟩,⟨(R u7 Z1141 7),Z5513,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6871,Z1977,Z1977⟩,⟨(R u116 Z3102 116),Z7713,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z609,(R Z4843 u100 100),Z609,Z609⟩,⟨Z1370,(R Z5658 u100 100),Z1370,Z1370⟩,⟨(R u107 Z2230 107),(R Z7192 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨Z805,Z5260,Z805,Z805⟩,⟨Z1641,Z6058,Z1641,Z1641⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7407 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z296,Z4392,Z296,Z296⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5409 u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,⟨(R u117 Z2864 117),Z7582,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u74 Z473 74),Z4703,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1182,Z5546,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6929,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7742 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z646,Z4887,Z646,Z646⟩,⟨(R u84 Z1425 84),(R Z5693 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2259,(R Z7251 u28 28),Z2259,Z2259⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4215,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),Z5305,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z6370,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7456,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z322 71),Z4450,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1056 117),(R Z5448 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z6802 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2951 121),(R Z7614 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4784,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1225 84),(R Z5592 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2052,Z6983,Z2052,Z2052⟩,⟨Z3378,(R Z7762 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4988 u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1447,Z5745,Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7283 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3692⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4266 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z902 84),Z5345,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1726,Z6506,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7491 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4508 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5482,Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6844 u28 28) u108 108),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),Z7675,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R Z4814 u100 100),Z555,Z555⟩,⟨Z1282,Z5627,Z1282,Z1282⟩,⟨(R u121 Z2117 121),Z7010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,Z7788,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),Z5042,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z7326,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3976,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z5200,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1560 63),(R Z5825 u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2461,Z7338,Z2461,Z2461⟩⟩,⟨⟨Z194,Z4295,Z194,Z194⟩,⟨Z908,(R Z5352 u100 100),Z908,Z908⟩,⟨Z1744,(R Z6538 u28 28),Z1744,Z1744⟩,⟨(R u117 Z2752 117),Z7513,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4548,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,Z5489,Z1121,Z1121⟩,⟨Z1956,Z6850,Z1956,Z1956⟩,⟨(R u121 Z3046 121),(R Z7690 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z575 74),(R Z4823 u120 120),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5635 u120 120),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z7024,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3470,(R Z7804 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z791,Z5237,Z791,Z791⟩,⟨(R Z1604 u127 127),Z5986,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,Z7367,Z2507,Z2507⟩⟩,⟨⟨Z271,Z4343,Z271,Z271⟩,⟨(R u84 Z997 84),Z5380,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R Z6690 u108 108),Z1788,Z1788⟩,⟨(R u126 Z2818 126),Z7547,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4655,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z1149 7),(R Z5522 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6911,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R Z7723 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z623,(R Z4856 u120 120),Z623,Z623⟩,⟨Z1381,(R Z5667 u100 100),Z1381,Z1381⟩,⟨(R (R u107 Z2237 107) u108 108),Z7209,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4111 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z810,Z5272,Z810,Z810⟩,⟨Z1652,(R Z6086 u108 108),Z1652,Z1652⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7438,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z307 7),Z4416,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u84 Z1017 84),Z5424,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,Z6773,Z1836,Z1836⟩,⟨(R (R (R Z2901 u52 52) u54 54) u184 184),(R Z7592 u28 28),(R (R (R Z2901 u52 52) u54 54) u184 184),(R (R (R Z2901 u52 52) u54 54) u184 184)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4739 u100 100),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1198,Z5564,Z1198,Z1198⟩,⟨Z2030,Z6945,Z2030,Z2030⟩,⟨Z3328,(R Z7748 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z4901 u120 120),Z652,Z652⟩,⟨Z1430,(R (R Z5705 u100 100) u120 120),Z1430,Z1430⟩,⟨(R Z2267 u43 43),Z7259,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4228,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z5320,Z873,Z873⟩,⟨(R u65 Z1700 65),(R Z6410 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2644 116),(R Z7470 u108 108),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4463,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1067 117),Z5456,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R Z6814 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2957 121),(R Z7623 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4796 u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u57 Z1245 57),Z5600,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,(R Z6993 u28 28),Z2071,Z2071⟩,⟨Z3386,Z7771,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z5000 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5766,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z7298,Z2401,Z2401⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,Z5209,Z768,Z768⟩,⟨Z1574,Z5838,Z1574,Z1574⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7347,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4307,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R Z5357 u100 100),Z917,Z917⟩,⟨Z1757,(R (R Z6554 u28 28) u108 108),Z1757,Z1757⟩,⟨(R u117 Z2761 117),(R Z7525 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4571,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1127 u94 94),(R Z5496 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1966,Z6858,Z1966,Z1966⟩,⟨(R u121 Z3059 121),(R Z7694 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z583 74),Z4830,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1336 u94 94),Z5641,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z7030,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3488,Z7824,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,(R Z5247 u100 100),Z798,Z798⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6002,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7384 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z289,Z4362,Z289,Z289⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5395,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u107 Z1805 107),(R Z6727 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2832,Z7554,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z427 65),Z4668,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R (R Z5529 u100 100) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6920,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7734 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z629,Z4866,Z629,Z629⟩,⟨Z1390,(R Z5682 u100 100),Z1390,Z1390⟩,⟨(R u107 Z2241 107),Z7222,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4192,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),Z5286,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u94 94),(R Z6254 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 Z2598 116),(R Z7446 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4432,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,Z5433,Z1044,Z1044⟩,⟨Z1876,Z6784,Z1876,Z1876⟩,⟨(R u57 Z2940 57),Z7597,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z484 74),Z4770,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1207 u20 20),Z5570,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2035,Z6959,Z2035,Z2035⟩,⟨Z3355,(R Z7753 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4944,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),Z5715,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7273,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4245,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),(R Z5328 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1706,Z6430,Z1706,Z1706⟩,⟨(R u116 Z2649 116),Z7478,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4487 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,Z5465,Z1079,Z1079⟩,⟨Z1925,Z6834,Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7645 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4801 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1270 121),Z5610,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u120 120),(R Z6998 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z722 7),(R Z5018 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z5772,Z1487,Z1487⟩,⟨(R u63 Z2415 63),Z7308,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4002 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,Z5216,Z777,Z777⟩,⟨Z1584,(R Z5850 u120 120),Z1584,Z1584⟩,⟨Z2489,(R Z7354 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4319,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z944 84),Z5363,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1761 u100 100),Z6610,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7530 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4623,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5506 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),(R Z6865 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7700,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4838 u100 100),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1359,(R Z5653 u100 100),Z1359,Z1359⟩,⟨(R (R Z2183 u108 108) u110 110),Z7176,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3500,Z7841,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,(R Z5253 u100 100),Z802,Z802⟩,⟨Z1638,Z6018,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z7392 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z293,Z4372,Z293,Z293⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5403,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1820,Z6755,Z1820,Z1820⟩,⟨(R u63 Z2843 63),(R Z7568 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u74 Z469 74),Z4688,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u71 Z1172 71),Z5540,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6926,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3303 126),(R Z7738 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z638,Z4883,Z638,Z638⟩,⟨Z1421,(R Z5688 u100 100),Z1421,Z1421⟩,⟨Z2256,(R Z7244 u108 108),Z2256,Z2256⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4205 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z5295 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z6350,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7450 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z4443,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,Z5441,Z1051,Z1051⟩,⟨(R Z1897 u53 53),(R Z6789 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),Z7606,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4777,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u84 Z1219 84),(R Z5587 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2044,Z6973,Z2044,Z2044⟩,⟨Z3373,(R Z7758 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z680,Z4971,Z680,Z680⟩,⟨Z1439,Z5736,Z1439,Z1439⟩,⟨Z2334,(R Z7279 u108 108),Z2334,Z2334⟩,Z3689⟩⟩,⟨⟨⟨Z163,Z4260,Z163,Z163⟩,⟨Z897,(R Z5340 u100 100),Z897,Z897⟩,⟨Z1720,Z6470,Z1720,Z1720⟩,⟨Z2665,(R Z7483 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z336 7),(R Z4496 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5470 u120 120),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6841 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7661,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z546,(R Z4810 u120 120),Z546,Z546⟩,⟨(R u121 Z1277 121),Z5615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z7004,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3430,(R Z7783 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5780 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2431,(R Z7316 u108 108),Z2431,Z2431⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z783,Z5227,Z783,Z783⟩,⟨Z1600,Z5954,Z1600,Z1600⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7358 u28 28) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z267,Z4328,Z267,Z267⟩,⟨(R u84 Z950 84),Z5375,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1765,Z6642,Z1765,Z1765⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7535 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z387,(R Z4639 u120 120),Z387,Z387⟩,⟨(R u7 Z1143 7),Z5514,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6873,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3115 116),(R Z7714 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z615,(R Z4844 u100 100),Z615,Z615⟩,⟨Z1373,(R (R Z5660 u100 100) u120 120),Z1373,Z1373⟩,⟨(R u107 Z2232 107),Z7193,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,Z5266,Z806,Z806⟩,⟨Z1642,(R Z6062 u28 28),Z1642,Z1642⟩,⟨Z2560,(R Z7413 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z297,Z4396,Z297,Z297⟩,⟨(R u84 Z1013 84),Z5410,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1827,(R Z6760 u108 108),Z1827,Z1827⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7588 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z476 74),Z4704,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1184,(R Z5548 u120 120),Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6931,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z7743 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z647,Z4889,Z647,Z647⟩,⟨Z1426,(R (R Z5695 u100 100) u120 120),Z1426,Z1426⟩,⟨Z2260,(R Z7252 u28 28),Z2260,Z2260⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨(R u65 Z854 65),(R Z5310 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6374,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7457 u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z324 71),Z4451,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 Z1058 117),(R Z5449 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1902,(R Z6808 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2952 121),Z7615,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4786,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1232 u120 120),(R Z5593 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2053,Z6986,Z2053,Z2053⟩,⟨Z3380,(R (R Z7763 u28 28) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z705,Z4989,Z705,Z705⟩,⟨Z1461,(R Z5750 u120 120),Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z7286,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3696⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4267 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z903 84),Z5346,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1729,Z6510,Z1729,Z1729⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7495,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4531,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,Z5483,Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6845 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3022 57),Z7679,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z564,Z4815,Z564,Z564⟩,⟨Z1288,(R Z5629 u120 120),Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z7016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,(R Z7791 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),Z5045,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,Z5818,Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z7327,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3982,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,Z5201,Z754,Z754⟩,⟨(R u63 Z1563 63),Z5826,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2463,(R Z7339 u108 108),Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4303 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R Z5353 u100 100),Z909,Z909⟩,⟨Z1746,(R Z6542 u28 28),Z1746,Z1746⟩,⟨(R u117 Z2755 117),Z7516,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4560,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1123 u94 94),(R Z5491 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z6851,Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7691 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z577,Z4824,Z577,Z577⟩,⟨(R u74 Z1317 74),Z5636,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u121 Z2128 121),Z7026,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3471,(R Z7808 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z794,Z5239,Z794,Z794⟩,⟨(R Z1605 u127 127),(R Z5990 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2509 57),Z7371,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z285,Z4344,Z285,Z285⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5391,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1790 u43 43),(R Z6698 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2825,(R Z7548 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4663 u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u71 Z1158 71),(R Z5525 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z6913 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7727 u108 108),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z625,Z4857,Z625,Z625⟩,⟨Z1386,(R (R Z5669 u100 100) u120 120),Z1386,Z1386⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7211 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,(R Z5274 u120 120),Z811,Z811⟩,⟨(R Z1653 u94 94),Z6190,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7440 u108 108),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4421 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,Z5425,Z1023,Z1023⟩,⟨(R (R Z1839 u52 52) u164 164),Z6774,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7593 u28 28) u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u74 Z481 74),Z4741,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1202,Z5566,Z1202,Z1202⟩,⟨Z2031,(R Z6949 u28 28),Z2031,Z2031⟩,⟨Z3351,(R Z7749 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z654,Z4929,Z654,Z654⟩,⟨(R u84 Z1431 84),Z5709,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,(R Z7261 u108 108),Z2295,Z2295⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z5321,Z882,Z882⟩,⟨(R u65 Z1701 65),Z6418,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2645 116),Z7474,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4471 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1070,Z5458,Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z6823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2961 121),(R Z7627 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4797,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u57 Z1248 57),Z5602,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6995 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3388,(R Z7772 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5768,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2403,Z7301,Z2403,Z2403⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3995,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,(R Z5210 u100 100),Z770,Z770⟩,⟨Z1580,(R Z5840 u120 120),Z1580,Z1580⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7349 u108 108),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4308,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),(R Z5358 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,(R Z6566 u28 28),Z1758,Z1758⟩,⟨(R u117 Z2764 117),(R Z7526 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4582,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1128 u94 94),Z5497,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,(R Z6859 u108 108),Z1969,Z1969⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7696 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u74 Z584 74),Z4832,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨Z1341,(R Z5644 u120 120),Z1341,Z1341⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R Z7031 u108 108),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3489,(R Z7827 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4067,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R Z5248 u100 100),Z799,Z799⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6006,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z7385,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z290,Z4363,Z290,Z290⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5398,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u107 Z1808 107),Z6750,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u63 Z2833 63),(R Z7557 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4675,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5530 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6921,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7735 u28 28),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z631,Z4877,Z631,Z631⟩,⟨Z1391,(R (R Z5684 u100 100) u120 120),Z1391,Z1391⟩,⟨Z2253,Z7227,Z2253,Z2253⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z828 1),Z5287,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1658 u94 94),Z6270,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 Z2599 116),(R Z7447 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4437,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1046 u53 53),Z5435,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1893,Z6786,Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z7599,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z485 74),(R Z4772 u100 100),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u84 Z1209 84),Z5575,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2036,(R Z6961 u28 28),Z2036,Z2036⟩,⟨Z3357,(R Z7754 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z4950,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1436,Z5725,Z1436,Z1436⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7274 u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3661⟩⟩,⟨⟨⟨Z141,Z4247,Z141,Z141⟩,⟨(R u84 Z892 84),Z5332,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,(R Z6434 u108 108),Z1712,Z1712⟩,⟨Z2651,(R Z7479 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z333 71),(R Z4492 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,Z5466,Z1082,Z1082⟩,⟨Z1928,(R Z6835 u108 108),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4803,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1271 121),Z5611,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7000 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3425,(R Z7778 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1490,Z5774,Z1490,Z1490⟩,⟨(R Z2423 u43 43),Z7309,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4004 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,(R Z5219 u120 120),Z779,Z779⟩,⟨Z1585,Z5855,Z1585,Z1585⟩,⟨Z2490,(R Z7355 u28 28),Z2490,Z2490⟩⟩,⟨⟨Z247,Z4320,Z247,Z247⟩,⟨(R u84 Z945 84),Z5366,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1762 u100 100),(R Z6614 u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7531,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4624,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R Z5509 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),Z6869,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7701 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,(R Z4839 u100 100),Z599,Z599⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5656 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 Z2226 107),Z7182,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3501,(R Z7843 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,(R (R Z5255 u100 100) u120 120),Z803,Z803⟩,⟨Z1639,Z6026,Z1639,Z1639⟩,⟨(R u121 Z2548 121),Z7396,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z294,Z4379,Z294,Z294⟩,⟨(R u84 Z1010 84),(R Z5405 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z6757,Z1822,Z1822⟩,⟨(R Z2848 u53 53),Z7572,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4699 u120 120),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u71 Z1174 71),Z5544,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6927,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R Z7740 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z641,Z4884,Z641,Z641⟩,⟨(R u84 Z1422 84),(R (R Z5690 u100 100) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2257,(R Z7248 u28 28),Z2257,Z2257⟩,Z3610⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4208 u100 100),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z6358,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z7452 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z320 71),Z4444,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1053 117),(R Z5444 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1898,Z6799,Z1898,Z1898⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7608 u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u74 Z489 74),Z4779,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u84 Z1220 84),(R Z5588 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2047,Z6976,Z2047,Z2047⟩,⟨Z3375,(R (R Z7759 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z683 74),Z4977,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u84 Z1440 84),(R Z5740 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,Z7280,Z2336,Z2336⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4263,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z899,Z5342,Z899,Z899⟩,⟨Z1723,(R Z6494 u28 28),Z1723,Z1723⟩,⟨(R u116 Z2694 116),(R Z7485 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4504 u100 100) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5471,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z6842 u28 28),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨Z3018,Z7673,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4811,Z551,Z551⟩,⟨(R u121 Z1279 121),Z5625,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7005 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3441,Z7784,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z739 71),(R Z5039 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5781,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2432 107),Z7320,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4031,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z5228,Z787,Z787⟩,⟨(R Z1601 u127 127),Z5970,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7364,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨Z268,Z4332,Z268,Z268⟩,⟨(R u84 Z952 84),Z5376,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1766,Z6654,Z1766,Z1766⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7540,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4643,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5515,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z6874 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3120 u108 108),Z7715,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,(R (R Z4846 u100 100) u120 120),Z618,Z618⟩,⟨Z1374,(R Z5661 u100 100),Z1374,Z1374⟩,⟨(R u107 Z2233 107),Z7195,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4092,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z807,Z5269,Z807,Z807⟩,⟨Z1649,Z6070,Z1649,Z1649⟩,⟨Z2570,Z7417,Z2570,Z2570⟩⟩,⟨⟨Z298,Z4402,Z298,Z298⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5415 u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1829,Z6764,Z1829,Z1829⟩,⟨Z2888,(R Z7589 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u74 Z477 74),(R Z4722 u120 120),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1191,Z5549,Z1191,Z1191⟩,⟨(R u71 Z2021 71),(R Z6936 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,(R (R Z7744 u28 28) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z649,(R Z4891 u120 120),Z649,Z649⟩,⟨Z1427,(R Z5696 u100 100),Z1427,Z1427⟩,⟨Z2261,(R (R Z7253 u28 28) u108 108),Z2261,Z2261⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R Z5315 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z6382,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2640 116),Z7458,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4458 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1060,(R (R Z5451 u100 100) u120 120),Z1060,Z1060⟩,⟨(R u117 Z1903 117),Z6811,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2953 121),Z7618,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z4787 u100 100),Z493,Z493⟩,⟨Z1235,(R (R Z5595 u100 100) u120 120),Z1235,Z1235⟩,⟨Z2054,(R Z6988 u108 108),Z2054,Z2054⟩,⟨Z3382,(R (R Z7765 u28 28) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4995 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,Z5762,Z1464,Z1464⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7287 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3725⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4271,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z904 84),Z5347,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1732,Z6514,Z1732,Z1732⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),(R Z7502 u28 28),(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4535,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1112,(R Z5485 u120 120),Z1112,Z1112⟩,⟨Z1951,(R Z6847 u28 28),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7682 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4818,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5630,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7017,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3447,Z7798,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),Z5049,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1557 63),(R Z5820 u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2451 u127 127),(R Z7333 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z3963 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37148 ok37148)
