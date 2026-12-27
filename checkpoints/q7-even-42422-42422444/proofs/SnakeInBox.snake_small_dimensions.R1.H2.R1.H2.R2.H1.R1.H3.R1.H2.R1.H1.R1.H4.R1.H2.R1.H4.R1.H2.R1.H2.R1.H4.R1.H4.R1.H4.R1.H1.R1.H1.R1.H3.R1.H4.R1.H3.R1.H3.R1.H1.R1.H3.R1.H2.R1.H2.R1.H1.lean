import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864774700399067160) (lf 155653) (lf 155653)) (node (lf 123705863938201) (lf 8486529193584326639668) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453701) (lf 138004279935018) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 7453367393773962166294) (lf 1941733) (lf 1941733))) (node (node (lf 1206980094371930116) (lf 105562176700480) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 15503581351) (lf 125358687682646) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 8781541981979301953572) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 8412679151501408124952) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 8855464093750886432854) (lf 12148170915) (lf 12148170915)) (node (lf 2040033) (lf 8781541966586139164680) (lf 2040033) (lf 2040033)) (lf 3178773)) (node (node (lf 1286173) (lf 1080949679992946716) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 1130517865612050452) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542276) (lf 7305631310497920057364) (lf 195719848542276) (lf 195719848542276)) (lf 3227975))) (node (node (node (lf 1204363) (lf 1008892087498440732) (lf 1204363) (lf 1204363)) (node (lf 3422871587) (lf 8412580088802280210486) (lf 3422871587) (lf 3422871587)) (node (lf 15638012101) (lf 1130525565549002822) (lf 15638012101) (lf 15638012101)) (node (lf 132507192058031) (lf 7231844337501482516506) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 1026938372113596502) (lf 1433745) (lf 1433745)) (node (lf 1342130966025822242) (lf 15301689444) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 16174948553) (lf 6272613635771236352008) (lf 16174948553) (lf 16174948553)) (node (lf 2105581) (lf 1044943976610185258) (lf 2105581) (lf 2105581))) (node (node (lf 30238247673875) (lf 8855211860285916020764) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 8855473108646722584676) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3293467)) (node (node (lf 103914654638229) (lf 123156845821996) (lf 103914654638229) (lf 103914654638229)) (node (lf 6644359235) (lf 1130491477735243802) (lf 6644359235) (lf 6644359235)) (node (lf 61029808365607) (lf 7305766418486741418004) (lf 61029808365607) (lf 61029808365607)) (lf 3178845))) (node (node (node (lf 4630683653) (lf 94567328989228) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338053) (lf 1116992771199811638) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027415749) (lf 5903588682303826657288) (lf 14027415749) (lf 14027415749)) (node (lf 1153054011731837160) (lf 7231871362397781671968) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5435957261) (lf 1080989263955099748) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059277) (lf 1035933474257322048) (lf 103915460059277) (lf 103915460059277)) (node (lf 1613973) (lf 1044925282630533128) (lf 1613973) (lf 1613973)) (node (lf 3187075) (lf 1044957172494745668) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551489900678) (lf 819740901202378780) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16577388695) (lf 1130507969201946632) (lf 16577388695) (lf 16577388695)) (node (lf 1008928926440472734) (lf 6051252709085342334988) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244331)) (node (node (lf 4228112407) (lf 1116987273641672748) (lf 4228112407) (lf 4228112407)) (node (lf 1614019) (lf 1130511269347491872) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 8191291198819703324692) (lf 131407143297191) (lf 131407143297191)) (lf 3457387))) (node (node (node (lf 1122313) (lf 1035927978913873974) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 123158187999296) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 6124985639985762959368) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 7674737335355692335136) (lf 2056403) (lf 2056403))) (node (node (lf 3422724115) (lf 8486322012608304431128) (lf 3422724115) (lf 3422724115)) (node (lf 1071961176664260774) (lf 109958277054536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134423) (lf 7231979435594699227144) (lf 14430134423) (lf 14430134423)) (lf 3383707)) (node (node (lf 10805780629) (lf 8412580074508629049372) (lf 10805780629) (lf 10805780629)) (node (lf 12953559213) (lf 1130511268005314572) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564843680) (lf 6051207677487115059220) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424567)) (node (node (lf 53328528793625) (lf 7379562419573154644020) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687883331) (lf 1130534359360454692) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789388489) (lf 1044923084546768918) (lf 132506789388489) (lf 132506789388489)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 109963377180726) (lf 123708011454617) (lf 123708011454617)) (node (lf 1477224663142154308) (lf 1130514569895690302) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129856929895) (lf 8781532967083465801750) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11611021453) (lf 1080969472745799744) (lf 11611021453) (lf 11611021453)) (node (lf 1368229) (lf 15033172058) (lf 1368229) (lf 1368229)) (node (lf 53331750412361) (lf 8191029983444245594120) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 9150593950447406153752) (lf 10268876947) (lf 10268876947)) (node (lf 819754100241744018) (lf 1026943867054456922) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2039961) (lf 8781559980984648679432) (lf 2039961) (lf 2039961)) (lf 3162391)) (node (node (lf 15944730714125) (lf 7379508371979579588652) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575613) (lf 1130491477466808342) (lf 12953575613) (lf 12953575613)) (node (lf 195719848296484) (lf 1044923084412551188) (lf 195719848296484) (lf 195719848296484)) (lf 3457353))) (node (node (node (lf 1597587) (lf 1035913685262712860) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 900819987072614454) (lf 11476967587) (lf 11476967587)) (node (lf 14027399305) (lf 1130525565817438282) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317645164718) (lf 7231871359099246788634) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 123154362794074) (lf 1695883) (lf 1695883)) (node (lf 783720904639398026) (lf 131956831289446) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353737) (lf 7453205256490795139080) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986864191) (lf 7674737351848366751806) (lf 7986864191) (lf 7986864191))) (node (node (lf 47832446984211) (lf 7379508363183486566428) (lf 47832446984211) (lf 47832446984211)) (node (lf 65425170161687) (lf 1080990361923174502) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510338127) (lf 1044916486805815308) (lf 6510338127) (lf 6510338127)) (lf 3244321)) (node (node (lf 846764701413228692) (lf 131952938975276) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235326147) (lf 1130507970409906202) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 7453367392674450538516) (lf 65427854647335) (lf 65427854647335)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 963869285364187188) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 8486529194683838267446) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713357) (lf 7010393326728413020168) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011597586640) (lf 1044926383752790048) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 270353) (lf 131950455947370) (lf 270353) (lf 270353)) (node (lf 846771849111306380) (lf 1008911876761583680) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641470487) (lf 7231871349203642138632) (lf 52232641470487) (lf 52232641470487)) (node (lf 3252619) (lf 1044946177512521798) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768329) (lf 109961632350236) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581239) (lf 1130517864806744072) (lf 1581239) (lf 1581239)) (node (lf 6510338081) (lf 7453205258689818394636) (lf 6510338081) (lf 6510338081)) (lf 3211569)) (node (node (lf 10805829783) (lf 1080958476085968940) (lf 10805829783) (lf 10805829783)) (node (lf 15369576645) (lf 1130525562998865952) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 1071984264596013076) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342703))) (node (node (node (lf 9740205143287027277828) (lf 14362402902) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 125906229436549) (lf 131954281152576) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989323) (lf 7305577260705321746440) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 7674755349754201849888) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 10201284632) (lf 5570224147) (lf 5570224147)) (node (lf 7583834129) (lf 1026930673317609544) (lf 7583834129) (lf 7583834129)) (node (lf 16577650887) (lf 8191210127429340741640) (lf 16577650887) (lf 16577650887)) (lf 3260681)) (node (node (lf 10805780617) (lf 9150485866255372320796) (lf 10805780617) (lf 10805780617)) (node (lf 12684992669) (lf 1130525561656688652) (lf 12684992669) (lf 12684992669)) (node (lf 6778806339) (lf 7305586274501646270484) (lf 6778806339) (lf 6778806339)) (lf 3277119)) (node (node (lf 35736342700049) (lf 900818887560986676) (lf 35736342700049) (lf 35736342700049)) (node (lf 12027736550504451858498) (lf 1130512369261789222) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16712081641) (lf 8191093041535610290198) (lf 16712081641) (lf 16712081641)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 1080947482513244184) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912455614661) (lf 1130534361105285182) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856897103) (lf 1044943975268007958) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 6346382602072256233604) (lf 1026930675263766600) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1908903) (lf 16107044954) (lf 1908903) (lf 1908903)) (node (lf 62127843385361) (lf 6125012661583527231496) (lf 62127843385361) (lf 62127843385361)) (node (lf 25233924214) (lf 7453376409769309945894) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537345173) (lf 1116976278525526040) (lf 10537345173) (lf 10537345173)) (node (lf 1387137825643986964) (lf 125351439925338) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087627) (lf 1044957168468213768) (lf 6376087627) (lf 6376087627)) (lf 3293463)) (node (node (lf 10477894764999764770828) (lf 819749696221659180) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17248559265) (lf 1130507970141470742) (lf 17248559265) (lf 17248559265)) (node (lf 130307497435301) (lf 6272640663966070390804) (lf 130307497435301) (lf 130307497435301)) (lf 3260747))) (node (node (node (lf 872488965) (lf 900814492534374444) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 8412679167994082541622) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 138004280246352) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 7453376403172240179226) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433759) (lf 126453166162010) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 8781370829800298774536) (lf 5839151171) (lf 5839151171)) (node (lf 210014640521278) (lf 1044957172092092478) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256777044239291965458) (lf 8855247889082935050268) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11437512780695877238806) (lf 1130480481410842632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087583) (lf 6124994649384040972300) (lf 6376087583) (lf 6376087583)) (lf 3162407)) (node (node (lf 1302559) (lf 900814489514475564) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1130517866014703642) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643239) (lf 8781532965983954173972) (lf 128108608643239) (lf 128108608643239)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 1035926879402246196) (lf 11074183301) (lf 11074183301)) (node (lf 15369281699) (lf 1035927976967716918) (lf 15369281699) (lf 15369281699)) (node (lf 15906513037) (lf 7674476113383164837896) (lf 15906513037) (lf 15906513037)) (node (lf 811059) (lf 1044939577892519968) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 8412417942723020161048) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 8855464081656258527296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65427317907479) (lf 8191102041038283653128) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 1071984267951456326) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685128) (lf 125354795368476) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1581237) (lf 1130484879725854732) (lf 1581237) (lf 1581237)) (node (lf 15101321425) (lf 7231871351402665394188) (lf 15101321425) (lf 15101321425)) (lf 3326257)) (node (node (lf 12819095707) (lf 117659824472116) (lf 12819095707) (lf 12819095707)) (node (lf 1613957) (lf 1130496975964553252) (lf 1613957) (lf 1613957)) (node (lf 136904835916005) (lf 7674539171474529533974) (lf 136904835916005) (lf 136904835916005)) (lf 3482023))) (node (node (node (lf 13490004101) (lf 15301959780) (lf 13490004101) (lf 13490004101)) (node (lf 161631833481250) (lf 123158724870216) (lf 161631833481250) (lf 161631833481250)) (node (lf 7449862223) (lf 1044916486537379848) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7305658340891777351716) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 10201415704) (lf 10403094675) (lf 10403094675)) (node (lf 1369155863667114000) (lf 1117002666804592712) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1843415) (lf 7674728314962298044424) (lf 1843415) (lf 1843415)) (lf 3244301)) (node (node (lf 10404368998033204142098) (lf 1026906483659063324) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592287) (lf 1130488178797658132) (lf 4362592287) (lf 4362592287)) (node (lf 7181459523) (lf 1044917586854330388) (lf 7181459523) (lf 7181459523)) (lf 3440961)) (node (node (lf 87046200935750735069642768) (lf 8412679166894570913844) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023044291) (lf 138004279902246) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 8191102048734865047574) (lf 61030076604459) (lf 61030076604459)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 10470088732) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (node (lf 128107132035271) (lf 1130525565414785092) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960527) (lf 1044957169407737878) (lf 7449960527) (lf 7449960527))) (node (node (lf 148439304486928) (lf 1117002667811340360) (lf 148439304486928) (lf 148439304486928)) (node (lf 1908873) (lf 15033253984) (lf 1908873) (lf 1908873)) (node (lf 101553901350691461298454544) (lf 8191047997842755108872) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040041) (lf 8781541983078813581350) (lf 2040041) (lf 2040041))) (node (node (lf 12147990677) (lf 7379472334386467536924) (lf 12147990677) (lf 12147990677)) (node (lf 12685058213) (lf 131948912394330) (lf 12685058213) (lf 12685058213)) (node (lf 794715) (lf 5903624713299868942348) (lf 794715) (lf 794715)) (lf 3522841)) (node (node (lf 86322065875085) (lf 9150404810258172526636) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1130517865746268182) (lf 5033730115) (lf 5033730115)) (node (lf 1062975421309026468) (lf 7674593213570546450452) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 1026915282100977708) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1008906378532306998) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1486246156383641666) (lf 138004683096174) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 141303419363537) (lf 7010501426313609642016) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 3020201997) (lf 8412679173491640680512) (lf 3020201997) (lf 3020201997)) (node (lf 1728659) (lf 7231862342004387381256) (lf 1728659) (lf 1728659)) (node (lf 17248952513) (lf 1044943978355015748) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782210711) (lf 7896026204447548293148) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292311) (lf 1130491476527284232) (lf 12819292311) (lf 12819292311)) (node (lf 123160269340878) (lf 8191029985643268849676) (lf 123160269340878) (lf 123160269340878)) (lf 3309863)) (node (node (lf 6375612447) (lf 8265105209906579554348) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715075) (lf 1130493677161185312) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608413863) (lf 1044943975133790228) (lf 128108608413863) (lf 128108608413863)) (lf 3457383))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 9150666024534118629430) (lf 11611185285) (lf 11611185285)) (node (lf 129755929673868) (lf 5534689829625983565832) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023651) (lf 8191237162221244547104) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 9150359763266782461976) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 1116998268758081600) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419007622332438) (lf 7453250292487068925960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 1071984268622544976) (lf 3449251) (lf 3449251))) (node (node (lf 10268893333) (lf 136349911810076) (lf 10268893333) (lf 10268893333)) (node (lf 2040001) (lf 1130493675819008012) (lf 2040001) (lf 2040001)) (node (lf 17248821457) (lf 7674728317161321299980) (lf 17248821457) (lf 17248821457)) (lf 3473717)) (node (node (lf 14966841503) (lf 126455917625396) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 1130514568150859812) (lf 56629748359235) (lf 56629748359235)) (node (lf 132506789404873) (lf 7231844335302459260950) (lf 132506789404873) (lf 132506789404873)) (lf 3375481))) (node (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 1324114369164140578) (lf 131954818023496) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 16040730831) (lf 6051207670890045292552) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 7305793448880598712356) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 864774698452910104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1080981565830021206) (lf 3691421747) (lf 3691421747)) (node (lf 15101255881) (lf 7453376393276635529224) (lf 15101255881) (lf 15101255881)) (lf 3244303)) (node (node (lf 711654513434574986) (lf 8412724189696705167388) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550638) (lf 1130496974890811412) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 6051252713483388846100) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 123705863954589) (lf 1026919677798596660) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466154191170060422) (lf 1130512369530224682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630361895557480490) (lf 7231979443291280621590) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 774702707851493400))))) (node (node (node (node (node (lf 286725) (lf 900803497418096664) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 8855473082258443518004) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 1130534359763107882) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 7674728322658879438870) (lf 15906676909) (lf 15906676909))) (node (node (lf 1206988890464952324) (lf 1008911878707740736) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 15503646887) (lf 126458199326806) (lf 15503646887) (lf 15503646887)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 8191291207615796346916) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029701) (lf 1026904284635807768) (lf 29138736029701) (lf 29138736029701)) (node (lf 12148170899) (lf 1035945569153761366) (lf 12148170899) (lf 12148170899)) (node (lf 1843353) (lf 7674755336560062316552) (lf 1843353) (lf 1843353)) (lf 3195157)) (node (node (lf 18143888236565) (lf 1116978477548781596) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1130525562193559572) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 7453205263087864905748) (lf 195719848542244) (lf 195719848542244)) (lf 3293511))) (node (node (node (lf 1335435) (lf 1008892087766876188) (lf 1335435) (lf 1335435)) (node (lf 6644097059) (lf 8486367065097252634678) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 138004280164422) (lf 13490495625) (lf 13490495625)) (node (lf 131957436235982) (lf 7305631313796454940698) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 1035945571099918422) (lf 1695889) (lf 1695889)) (node (lf 163834346438699) (lf 131956697071716) (lf 163834346438699) (lf 163834346438699)) (node (lf 16175079633) (lf 7010483398720960593928) (lf 16175079633) (lf 16175079633)) (node (lf 2105533) (lf 7305793463174249873470) (lf 2105533) (lf 2105533))) (node (node (lf 30238650343447) (lf 9150359765465805717532) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680279) (lf 1080989262411546724) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (lf 3391773)) (node (node (lf 103914654638221) (lf 125355869110316) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 1130493676758532122) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 7674701299961603538964) (lf 56631493189671) (lf 56631493189671)) (lf 3211615))) (node (node (node (lf 4630814725) (lf 1116987274648551468) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 8412724203990356328502) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906513099) (lf 6051162634893771505672) (lf 15906513099) (lf 15906513099)) (node (lf 1085498367919587536) (lf 7305658338692754096160) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731785) (lf 1080989264223535204) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 105560230543424) (lf 130303739125901) (lf 130303739125901)) (node (lf 14094467220) (lf 8781388844198808289288) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 1071984267817238596) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 8855256896282189807644) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1130511267736879112) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609909481630) (lf 6125039685380314759180) (lf 122609909481630) (lf 122609909481630)) (lf 3260715)) (node (node (lf 6375596055) (lf 1026915280154820652) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 1130512368859136032) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 1044949472692011028) (lf 135805189808295) (lf 135805189808295)) (lf 3244399))) (node (node (node (lf 40133852209157) (lf 1080963975187660854) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517413499013) (lf 125357211287616) (lf 99517413499013) (lf 99517413499013)) (node (lf 6376005711) (lf 6272559592575707807752) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 8191246169420499304480) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 105563317338136) (lf 5570207763) (lf 5570207763)) (node (lf 4362444817) (lf 1117002666804461640) (lf 4362444817) (lf 4362444817)) (node (lf 14967038151) (lf 7305766411889671651336) (lf 14967038151) (lf 14967038151)) (lf 3178761)) (node (node (lf 10268876937) (lf 864776897476165660) (lf 10268876937) (lf 10268876937)) (node (lf 12953559197) (lf 1130512367516958732) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 6124994653782087483412) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 35736342732825) (lf 864790090541957172) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687948871) (lf 1130496976098770982) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 7231862349700968775702) (lf 16175145189) (lf 16175145189)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 1026904286984699928) (lf 548899) (lf 548899)) (node (lf 7084274890716363292816) (lf 117659958689846) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1477220814650114056) (lf 1130517868430622782) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211051) (lf 7453376400973216923670) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246853) (lf 963880280480464968) (lf 10537246853) (lf 10537246853)) (node (lf 11208532105) (lf 15301640282) (lf 11208532105) (lf 11208532105)) (node (lf 62127843434569) (lf 1044917586049024008) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 7674728331454972461094) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 8486529178191163850776) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 123152416637018) (lf 1482805) (lf 1482805)) (node (lf 16711950537) (lf 8191291192222633558024) (lf 16711950537) (lf 16711950537)) (lf 3211543)) (node (node (lf 1946378261) (lf 9150395803058917769260) (lf 1946378261) (lf 1946378261)) (node (lf 12953575585) (lf 1130493676490096662) (lf 12953575585) (lf 12953575585)) (node (lf 128108474425541) (lf 8781370836397368541204) (lf 128108474425541) (lf 128108474425541)) (lf 3490121))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 8265042165009354391606) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035209) (lf 138004280197194) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407076245678) (lf 7305658335394219212826) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 123154631229530) (lf 1302663) (lf 1302663)) (node (lf 95669055742090) (lf 136354877866086) (lf 95669055742090) (lf 95669055742090)) (node (lf 8855446076609906933904) (lf 7674566185375712411656) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7449862207) (lf 1044943977952362558) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256632915856673923090) (lf 810733700873879580) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 65424633159703) (lf 1117019159479009382) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 8781316788803793485836) (lf 6510338079) (lf 6510338079)) (lf 3277089)) (node (node (lf 846764701413228684) (lf 136350985551916) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13624729795) (lf 1130511268944838682) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 7674728321559367811092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 98965375369268) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1026920777712959542) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906463885) (lf 7231754255613330292744) (lf 15906463885) (lf 15906463885)) (node (lf 974947) (lf 7305676353091263610912) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1117024658043895920) (lf 5436088337) (lf 5436088337)) (node (lf 1062952877763674276) (lf 9150593972437638709312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 47834326425623) (lf 7305658325498614562824) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 8191291226307494019142) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 117658213859356) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953510041) (lf 1130525561388253192) (lf 12953510041) (lf 12953510041)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 12819112095) (lf 9150404814656219037748) (lf 12819112095) (lf 12819112095)) (node (lf 13490495621) (lf 138004279853088) (lf 13490495621) (lf 13490495621)) (node (lf 9076843046387410583718) (lf 5903651740395191353366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375473))) (node (node (node (lf 1188989885118226436) (lf 1106010) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8412526040113556504708) (lf 136352327729216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731147) (lf 7453151213295266594824) (lf 7449731147) (lf 7449731147)) (node (lf 1126035161941164210) (lf 1044949473497317408) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3422773267) (lf 123155503644696) (lf 3422773267) (lf 3422773267)) (node (lf 167130062749712) (lf 1035937872572366920) (lf 167130062749712) (lf 167130062749712)) (node (lf 14430036119) (lf 1044939576281907208) (lf 14430036119) (lf 14430036119)) (lf 3293449)) (node (node (lf 1319065) (lf 8412679153700431380508) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 138004279689228) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 7453160227091591118868) (lf 6778806307) (lf 6778806307)) (lf 3350935)) (node (node (lf 53328528744465) (lf 8265042163909842763828) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736550504854519879) (lf 1130514568285077542) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16175145161) (lf 7231871356900223533078) (lf 16175145161) (lf 16175145161)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 1116976279532273688) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 126456051843126) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512069) (lf 1130512371275055172) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 7674755344256643710998) (lf 7584211023) (lf 7584211023))) (node (node (lf 253969) (lf 1035937874518523976) (lf 253969) (lf 253969)) (node (lf 1351817) (lf 16643981402) (lf 1351817) (lf 1351817)) (node (lf 12396644407632502259728) (lf 7231817306008113594376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924214) (lf 7674737338654227218470) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876933) (lf 9150666008041444212760) (lf 10268876933) (lf 10268876933)) (node (lf 169328347742228) (lf 1080989262411497562) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087579) (lf 8781650052977196253192) (lf 6376087579) (lf 6376087579)) (lf 3408153)) (node (node (lf 88521223397525) (lf 8264961094718503436332) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231151776) (lf 1130511268676403222) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1062977070778040516) (lf 7231871355800711905300) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 963864887317676076) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 8486466144289054965814) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 1130534362313244752) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107241) (lf 7674737332057157451802) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1695903) (lf 9060565082) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 8412616123096857378880) (lf 3020251173) (lf 3020251173)) (node (lf 5839151123) (lf 6125057697579801018376) (lf 5839151123) (lf 5839151123)) (node (lf 210014103650366) (lf 1071984267414585406) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171548823) (lf 100066027552796) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388647) (lf 1130484879457419272) (lf 12282388647) (lf 12282388647)) (node (lf 6376054863) (lf 7231799293808627335180) (lf 6376054863) (lf 6376054863)) (lf 3211559)) (node (node (lf 2214846491) (lf 8265042159511796252716) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1130525562596212762) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 7453376399873705295892) (lf 131407277777095) (lf 131407277777095)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 98965107064884) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 8855473083357955145782) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906414733) (lf 8190984947447971807240) (lf 15906414733) (lf 15906414733)) (node (lf 679987) (lf 7305793446681575456800) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 702645111867277336) (lf 14026940557) (lf 14026940557)) (node (lf 1062952877763625100) (lf 1035933474525855808) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426780905495) (lf 1044926382142177288) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 8191291228506517274698) (lf 3326211) (lf 3326211))) (node (node (lf 1261025489527668744) (lf 126454307012636) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1482905) (lf 1130485979237498892) (lf 1482905) (lf 1482905)) (node (lf 17248821471) (lf 7305658327697637818380) (lf 17248821471) (lf 17248821471)) (lf 3375413)) (node (node (lf 14966579355) (lf 12080332852) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 1130507971080994852) (lf 15369543813) (lf 15369543813)) (node (lf 128108608659657) (lf 6051252714582900473878) (lf 128108608659657) (lf 128108608659657)) (lf 3359091))) (node (node (node (lf 7379382255801213173892) (lf 15436144742) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 161635054706722) (lf 125357748158536) (lf 161635054706722) (lf 161635054706722)) (node (lf 14027448523) (lf 8781316786604770230280) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7305676355290286866468) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (node (lf 167133284139024) (lf 9150666034429723279432) (lf 167133284139024) (lf 167133284139024)) (node (lf 1761481) (lf 8191237149027105013768) (lf 1761481) (lf 1761481)) (lf 3293453)) (node (node (lf 1270064574955225115) (lf 85769021243420) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1432179870104207390) (lf 1130491477332590612) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 15504023779) (lf 8781325800401094754324) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 87046201075363972919820304) (lf 8486466143189543338036) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023109831) (lf 1130534359494672422) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098570) (lf 1044926383081701398) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 900805696441352220) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 7379562420672666271798) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 1130534361507938372) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927759) (lf 1071984264730230806) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187979) (lf 117656804606038) (lf 1187979) (lf 1187979)) (node (lf 127554490237064) (lf 131956428636256) (lf 127554490237064) (lf 127554490237064)) (node (lf 15101206735) (lf 1044919785072312328) (lf 15101206735) (lf 15101206735)) (node (lf 2105595) (lf 8191291208715307974694) (lf 2105595) (lf 2105595))) (node (node (lf 12147925125) (lf 7895981168451274506268) (lf 12147925125) (lf 12147925125)) (node (lf 12685058197) (lf 136347495776346) (lf 12685058197) (lf 12685058197)) (node (lf 745501) (lf 6124985642184786214924) (lf 745501) (lf 745501)) (lf 3195163)) (node (node (lf 103914386186389) (lf 105564659515436) (lf 103914386186389) (lf 103914386186389)) (node (lf 6644342851) (lf 1130525562327777302) (lf 6644342851) (lf 6644342851)) (node (lf 1062977070777794724) (lf 8191102047635353419796) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 1026915282369413164) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 1026920777310224438) (lf 1351717) (lf 1351717)) (node (lf 1486246157188972619) (lf 5460866824533992112136) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507057856721) (lf 7231862355198526914592) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140957193) (lf 1080987064931844192) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059301) (lf 963875880487796800) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134467) (lf 7305649318299359805448) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 8781541999571487998020) (lf 17248821441) (lf 17248821441))) (node (node (lf 6715326495144419672198) (lf 8264961085922410414108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16577454263) (lf 1130493675550572552) (lf 16577454263) (lf 16577454263)) (node (lf 1008928926440472734) (lf 1044917586317459468) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326247)) (node (node (lf 2080595991) (lf 8412679162496524402732) (lf 2080595991) (lf 2080595991)) (node (lf 1459205866317692932) (lf 1130494776672829472) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407143526599) (lf 8781541973183208931348) (lf 131407143526599) (lf 131407143526599)) (lf 3506535))) (node (node (node (lf 1237127) (lf 900819990092513334) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 109964048269376) (lf 15369347237) (lf 15369347237)) (node (lf 129756332327052) (lf 5682263782215928414216) (lf 129756332327052) (lf 129756332327052)) (node (lf 2023635) (lf 1044942876427452448) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 8264952076524132401176) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 9150666030031676768320) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248573974) (lf 7674611221371986198536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 1071984269562069086) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929289) (lf 7379562406379015110684) (lf 88520954929289) (lf 88520954929289)) (node (lf 2039961) (lf 1130494775330652172) (lf 2039961) (lf 2039961)) (node (lf 15101206689) (lf 7674737324360576057356) (lf 15101206689) (lf 15101206689)) (lf 3522869)) (node (node (lf 8191210140627843104918) (lf 12080463924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47834058006599) (lf 1130517866685792292) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145191) (lf 7305631311597431685142) (lf 16175145191) (lf 16175145191)) (lf 3408249))) (node (node (node (lf 1663115) (lf 16644137080) (lf 1663115) (lf 1663115)) (node (lf 12282290339) (lf 136352864600136) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 7674728330355460833316) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 9150449835259330035736) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1008923971389489238) (lf 3557187619) (lf 3557187619)) (node (lf 16711950551) (lf 7674737322161552801800) (lf 16711950551) (lf 16711950551)) (lf 3260687)) (node (node (lf 86871888846986) (lf 1008892085552283676) (lf 86871888846986) (lf 86871888846986)) (node (lf 105565935550622) (lf 1130507970007253012) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 6125039689778361270292) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 123705863954585) (lf 1035926877187555380) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486466157489772093574) (lf 1130514568553513002) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177957) (lf 7305766419586253045782) (lf 16175177957) (lf 16175177957)) (lf 810731504870522904))))) (node (node (node (node (node (lf 548869) (lf 963853892201398296) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 9150666023434607001652) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 1130511271360757822) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 8191237156723686408214) (lf 1941677) (lf 1941677))) (node (node (lf 95118293082253) (lf 1026926277485690944) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875364007) (lf 14362165334) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 7453160220494521352200) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 7305766428382346068006) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 8412724187497681911832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388643) (lf 1080981565830152278) (lf 12282388643) (lf 12282388643)) (node (lf 2040009) (lf 8191264170624869285896) (lf 2040009) (lf 2040009)) (lf 3227925)) (node (node (lf 18143888236557) (lf 9150666010240467468316) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 1130534358286712852) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 7674566191972782178324) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663))) (node (node (node (lf 1597579) (lf 1026906486007955484) (lf 1597579) (lf 1597579)) (node (lf 6644129827) (lf 864791191127326774) (lf 6644129827) (lf 6644129827)) (node (lf 128106595131529) (lf 1130534361642156102) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957436235950) (lf 8191075029336124031002) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302667) (lf 1080981567373705302) (lf 1302667) (lf 1302667)) (node (lf 163834346430498) (lf 136354743648356) (lf 163834346430498) (lf 163834346430498)) (node (lf 15101206673) (lf 7231844327605877866504) (lf 15101206673) (lf 15101206673)) (node (lf 1941693) (lf 7674728344649111994430) (lf 1941693) (lf 1941693))) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 1117018059967381604) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338139) (lf 7674512144379207122956) (lf 6510338139) (lf 6510338139)) (lf 3178785)) (node (node (lf 103914386137229) (lf 126455380754476) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1130494776270176282) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780391) (lf 1044939577087213588) (lf 65428391780391) (lf 65428391780391)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 819754097288069172) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 1008906379203444790) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027415693) (lf 6124949611188743929864) (lf 14027415693) (lf 14027415693)) (node (lf 1153054011731837136) (lf 7674593220167616217120) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 139273) (lf 1117018060974129252) (lf 139273) (lf 139273)) (node (lf 103915460010125) (lf 1080969471202115648) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 6272640657369000624136) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 7674755370644922777670) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768341) (lf 9150404801462079504412) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 1130512367248523272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 7231844329804901122060) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 6375858207) (lf 1035922479409578028) (lf 6375858207) (lf 6375858207)) (node (lf 15369543875) (lf 1130514567882424352) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 8781587009179482718228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 1116992772206690358) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229502117) (lf 126456722931776) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449747535) (lf 7010429355525432049672) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1044943975939096608) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (node (lf 7583834157) (lf 1008916274808094792) (lf 7583834157) (lf 7583834157)) (node (lf 16577716439) (lf 7453340364479616499720) (lf 16577716439) (lf 16577716439)) (lf 3211529)) (node (node (lf 1253525) (lf 9150449837458353291292) (lf 1253525) (lf 1253525)) (node (lf 12685058221) (lf 1130514566540247052) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 6272568606372032331796) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 53328528777241) (lf 8265006135112823734324) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512367419458) (lf 1130507971215212582) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16712016101) (lf 7305649325995941199894) (lf 16712016101) (lf 16712016101)) (lf 3539321)))) (node (node (node (node (lf 1161964990027153412) (lf 1035911486239457304) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8264866511433774596240) (lf 12214550582) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1477224663142154248) (lf 1130525565012131902) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856929871) (lf 7674737329858134196246) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11610988677) (lf 109960223211592) (lf 11610988677) (lf 11610988677)) (node (lf 15637733541) (lf 15435874394) (lf 15637733541) (lf 15637733541)) (node (lf 62128917192777) (lf 8781325793804024987656) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 1044942876830105638) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 1035911484293300248) (lf 10537312403) (lf 10537312403)) (node (lf 169328347856932) (lf 1080987063388209242) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950489) (lf 1044949471886704648) (lf 16711950489) (lf 16711950489)) (lf 3227927)) (node (node (lf 18143888187405) (lf 100067101294636) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559295) (lf 1130494776001740822) (lf 17248559295) (lf 17248559295)) (node (lf 130307766132933) (lf 7305649324896429572116) (lf 130307766132933) (lf 130307766132933)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 11543830572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 8486403093894271664182) (lf 15235063971) (lf 15235063971)) (node (lf 15638012041) (lf 1130534361910591562) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 7305676349792728727578) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 125353654517850) (lf 1433735) (lf 1433735)) (node (lf 94569476931722) (lf 16107044970) (lf 94569476931722) (lf 94569476931722)) (node (lf 1728595) (lf 8191075019440519381000) (lf 1728595) (lf 1728595)) (node (lf 210014640652382) (lf 1044946176975650878) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777031044749778962) (lf 8264952078723155656732) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11437512784544503578662) (lf 9150666050922397696102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087639) (lf 5903633720499123699724) (lf 6376087639) (lf 6376087639)) (lf 3195173)) (node (node (lf 846763051944411276) (lf 864785692495446060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161600707) (lf 1130512368456482842) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 8191237155624174780436) (lf 131407277777123) (lf 131407277777123)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 1008905281637974068) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 8855464076158700388406) (lf 11611185315) (lf 11611185315)) (node (lf 15906513093) (lf 7305541231908302716936) (lf 15906513093) (lf 15906513093)) (node (lf 974899) (lf 1044928582776078368) (lf 974899) (lf 974899))) (node (node (lf 663569) (lf 6641530511643681980440) (lf 663569) (lf 663569)) (node (lf 1062944631225090188) (lf 8486529200181396406336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65427317907527) (lf 7453232278088559411208) (lf 65427317907527) (lf 65427317907527)) (node (lf 3285391) (lf 1044949476047454278) (lf 3285391) (lf 3285391))) (node (node (lf 1261025489527685140) (lf 10469720092) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499289) (lf 138004279656456) (lf 1499289) (lf 1499289)) (node (lf 6510223393) (lf 8191075021639542636556) (lf 6510223393) (lf 6510223393)) (lf 3260721)) (node (node (lf 14966595743) (lf 105565196386356) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 1130534359092019232) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 7231817313704694988822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408241))) (node (node (node (lf 1188989885655154697) (lf 1138778) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 7674512142180183867400) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 1044957170078826528) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 125354526933016) (lf 5570256915) (lf 5570256915)) (node (lf 167133284139052) (lf 8855473093253559795784) (lf 167133284139052) (lf 167133284139052)) (node (lf 122609976533143) (lf 7305793433487435923464) (lf 122609976533143) (lf 122609976533143)) (lf 3178765)) (node (node (lf 1269787) (lf 963856089278496796) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 1130534357749841932) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 7674521155976508391444) (lf 7181492323) (lf 7181492323)) (lf 3375425)) (node (node (lf 53330676293657) (lf 8486403092794760036404) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736550504854511682) (lf 1130517866820010022) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016073) (lf 7305658333195195957270) (lf 16712016073) (lf 16712016073)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 774704906874748956) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 12214681654) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 110514274869385) (lf 1130514570298343492) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960551) (lf 8191291199919214952470) (lf 7449960551) (lf 7449960551))) (node (node (lf 647185) (lf 109960223342664) (lf 647185) (lf 647185)) (node (lf 1908901) (lf 125359358771296) (lf 1908901) (lf 1908901)) (node (lf 12396716465226540187664) (lf 7305604282303086018568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3080313) (lf 8191246172719034187814) (lf 3080313) (lf 3080313))) (node (node (lf 12147957909) (lf 6715389547731715719196) (lf 12147957909) (lf 12147957909)) (node (lf 12148170917) (lf 126450951569498) (lf 12148170917) (lf 12148170917)) (node (lf 6107521051) (lf 1071984263790706696) (lf 6107521051) (lf 6107521051)) (lf 3424537)) (node (node (lf 88521223397517) (lf 8486322023603420708908) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1130512368188047382) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040484) (lf 7305658332095684329492) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 94567328858156) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 963870382929657910) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 138004280361054) (lf 58829979607107) (lf 58829979607107)) (node (lf 141303419363561) (lf 8191246166121964421146) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1695919) (lf 136348502523994) (lf 1695919) (lf 1695919)) (node (lf 3020251149) (lf 900825485704495168) (lf 3020251149) (lf 3020251149)) (node (lf 1761491) (lf 6272631650169745866760) (lf 1761491) (lf 1761491)) (node (lf 17249018097) (lf 7674737355146901635140) (lf 17249018097) (lf 17249018097))) (node (node (lf 100615985488019) (lf 7084369465202851627036) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388631) (lf 1130485978969063432) (lf 12282388631) (lf 12282388631)) (node (lf 6376054815) (lf 7305586270103599759372) (lf 6376054815) (lf 6376054815)) (lf 3227943)) (node (node (lf 2214846487) (lf 900814490588217388) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 138004279803930) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 7674737328758622568468) (lf 131407277777063) (lf 131407277777063)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 1080962875676033076) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 1080963973644107830) (lf 125906229436579) (lf 125906229436579)) (node (lf 129756332376260) (lf 1044912088490803208) (lf 129756332376260) (lf 129756332376260)) (node (lf 1666396739890462770) (lf 7453367399271520305184) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715081) (lf 9150287705672744402968) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8855473088855513284672) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 7231889363602151653384) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3350935) (lf 1044949476315889738) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929301) (lf 10469851164) (lf 88520954929301) (lf 88520954929301)) (node (lf 2039989) (lf 1130488178260787212) (lf 2039989) (lf 2039989)) (node (lf 15101321377) (lf 7305766414088694906892) (lf 15101321377) (lf 15101321377)) (lf 3391797)) (node (node (lf 12819095703) (lf 123157382692916) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1130511269615927332) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 6125039690877872898070) (lf 15638257893) (lf 15638257893)) (lf 3391859))) (node (node (node (lf 1155211) (lf 1106026) (lf 1155211) (lf 1155211)) (node (lf 1324114369164140578) (lf 126457259802696) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14027448519) (lf 5682272789415183171592) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7305766427282834440228) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (node (lf 1369155863667114000) (lf 1008923970718351446) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 2040023) (lf 1044942874816839688) (lf 2040023) (lf 2040023)) (lf 3162383)) (node (node (lf 1270064574955216914) (lf 1080949679992815644) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 106115691372719) (lf 1130493676355878932) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789635) (lf 7305604288900155785236) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 87046201075363972919787536) (lf 9150548929844295155764) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7896134315035445444742) (lf 1130507971483648042) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545429098538) (lf 7231889371298733047830) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 963856091224653852) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 7896071254737473241142) (lf 6644080675) (lf 6644080675)) (node (lf 15638012103) (lf 1130514570432561222) (lf 15638012103) (lf 15638012103)) (node (lf 13503521126143666995278) (lf 6051252716781923729434) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1187975) (lf 1008923973335646294) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 6051252706886319079432) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056429) (lf 7305766430581369323562) (lf 2056429) (lf 2056429))) (node (node (lf 6641530511650192507012) (lf 774704903854850076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148056213) (lf 1117024657037197402) (lf 12148056213) (lf 12148056213)) (node (lf 794653) (lf 6272559594774731063308) (lf 794653) (lf 794653)) (lf 3244315)) (node (node (lf 103914386186381) (lf 109962706092076) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 138004279771158) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 8781397857995132813332) (lf 1892455) (lf 1892455)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 1035922481355735084) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338083) (lf 100062672404534) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175328519692063694914) (lf 5534653800828964536328) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 141303419314385) (lf 7305649331493499338784) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1008911876090445888) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728709) (lf 7453223270889304653832) (lf 1728709) (lf 1728709)) (node (lf 1157561459784024256) (lf 8191291225207982391364) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7895918115861830975622) (lf 8412535038512355262492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282290327) (lf 1130494775062216712) (lf 12282290327) (lf 12282290327)) (node (lf 123160269340830) (lf 8781325796003048243212) (lf 123160269340830) (lf 123160269340830)) (lf 3162411)) (node (node (lf 4228112411) (lf 9150548925446248644652) (lf 4228112411) (lf 4228112411)) (node (lf 13490495683) (lf 1130496975696117792) (lf 13490495683) (lf 13490495683)) (node (lf 127008828350631) (lf 7674755343157132083220) (lf 127008828350631) (lf 127008828350631)) (lf 3391851))) (node (node (node (lf 1368199) (lf 963870384875814966) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 117660629778496) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 5903624711100845686792) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8781532972581023940640) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 8265105225299742343240) (lf 16040452263) (lf 16040452263)) (node (lf 14967038163) (lf 8191120055436793167880) (lf 14967038163) (lf 14967038163)) (lf 3514795)) (node (node (lf 10805780631) (lf 864776896402423836) (lf 10805780631) (lf 10805780631)) (node (lf 1116998272919437464) (lf 1130496974353940492) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 17248821409) (lf 1044943974596919308) (lf 17248821409) (lf 17248821409)) (lf 3359031)) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 1130525563267301412) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257865) (lf 7674566193072293806102) (lf 15638257865) (lf 15638257865)) (lf 3424633))) (node (node (node (lf 1155085) (lf 900825487650652224) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 14362034262) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 6272568599774962565128) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 7674737337554715590692) (lf 7986798679) (lf 7986798679))) (node (node (lf 29138736029715) (lf 8486403077401597247512) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187603) (lf 8486529212276024311894) (lf 3557187603) (lf 3557187603)) (node (lf 15101255833) (lf 8191246156226359771144) (lf 15101255833) (lf 15101255833)) (lf 3293455)) (node (node (lf 85772310036618) (lf 8855446047466539712540) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935485086) (lf 1130512368053829652) (lf 105565935485086) (lf 105565935485086)) (node (lf 1035953273856082082) (lf 6272613642368306118676) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293509)) (node (node (lf 123708011454623) (lf 1080962874132348980) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489704943750) (lf 1130517867088445482) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974509) (lf 8191210135125922136086) (lf 1974509) (lf 1974509)) (lf 819738704125280280))))) (node (node (node (node (node (lf 286739) (lf 83571944144920) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 105565330604086) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 1130512370872401982) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1044942875756363798) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 1035933476472012864) (lf 10537279629) (lf 10537279629)) (node (lf 8486322024707295297670) (lf 136353804124246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 7674521149379438624776) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 1044939578295173158) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 1008889886529028120) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 9150666042126304673878) (lf 12282388627) (lf 12282388627)) (node (lf 1646745) (lf 1044946173351772168) (lf 1646745) (lf 1646745)) (lf 3277077)) (node (node (lf 2214830107) (lf 98967589650476) (lf 2214830107) (lf 2214830107)) (node (lf 175926223028256) (lf 1130488178931875862) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603336999258325028) (lf 8191075026037589147668) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408201))) (node (node (node (lf 1335443) (lf 1026906486276390940) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 8855301946572114755638) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 1130517869235929162) (lf 15638077641) (lf 15638077641)) (node (lf 131957436039342) (lf 7305649328194964455450) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433739) (lf 1117010364392734806) (lf 1433739) (lf 1433739)) (node (lf 783720904639398026) (lf 15435907174) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174948497) (lf 7305631303900850290696) (lf 16174948497) (lf 16174948497)) (node (lf 140754267504828) (lf 1044942878440718398) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 47832447000599) (lf 7084360458003596869660) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 9150666049822886068324) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 8191020978444014092300) (lf 6510338135) (lf 6510338135)) (lf 3211553)) (node (node (lf 720662262378037388) (lf 11543593004) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 1130496975293464602) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 7305793440084505690132) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 900818890580885556) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 8855446061760190873654) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906463941) (lf 6272523563778688778248) (lf 15906463941) (lf 15906463941)) (node (lf 1153054011731804368) (lf 8191102054232423186464) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5435957257) (lf 1117019160485757030) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 8412724209487914467392) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641470535) (lf 7010510420318724866056) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227907) (lf 8191264204709729747014) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 105563585773596) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499317) (lf 1130514566271811592) (lf 1499317) (lf 1499317)) (node (lf 6510338129) (lf 7305631306099873546252) (lf 6510338129) (lf 6510338129)) (lf 3178801)) (node (node (lf 10805829787) (lf 8855473077860397006892) (lf 10805829787) (lf 10805829787)) (node (lf 1646789) (lf 1130517866417356832) (lf 1646789) (lf 1646789)) (node (lf 9076870068535266394278) (lf 1044957169273520148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309935))) (node (node (node (lf 1188963496839159812) (lf 13422878792) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 125905692565637) (lf 12885770304) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 7231790284410349322248) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 8781541979780278698016) (lf 1859763) (lf 1859763))) (node (node (lf 3422740499) (lf 117657945423896) (lf 3422740499) (lf 3422740499)) (node (lf 7583670289) (lf 9150593976835685220424) (lf 7583670289) (lf 7583670289)) (node (lf 14967038103) (lf 7674701293364533772296) (lf 14967038103) (lf 14967038103)) (lf 3227913)) (node (node (lf 10805780617) (lf 900805694495195164) (lf 10805780617) (lf 10805780617)) (node (lf 12685058205) (lf 1130517865075179532) (lf 12685058205) (lf 12685058205)) (node (lf 7181475939) (lf 7231799298206673846292) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 53330676293661) (lf 8486367063997741006900) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106405347394) (lf 1130511269750145062) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15638241481) (lf 7674584207470803320854) (lf 15638241481) (lf 15638241481)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 83571944275992) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773784) (lf 123157516910646) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1477224663142137864) (lf 138004280098878) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7584211047) (lf 8191246163922941165590) (lf 7584211047) (lf 7584211047))) (node (node (lf 11611119757) (lf 1008916276754251848) (lf 11611119757) (lf 11611119757)) (node (lf 1368201) (lf 868442) (lf 1368201) (lf 1368201)) (node (lf 53331750363153) (lf 5903651732698609958920) (lf 53331750363153) (lf 53331750363153)) (node (lf 25233924214) (lf 8781532975879558823974) (lf 25233924214) (lf 25233924214))) (node (node (lf 12147925139) (lf 1080947480969691160) (lf 12147925139) (lf 12147925139)) (node (lf 169328347856916) (lf 1117015860944044122) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117015867253129368) (lf 8781587002582412951560) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3277079)) (node (node (lf 2214830101) (lf 7379517379178834346028) (lf 2214830101) (lf 2214830101)) (node (lf 12953559201) (lf 1130496975025029142) (lf 12953559201) (lf 12953559201)) (node (lf 128108474179749) (lf 7674584206371291693076) (lf 128108474179749) (lf 128108474179749)) (lf 3244363))) (node (node (node (lf 1089541) (lf 11543863340) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 9150485880549023481910) (lf 11476983971) (lf 11476983971)) (node (lf 8560226109437932765320) (lf 1130525566220091472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584211025) (lf 7305793443383040573466) (lf 7584211025) (lf 7584211025))) (node (node (lf 1695879) (lf 126452897726554) (lf 1695879) (lf 1695879)) (node (lf 95668988559498) (lf 16643981418) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 1044923083607244808) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652350) (lf 1044949475510583358) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10256777044239291973655) (lf 8412526031313100505116) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 11437512784544503578646) (lf 1117024657037197418) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087631) (lf 6051207673089068548108) (lf 6376087631) (lf 6376087631)) (lf 3227941)) (node (node (lf 846764701413179532) (lf 8265006130714777223212) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235342531) (lf 1130514567479771162) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 1044942875622146068) (lf 128108608643271) (lf 128108608643271)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 1008905281906409524) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 9150611981338590085174) (lf 12148056227) (lf 12148056227)) (node (lf 14027366541) (lf 7453115184498247565320) (lf 14027366541) (lf 14027366541)) (node (lf 811091) (lf 7305766425083811184672) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 6715317487938654404632) (lf 9731940489) (lf 9731940489)) (node (lf 1062952877763674252) (lf 1026926275271098432) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232641372183) (lf 7674593206973476683784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 1044957172628963398) (lf 3293443) (lf 3293443))) (node (node (lf 1261021641035644936) (lf 123155772080156) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2039991) (lf 1130534357481406472) (lf 2039991) (lf 2039991)) (node (lf 1585320401457250336) (lf 1044923083875680268) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309873)) (node (node (lf 10671579287) (lf 109963242962996) (lf 10671579287) (lf 10671579287)) (node (lf 1876165) (lf 1130494776941264932) (lf 1876165) (lf 1876165)) (node (lf 9076870067985174806694) (lf 7305604289999667413014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457393))) (node (node (node (lf 10268778629) (lf 15033491552) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137507) (lf 13422510152) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731143) (lf 8191020976244990836744) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 7231871364596804927524) (lf 991351) (lf 991351))) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (node (lf 167133283975184) (lf 1080973869248757832) (lf 167133283975184) (lf 167133283975184)) (node (lf 9076798001593970114710) (lf 7453367386077380771848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 1270031589472165906) (lf 9150548916650155622428) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 4362592311) (lf 1130485979774369812) (lf 4362592311) (lf 4362592311)) (node (lf 6913024067) (lf 8191029990041315360788) (lf 6913024067) (lf 6913024067)) (lf 3408193)) (node (node (lf 87045020344130017658339344) (lf 8855337974269622157364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007083520195) (lf 1130525563401519142) (lf 127007083520195) (lf 127007083520195)) (node (lf 9150666052579048063176) (lf 7674593214670058078230) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 810733703893778460) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1130517868833275972) (lf 14027399367) (lf 14027399367)) (node (lf 61030076833871) (lf 1044949472826228758) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 1080973870792310856) (lf 647199) (lf 647199)) (node (lf 15637717129) (lf 126458870415456) (lf 15637717129) (lf 15637717129)) (node (lf 12396716473473078771728) (lf 7674539163777948139528) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105593) (lf 1044943976341749798) (lf 2105593) (lf 2105593))) (node (node (lf 10537312389) (lf 94568469331996) (lf 10537312389) (lf 10537312389)) (node (lf 12148170901) (lf 1080990361923141722) (lf 12148170901) (lf 12148170901)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 103914654638235) (lf 819749697295401004) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 1130514567211335702) (lf 4765294659) (lf 4765294659)) (node (lf 1044961022799544484) (lf 7453232284685629177876) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211601))) (node (node (node (lf 4630585349) (lf 1008900883591462956) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 9150548930943806783542) (lf 15235113123) (lf 15235113123)) (node (lf 1486237360290619458) (lf 1130534363252768862) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 132507192074449) (lf 6125057710773940551712) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 9150485886046581620800) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 7010501413119470108680) (lf 1728707) (lf 1728707)) (node (lf 17248952545) (lf 8191246189211708604484) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782145171) (lf 7379517370382741323804) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292327) (lf 1130488177992351752) (lf 12819292327) (lf 12819292327)) (node (lf 105784551419033653416149022) (lf 7674521151578461880332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260711)) (node (node (lf 4228128799) (lf 963864884297777196) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1130534358689366042) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 8191246162823429537812) (lf 135805324288199) (lf 135805324288199)) (lf 3408231))) (node (node (node (lf 7231862348606289805445) (lf 1116991672695062580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 1116992771199942710) (lf 12148121765) (lf 12148121765)) (node (lf 129756332376204) (lf 8781280757807751200776) (lf 129756332376204) (lf 129756332376204)) (node (lf 2056439) (lf 7674728328156437577760) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 774702705905336344) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 1080969471202246720) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 7305676339897124077576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3416479) (lf 1044957173300052048) (lf 3416479) (lf 3416479))) (node (node (lf 84122774184073) (lf 131951865233436) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581209) (lf 1130491476795719692) (lf 1581209) (lf 1581209)) (node (lf 123710025113761) (lf 1044939576550342668) (lf 123710025113761) (lf 123710025113761)) (lf 3424565)) (node (node (lf 14966579351) (lf 125356405981236) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 1130512369127571492) (lf 47833655337027) (lf 47833655337027)) (node (lf 136905372803303) (lf 7010483406417541988374) (lf 136905372803303) (lf 136905372803303)) (lf 3252619))) (node (node (node (lf 1269899) (lf 1138794) (lf 1269899) (lf 1269899)) (node (lf 161635054829607) (lf 13422641224) (lf 161635054829607) (lf 161635054829607)) (node (lf 14966989007) (lf 5903633718300100444168) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 1044939578160955428) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 8412580072309605793816) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1026938369496268886) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 8781532959386884407304) (lf 1761433) (lf 1761433)) (lf 3211535)) (node (node (lf 87421711769747) (lf 1116978477548650524) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144030826654) (lf 1130494775867523092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 8191048004439824875540) (lf 15369789603) (lf 15369789603)) (lf 3178821)) (node (node (lf 106113677910173) (lf 1008905279020679220) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 1130511270018580522) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545428901930) (lf 7305676347593705472022) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 702645113813434392)))) (node (node (node (node (lf 1597575) (lf 85771235835932) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8265006136212335362102) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 1130517868967493702) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058063) (lf 6125039693076896153626) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302673) (lf 1026938371845161046) (lf 1302673) (lf 1302673)) (node (lf 163830185680930) (lf 126459138850916) (lf 163830185680930) (lf 163830185680930)) (node (lf 15101206729) (lf 6125039683181291503624) (lf 15101206729) (lf 15101206729)) (node (lf 2056381) (lf 1044939578563608618) (lf 2056381) (lf 2056381))) (node (node (lf 1237015) (lf 774704904928591900) (lf 1237015) (lf 1237015)) (node (lf 846776247694688404) (lf 1035953265735155812) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 191321466421276) (lf 7231790286609372577804) (lf 191321466421276) (lf 191321466421276)) (lf 3277083)) (node (node (lf 88521223348365) (lf 11543461932) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 1130534358420930582) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365639) (lf 7231889370199221420052) (lf 61029808365639) (lf 61029808365639)) (lf 3490135))) (node (node (node (lf 2483200005) (lf 94567060553772) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 1080963973643976758) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263322349706) (lf 5682227753418909384712) (lf 113263322349706) (lf 113263322349706)) (node (lf 9445818464107210014928) (lf 7674584212968361459744) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 139277) (lf 1035953267949748324) (lf 139277) (lf 139277)) (node (lf 130303739125925) (lf 1026926274868363328) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728661) (lf 7674584199774221926408) (lf 1728661) (lf 1728661)) (node (lf 3162371) (lf 1044949475913236548) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 8486322014807327686684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16577388711) (lf 1130496974085505032) (lf 16577388711) (lf 16577388711)) (node (lf 123160269275294) (lf 7305604284502109274124) (lf 123160269275294) (lf 123160269275294)) (lf 3195179)) (node (node (lf 6375596059) (lf 94565114265644) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 1130507970812559392) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 8781559987581718446100) (lf 135805726941383) (lf 135805726941383)) (lf 3441003))) (node (node (node (lf 1630343) (lf 1008906381149601846) (lf 1630343) (lf 1630343)) (node (lf 15369412773) (lf 12885639232) (lf 15369412773) (lf 15369412773)) (node (lf 5436465227) (lf 6051198663690790535176) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 7453376406470775062560) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 8264961083723387158552) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 8486466154184659615816) (lf 16040583343) (lf 16040583343)) (node (lf 14430134471) (lf 1044928581165465608) (lf 14430134471) (lf 14430134471)) (lf 3547567)) (node (node (lf 10805780631) (lf 8265006121918684200988) (lf 10805780631) (lf 10805780631)) (node (lf 12953559221) (lf 1130507969470382092) (lf 12953559221) (lf 12953559221)) (node (lf 141302345375905) (lf 5903633724897170210836) (lf 141302345375905) (lf 141302345375905)) (lf 3408183)) (node (node (lf 35736342749209) (lf 136351522422836) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687899719) (lf 138004279885860) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803301) (lf 8191075027137100775446) (lf 136905372803301) (lf 136905372803301)) (lf 3449251))) (node (node (node (lf 9887652997286160605188) (lf 963875882433953856) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282355879) (lf 123159664394326) (lf 12282355879) (lf 12282355879)) (node (lf 16040714443) (lf 7010438362724686807048) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 1044943976207532068) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 9150485864056349065240) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 1026938369899003990) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 1044943974328483848) (lf 1843401) (lf 1843401)) (lf 3326223)) (node (node (lf 86871821664394) (lf 9150593952646429409308) (lf 86871821664394) (lf 86871821664394)) (node (lf 864796144030826654) (lf 1130514567077117972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 7231844334202947633172) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 106113677893785) (lf 8412724202890844700724) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646665) (lf 1130525563669954602) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 7305793441184017317910) (lf 16175177901) (lf 16175177901)) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p35816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfa7d5c461037e026437a86f90d821b243ca87810926148c1f24fa98fd21bda7d3c1710e361b147d2c6f701311e4638f87c50f213e2e7c586fc9f4302647b087249ed701dc0bd4f5b9eb6061403a8b6c906b26e460188350032006c02c809d015602b47768b4f1eee2edc5e68f5b1f4120d67b58f7710693e3e36086e300cd3dde0e5838b06f920d64dc8c03106a0acc5f082b516da013403a8f6b179a3ddc1498b4f1f420604048809f0f9e05ec1908339066e2edc5cf8bf301ca087c7c74fa181923ddc7d081d903aa074461b8b9f176e3d5c0a48fa381ca026437a86f70df21b0436286c90e4a1c6c38681f102e2148c0964fa187020df419c833707062e7c5f98149043e1b327cfc1d11dd93dae41a89b91806028405380b105b62fcc10f82b3056a2f845b6804d012206047b5837907060e2c5e68f9b1f3b0a4c5a74f9b8d9a050c0a58149170a2e7c7ccc0ef02751b360648f7703de1c94394872b0d821b2436686f50e621b9c3a6809904e601b403382f30b3a0f742458037184a30cc2088c1a9ed7028405389b9180620d41598be1056a2db4026809105b62fcc10f832106722e7c1498b4f1f2a2f340ca819f1ed53e5613887310d821b8c0628f771f1e05247c9c00100cd3e3e0a4812b04e23dfe38787c50e6d3dae5db80e503762e141498b4f028e00cc0628f5d82563bae03389b78e1224763f386e292371fa43814835923620d47ae83790672246c41a8f5d06f23dac4dc8c0306d62e7c7c7834f0cf227043578eeb1dcd20d641a8f6b0cc2195c04f81d903aa07440e58c37173e2edc072891d185a3c944db4f5d8706246c41a8f6b1f26028405a8f5f1eba30cc5e68f03186e3d5c7b380bf018a2db45a78f7d808a3c4a4dbcc2509de133c4db4f6987162f324dcc0791ef9246e7bf83831372246c7b58f69186e3e547cb4f699efe0e0c4dc891b1ed63da47cbc33907013da67ab80a71ed22edc7b385171ebe02fc7c88c2c9eff3dfc4dc4f91986611145b649b992363dac5cf89b9186e3e441be80b505ae150c60184c51f1f3e3c7a8c0db01ca3d427c8c9b9186e246c7b583831f223e5605080a7016a3d747af8bcd1e0630ca7c8c91b1f253c5603d8f1493732e7c48d8f6b1eae14b44dc8517176e01dc0bf8f7d01b6300c7c783831f223e4e1a483809f2301dc0bd8f6b014202d47ae8f67179a02fc0ca8b6c9f1f0de41be832105b604c45f98f8d8e22087c7c5c2711f131b4439c49b98a4a14b4290891b0d36198432b8c2d00f63c9427789b90a262edc0bd817f005210fc05a847306fa3e1e103856092371a7c34d86610cae027c05281d903aa07440e58c37176e2f3429685250a2e3d6c6168f2509de246c4dc81ab088a15827c2cf2509dd1ef63f587bc9f071ce47c0c0990da21bf27bfc33906f13df616b82aa9ed73ddc5e68f6b176e06ec5cf8f7b86723de61c583789ed73ddc5e681b1012601dc0bd8193030206545c28b6d007201fc37786c50e9206c40498f6b06fa0e0c1754f77836206cc0da8bb7173e3dd603b8f689ee3087c1384f6b8362029c05a82db05ae3dac5f98c03186e087c29f8f7106f23dd45db817f01e62e7c0da855517993dd60dd8f7386722e7a7b8c0931edf0e0c7b6c2eb0e8e1b0439e829e9ed7070c0df8b9f176e3da6079817e9ecf0bac7b2c0991ec71d1c7b0c7e70de93d7e06682eb0e8e1b0437a809908be11847aa4f5d81920bac3a3874d0d821b3437a872b01323d5c61b853f0a8a07cc0c08f5b02f62eda48ecbb7179a3d6c7ab869f0a2e24740b881ab0e361c7c36286cd0dee1e4421b80990732032c60d844f18653d6e0c08183030a2e145b68f59809602427abc46d08d23d566128f2518591f3e04f80a107011b6e36d87ce9ea70f3c2c94f519dda2eda7a7c48708a93bb603b817e86f719bc776437986f602c41bc476385be18ac059837c8dbf190432484790c5508ce36f8762846308c4119866a8fdb19bc7a486e18dc21fb27a6c08708b53d2e338868e9e9319bc3584f478d260c3c7a2c7db0eab1fac3aa46e18dc21f643494f438cfa0f7c26a4f4181f60c3a79fc66f0d253cf633d86b08ebb1db43abc7ef0eb91b663ab83870db21dc23a9c7ed0fde1d4a79dc2f9061d1c5e093832e8dbb1b7438b47618db21d84197479d8fde1e7279cc7df0ead3cde01380290af93cd63408f33824e135a798c65f1df53cbe16a82a89e5b18041e784549e571ab431887ed0fde1f2a794c7dd0fbe1e9a793c67b06de0cb215dc2d705510a9e11482bb054d3c9603d847b075610fa791c2ef1e431cc478fc7e70e8d3c761b086a69e371f143874f198b5e16dc335422b845608b43354f1780be11ec1fa4f1588fa10fa789c05901b205a421480729e23121405b4f0f81aa07240ad820c9e1b035402c8169084601ca10acf031e09083e10a809f041d3c2e2ab847709553c261f284931e0f1dfc3f387948abf157c3534f05968e145c5a5453d8d761a9a208c47500be10441d183f68a7314f405985389e0707342ab84770a7d3c0623a841b07e93bfe1b486a69dfb198477dc3630d4d3be616c82aa9def1a442c18ef58fb63bce3f587ae9de31984777c6050d4d3bb634886af1dd71f64774c7ef0fd93b9e33986929dcb19d43494ee3896e12e40164ee18d261934186460d8c1a026276fc22f05aa0a1a76ec3df0811) (ReplayFast.packedGroup 6 0xae4177503180ea0114048502f8c162a9a0abc05b0d3e4084039815b02ae06a2810c69f008a011c0d6442d906a0b6c32b865f0b9e40fa038c2db0cae197c2e788350d3a1a6c1ff842d1f6a26e40388b5d17c62fe405f846f0da22cfc21490388da300c47f1806b04e61b8c00586c10efe0f9a038c1d51eea10b47da83ff05b6195c32f85cf106a1b4403890310942408415a89c7938a182c4e3502196b62d8c598902308de3f8a038c0c5017e2cc403890208da340bc06680bf16cd10b61ff82db0cae197c2e781d51eea20d421690470da23f7c81746d1888a407c36880c9018a2ce459b8b47042a17c458a501f88d611bc60e46d18da2412c60e46d1a09a408c39c8fe30da22d1c3c1901ea09b2fac825c5f1154d41263c286d581321b5437f4fe38e621ce436086d10dc61e0c7f1504785b640f432b865f0b9e20d45f18bf9167e11bc062903f088a2fec1ce83e70efe1e0c36086d10dc61ce4035800304e541160ea8f75174e016c1c080b7064211dc13b8bff20871cd40df86c920831be404c503f8d3a1a6c81cc645207140f60ea903b85ae3e5a81cd02d17f940de04c86f50df21b0436486e30f023f8e7f1806a885b0b6c32b865f0b9e20d434e869b085219142168aa8a06b1f5c3c05033857a0aaa216c62f085a30c2818c3ff085240be32b865f0b9e1a7434d8645205640bc81187350d921be4554862f183e2ec4617846f037e0262817d02d17d940ae815902d8c5e2aa2815cbed183e408c23787390da21e0c1f383eb073a1314613902988fa150a813c273204b085c1574f7b9ef62f22810c0c92042408c7bd8bbaa047087c1395021819a032404a87390da21e0c8108f7b178540861ff83e7072e10a45e38f0d182d407e1ce83e6a03b169c1ce83eca03713ac1fd50198be2145c21d5017873a133c1f650158b4e0f9a809c027055d13b62768542a0230364807c55b042540262aa853e9ea3155410942db85b63d447dbc1b11f7127264e3861513913d4641a90091ea20b6c7bb82db05120cdc147837907020e0c0ec81d51f6e40345ab8b5316b23f44598500d856a02fc7b34fb788d611c42378fb720173c9461050099ea23ed44dc8fcca00f1c34095500581b603947cf8ba6a0072eb47928baea003019c000812a85e30bc404c4fed9fda11945a44fff80fe0bac7fec6ef1ff71fa43a44f5185123d427fccff501313fc67f880989fef1f5c3864ad595ae185456a4ff58e1a3fce3eb86f89fe31bec7f7cf1b02553fb67ef8b49013218bc178c6fd05e23fae368874e9fd30a345da4fe79fca2ecc0e18b869fcb06ec0df8b9a9fc700141f34fe1851a2d327efc0cd018a2d227eec3c30b253d4616d8f511ed13f667ec82b31fb72e9c0dd8b8e9fb32e2c0dd8ba29faf01d40cf8f589fab1e3421c4fa38fce1c227a8c69f0d3a0b6c03a8fc7059620d404f81b103b207540e881cb1ea22e2c5d18bb917ba03242388fd31f4605241478b3a9fa701d40c081830122012c5ba4fd1806a030c0a48fcf80ce3f2604c8f619ec21b8a7a8c83505b601d47e38f511f9a086c0e581d103b206c434f869d0596017432f865705663f2419b8379050e0e0c14882eb0b8a1d1c79286c10e7a0a842f88fb69f9303240668fc9178e11145e24fcd852230027e5c7c50e3d3f2623585f1137e0a8439f86c50dee02640648ba10a2e2f227a8c0271f3e00ac00a869f0d3a0b6c03a8fc7059620d434d827b04fa0de43e783810706024405981b103b207540e58181087e0a443208f511f6e17c47e489c90c1e27127e4c2b317bd3d467a88b8e97ab2f5459d840317ad3ede5ec8bc518520acc06484711ecd3d465de8ba717fe2fec06480e508e2145c7d348358d3e1a7441a8fb700ea3d447d782db05963f1e11782ae9f8b16741f64faf9ea22f845f98219106a0ac434f869d1f5e024c0d882cb05ae0e041be8fc386420e0c7de4fc19e420baa7d7cf5117c22fcc10c883505621a7c34e82cb05ae3ebc7ca80c91eee2f327d7c2d71f6e01d4157801d1f5e11747ab80b703b230da7cac0991ece1be41c186c906f21cd419082709ea33edc41a82b1057a300c7a881b103b2072c61b8bcd1eae032404c86f90d921cd47ca8bf31ece3e6e7b8838306420de27cacf51036220d40ec8c371eae072c5e680c901321bd4360874705620bac7bcc3831ee70cdc1bc4f519ea20b6c7b4c33707013d467a881811f5e3da45e6838b1edf05ac1054f699f6e20d41498b4f018a0af46018bf3043e0ac47ca8f6f06f1247648e87309ea33da40a18fb71f362f347ce8bb71ef20c8441a82bd18063dcc36087090e623dc45f98343173e3d447dfc1bb02553dce7b4814305262d3c0628f9b179a1b8c033803302c22e127b4cf7906423edc41a8293169e03147cd8bcd057a300c7d78f6906fa082c16d819f17e62e147b880330e621b043718067028e3dca7b4cf9b1ed13e760ca8f6a9ef33e6c7bc8bcc9f373e747db8835057a300c7dc82db17e6087c0568f9506f20e0c7cd4f959f6e20d415e8c03043e0c847ca8f729f7b0bac79082709f771f9c3984fb987020d241be4fb7906a3ed634f869d059e0b4c03c82d71f613ebe41a869f0d3a026c0508faf059e3ece1698fb184520aba7d7c08910693c267928449088a309460d8c3308c20e5c2008fab186e11f429f85430a8a13147844fad8fce)) (q (ReplayFast.packedGroup 6 0x41561598b58a0a700cc03342ed906a0b6c03882ed17c617c434f869d17e20a541658bcf0566269a81dcbf10a6f06d414c8295167a3f445e742ed971a11ac03c82d705560abc013824d1f3e2f3c5d281bb1eee2eec7e88b3d05322fc2038c1d5207601c20adcbeb0b4e3072038c071106a0b6c0ad853705da2fac30a8530a0a33ff4041504f8fd21bba7b2cf6505dd14c616d86d7106a2fc430785308daf033405f8bed088a2d6a298c2db0a620bbc3a386c10dad406e22286448a630acc14a8bce85db20d416d80710a6e056c1768f250a623c3e61582b3052a2f62176c8350b4e087c60e8f0f20360a8439e873f0d821b143a387331ee20c841bc838305da0bac31780bf207b307c2228b62a037185441a4f0f906a169c34e869b056a2d8c2228645183e18bc570c615155922c61908f708b4b2e945d785a71e4a2eb229bc15b03aa3dd416d88350be214dc5d28bb50b4a0acc14a8ba28b4b07547ba8bb5043e0a8439e873f0d821b143a387331ee20c841bc838305d6031414c8b368a6f20d40ad81d500e20b6c1b585a50a6d1e8e06480cd17763c0c5f645379eea17c429b8bef085a2fa42cf85f10a2a1a7c34e88b104760acc16589be8a6f11ac2ce805b0d3a1a6c0df85170c1e2c6432086450bd614dc5f48475203514de570839d07be10f43c686c50dee1e8c04c853701720324062854517762cf40ab8f0e8daf1cf415145a5906a056c2f8807106d616842d286d705661454458c69d0d36183c58c86410bd2178c58d8b110b063d2477487ac8f5f307c2168c2e8f0f2d8c2168b688daf087c2f882a10e7a1cfc36086c50e8e1ccc7b8832106f20e0c30782ec8b4b01c441a85a70b4216940ad85f108d61a7c34e869b037e145c3078b190c8219142f485e30bd6121c58d8b1115c240f406286d7116226fa36bc2b30b061ebc36b8787081940f610f8f9505663bda0adc1d51eea01c441a82db17c62e9c2d38bf91e4a10b40ad8bfb17fe11ac0df851701321bd437b86f90d821b1436487470f1a1cd481e8271209b0c841bc83830c1e0bca81ec5a717f23c945fd846b14e93fce069815f809a0242038c1d51eea20d416d80711e4a10b40af903d17c62ffc5d38bfb08e2056c0ea842d17fe06fc7f980991ece1be41c186c906f21cd4190827682b7016c05c80c9019a031405f8bbd17fa2cfc0ad8b5c9fe707542168bff0a2e06fc7ba82b11fe6026405c80cd018a02fc5fe8b3f16ba40c420d81569fe71bdc37c86c50d921e3439a827314eb002c21b415f83aa01c42168f75106a0b6c0af85310be23f545d28a7517dd3f5610f9023182b0a8439987e90e7d29d641a82db00e207540af85310be20a7434f869d0cbe195c28b8b15137e171c458c295059514c60ea842d1e4a3dd402d8baf17d630a40df821f08e23e5405c80c9019a031405f8bc5184e2d1c5b2815b82b60dd6022841b00e5057e2168f251eea0ac415982b502be18bc17282e706ea2ebc5f58c29037e408c2388f828a573fcc39a437588d617c445883750a561b2439a9023179e0a545f8452b80ea1be404c81bf0a5606e42988ba317622c2c5d08ac3009a034c103809091632da45f78c2f2046113c3998c190d8a0e647ea415f885a3dd40af846b0be218743e186c90e6a22c48118bee91631a7434d8a750c82176c4588b1494eb2c64458d0230a2e2e920afc2b505660ac42168f251eea2d945d78beb17b230a4811804d08e206fc39987350d8a1b2438d86f9013203340af8c26885b1204276415f80ea3c947ba8baf01a611d404884ed030230a423881bf013205bc06480df178a3f5c5bf407183aa3dd441a82db0d3a1a6c32f86570b9e01c40af842d11620acc8178aa90c821914222904d0be230745ec8a75052e2d1c22784031829413680f8b150c3a1f0c364873520462e9428a8beaa08b2e8c821c295176922c6216815f05b6195c32f85cf03aa3dd441a869d0d3622c45d2821f20461ccc362873f054217c45d784450c8a40b45d848b18d3a057c16d86570cbe173c41a869b11621914554862f17da087c81187330d8a1cfc30582a09163057c458842d05b6195c32f85cf106a1114821904517d6087c81187330d8a1cfc150904b8c162aa2821c69f0d3a0a74165869b0c5a190414b9043208b17c428a8b14a0872fac5a390232073031479148b185b6195c32f85cf134910b60af82db0cae197c2e781d51eea20d47da88b1207210b45ad8b5516ae408c06481b31f0540e622e846508e211bc5b18c1f18420ad429f84a3138d22c603881d5106a40e4458846508e211bc60f8f03184140e67ba80b9019a031405f8b671662055c2ad8f0e91633ed40af82db0cae197c2e788350d3a1a6c4588645138e0ad48168b66916307547ba8f0306ea10b615a89a486eb2d6c5aa8b692086408a0afc2db0cae197c2e781d51eea20d4216903d17c62e9c5fc8b3f08de031481c8b5d00621b44202840317fa2fdc2208bfb06ea0364781815f208a2ffc28b88b086eb2d745d390471779057e0ea8f7500b61a7c0af855b042608341ba8f990359411e0d981850132020481fc6f50fce1bb281cc42d207a2cfc5fc9047080a100c5fe844f17ed10b60ea903b00e20b6c32b865f0b9e07547ba88350d3e1a7434d8be3085a035c0ab902f1552190414b82cb17a2086413987310d821d1c8188b5d017e) (ReplayFast.packedGroup 6 0x2aa6554905516b941ae79285a1172a00c40a48066a0c32fec7928bf8a0bb01e416b82ab055e0ac410b8f94a0af0e0c179504d8b4240f60188080a0770264816c52b1ee13f6e3eb87349fb32e3c5bc8b3f17bf051c0954b61818a02fc5984aa985720ad45e849c98e521f0e3eb86e68daf2d1c7928b448da317c45f546c988d611bc298cbeb1e4a2fa205cc0991fea04c2038c2db106a01c405c853117d62e3436b807b1e4a2fa423786d106f20c843e18bbb03963ddc05a843f00523e7c5d281bb01ca026437c86c90e1a04c44e3c4c5099e150c5f747c388de40ea368c53105b602e45f5883500e23c945f4846f171a0e2c81d8bba8a6f033404c4531817220d416d869d0d36197c32b8531052a19042e38c2b052a14da360c62f186114de79285370bdb40bc55445378b4e308a298c53101720b6c41a869d0d36197c32b85370c82171c5ef869d0d3e30ac2f682cb0d82182460082b3138d1b064e482b3180117b603d82d7055e00ac21f80b31f7114de82f8531017201c441a82990a6e3c945cb8bd9168e086406280350bda1b443e182ef05d618241c182730e621b04371806702922f140e590108f871d1c3a586c10d921cc4373827100ce0c840a4837907162f12368c0c5184e18bc17787470d821cc430a82728bdb0ac415989b917f514de14c80b900e220d416d869d0d36197c32b85cf0a6e1f0c5ec8bd716762d8423785a70da219145ed862f080a2bb47f185e70bda09cc13b8b21165a088c1958ef68da32cec5eb844508822d645ea86d08f8720d403880b90a6e417c16d82190f862d1c0ad901f183a031401a82730e623f8c36084050dc6309c0338149178a072c1c590108f8720d403880b90a6e14c430a8b6100f6086416d86570cbe173c82f869d04e61cc436086e30f862d1401a80670292051c5e18b7d03963ddc1c580a1016a082c109843f033e156c7cdc3a508b52d8606280bf1fbe111459847c3906a11bc39886c10dda1f0c5b0844508822cc45a182b9007a020a5b0c8350d3a1a6c322902d16911f0e39886c10dda1b8c03d80351fc6019c202840302921f0c5e38c171eee0e9405a843e8f8711142208b610d8b0ae40414537972e2e2c59a8b950432031423785a704e63f8c2028403173211045c9453185b601c405c8f9b0f860a7432b837906421a7c34e865f1fb63c942e7853717e20a541658bcf056614c44e2453785b6195c32f883501723e6c1bc832100e21f0c7ed8f250b9e0a7410f8f710e661b1439f82a105660ad481e853705320a540e58b5917ae2cec7ce846f018a3f64826503d8d3a1a6c320906505ca308c2d38b289fb72fac10f8f710e661b1439f8f0f05411f0e41a90570f862fec5f5807905ae0aac1578f7706fa0ac410b8bc503620764064903c8f870de419088350cbe195c03d8f250b9e417405a82d7087e2f8c5fc802908de169c7cf8ad304ee3f6c39a86c90df21f0c04c82e90c394176792807b0cc2195c1be80b303b210fc277802b055e41745f15057972e2e3c03d82d7055e0df401580b3087d3e6e05c80711f36415c5cb8b8f00f641aa82bcf9b017201c416d88350cbe195c82b807b1e4a173c8308be320d70b5c157802b087e0d24834c0b307014186792807b20be0d241c59061016a0b5c21f8bf9177a0e5423785a7019206d4528890d024e419e82483eca0c33c9403d86610cae0e0405981d9087e13bc01582af20bb2fe45ff85a7099e2c0a82bcbfb17d601e416b82ab055e3ddc1588217178a0d2406481b50702076481ecf9508e230a27cdc0b900e20b6c41a838b0a6e2fc45ce8bcb036a30ac064904d1e4a11bc61145a19e4a40f229bc0b900e220d416d85a117d62e345dd8f250a6e11bc5f445a185320bb414a80b900e220d47cd82b317162f648308f25036a2f5c237904c85db03240628b388173415c06480c501720e2c82e40b9a0ae0bb405c821f106a17c4235869d0d360de4190834f1ee21ccc39a86c50d921cfc3e182a105660b8c1738ad915ae187433786410bc6168477b8acea0af20d405c85f120ae0bb4235904d036206d40dd8f9b05660ad48309067052a2e8c7ce8b58a0cf2dac7ce8bb4a0cb2b4c3078ad4a0c32f2c14a8bb89f37087c150873d0e7e1b0436287470e663e6c175505f86ae0d341bc504d81321bd437c86c10d921d1c39a9023209a3dc2802cf450d2102e682b883508d6417c4dc80b9177a401459f8299180140160da8fd120c102e641a807108d60bb482b905f017241944dc900503963ddc1c580a1016a0de4190834d041606048338f9d16ba0ae483050679fb62e9c04c86f70df21b14364871b0e1a05c40988517098a150c5ff40b9937202e406480cd018a02fc5de8bfd167e2d740e5838b00b2059c0228073093e084a832c9b920ce06d47ed90651779419e7ca821920c341845e850659372074477680f116f23dac0c0838b1f3a0de45ae8321007201fc37686ef0d821b14398874904ee418e30782eea0bf1a7c34e905f0596418614a8c00a0bf3ed403a82b120ae0bb441a846b05ae0abc7bb8027042e3e7c82c8f950192031482ecb3920b70a645e55059836a06ec5d0505785da20d4235807120ae2e3c03c82d705560abc7bb82b1004e085c5c48f9f01922e1c0d98f94a0af17c410f8b9d05320a5459a8b8b018a0acc7ea82a10c1e1cfc7fdcffb05dd))) (q (q (ReplayFast.packedGroup 6 0x26283fc0c301762eec83f8b5aa14f01e416a4fa1828e3e82852c9c903dd428e05d807f00d242863e186f0a13b03940954841908202627fdc6fd0de60264231846908da41345e24fe9889e30ba0bdc69f00ee05ec77680f1035e01f47ba8b5116de3e860a58b889ec31e943794f238fba1dc236ac6d50f350b5611782d5055d2bee3d286ce90ef101404c8f6100d121d67d081f290831f1437d47dd8fbe1f7239ec6fd01311b7e5d48f7517210a8636f8f23108221d47ba887717221cf45df81b515f602c405981d3181a0a845fa82af005608a421f8bd3181211a47e88fc79f8e2d02150c0c905423044313862b0c5a16747b28fd508da2f942e08c06854311c41504afb9eea21dc5c8873d177e06d4420869f02fe05ec00d802901e206bc7f48bf51ff62bec60882a108ba11ac21f8c088543032404c86f70fd2303c39f82910542087c5f24afb977e2e4432b869b0cc2427423c84850906302c6068561180e13bc2a584cf15f5427634d869d016e189c31580d30bb619227fdcbf5019202d484e82dd17ca3f5410f859d0542188c39f862d1ff5427617090978522303a7f4c08f210d3f1e14c8c0e8e7b210443b8f751722071c0bf817b1f3a009c01480f103022d7c5bd80bf007201fc37786ed0fd21f9c37b87490e7a3f1c15780b505b210fc1778c11181218bc2358c0b01323c0c0e18c0c9f8f2fd4150821f04362f941448bd29f2f1a7c34d83830726071c0bf817b1f3a03c40c08b5f16f602fc01c8ffe9e3f0abc5fa48779eea210434f869b0d3a21dc4d38a670726071c0bf817b1f3a009c10382cf05a60abc14a80b50a7e2a3c54c8525186921de420869f0cc6195c34e89a716aa0d1413f8f9690eb3c8c5d4887716aa1b7c4d3869f0d3a21d45d38fe905962e94149821f166e0a84062873d1e3e0baa43ac69b0d3e3c8c5d48a67072621d416c8fc690ef21d40588f2317521b7c3318657064209fc5d2834510ee0b645db8fc7174206dc1c280c91ece1aac2378bb3085a2eb27e3cbb70d361a743558bb31e062ec43228c158c5e2ab243bcba7043e30547b848759e462ea436f869f0d363f1c5d2887710ea0e4c1a490969f8f21047e38fe98d3e1a744d38fe9059521d636f884104da21dc1a4835710e9210634f869d00f201d41678840a12f07240e681fd170e2ecc1938a3d0a4a2912821cbb70d562eca43acf2317521b7c34f869d134e21d450a8327170e04ec01382af20860b2a43bcba51e462ea436f869f0d3a427484b8ba1134e21dc533836f142a427c39a834d0fae1d041518ba7055e08a416980d1011e082a84fcf7104e240945d3509d9e46427484b81c9174142765d28ba90cc6195c5c3834521330c9c50a50979e462ea483ac38514cd3c8e36f907300e241d484b8ba521320de41be8763064202cc0e5859d0c4e2e8413b862d01923c8a84cc6df20ea425c03883832131426e39a8270a13341cc7dc8f77016606c40ec8ba120d62ecc0648f25175e11a47b3509785ea3ed403a90730d3e1a747cbcfc705120b2a5aac36f14291b7e7cb8b550562421c34f869b0dbe299c1a4835906a20e4c50a8aaf13b6071c17c8f9d1552420611d9080a1173d1418646df9eea198c32b869b0d3a0b94556908b06de28541a28291050609fc36f508b85c60ac48438f7517222fd484982b3056a2f945e98b5f043e0a4c83b82a516822dec3a09079028e41ee3eb86e700cd2d567cb8ba910ee0ac434f869b20f6028405880b521162e8c15982b9174e2d5415682d9002a2edc04886ab176614fc84b8aad05ca299c1038392a12f1a6c34e84a30c89422e7cb907b10ee0ac41448293166e03148458ba5016a2ea45d382e1043e0a943a0873f0fae1fa439a87491ee2408c1b7859d20fb0bcc3168622a0f721dc15882ab20f62e9a82fc62d0c493e5e15889b920e641d45d3905f1eee3e5c83e88f117422e1c0a48b36a12b19e429386b0a1270a24848c2b317a5423e2d08c08a11b30242358c10a10f01dc843508b84520ab2844c1d10701421e15682ab004e42160588eeca107085c156507ba08641ea840c30d0eb61dd43f28ee4a0ff071c7ce507d852641ee1598ba29eeb073c7ba507780ee41da83cc077006200cc5af8b7b20ef03c40cc817ca0eb41cc0e88fb8a0e70b7c0384fd781a23f5a5a8c149028e2dcc7ce8b50a0e30b7c23c86370c4d3c165d385f1175d27067828b36937b270429689bca0d7197c32b862b0c4e176c2e5437588f202da17ac69b0d3a0dd403882df1eee3e5c7dc80b30362076431586270c5a176c324848720e20a3c14185c105da0de41c182f50e961f5c37382ed20d62f245e1846d1ec941ae7b28c3508da11a45a2906b183941c632f865717762fbc2e580c91e4a3d942348beaa0df11b423485309f2f07547cb506d819e40c27dbc0f11f3d3d6604f80a51eb10dd682f83749f2b03245ab4375a0da01647db807105be3ddc13689b90cbe195c7dc8f950532027c05980bf019a03243158b57178e0dd42e54b7596ea05145c5506d9f6e01c416f8f7713720bb47ca434b87020d2c1be4f9585be09b432f86571f7202cc0ec862b0c4e18b42ed85cb07aa3e547b2906108d22ffa7cac2df043e3e5422e862b0c4e16743168f2320453ede03882df1f6d416682c8b8703662e227f7cfef0df61cdc04c861b04f1415604c8fa90e7d) (ReplayFast.packedGroup 6 0x1b9c37e806700da026401b84891fd230623b3cba31766149c09680db01ba2dc4028831d02ca0472364c1490186089c0d880b1014a41fc37186e70fce1f5c38487290e9607d40f7832905d60ac415982ab174d0ca60c081d9036203940c18185025a149c5b48b8305d60ac47ac432383620c8c7fd8323044e0a1c0a481b1174a2f9484e870d0fae1d9c1b9432383ba047c11381db0a420a1c0a480c3200e2e945f28329064643445ad90d50302060c5bb8f5921b60ac45bb81b10d3e1a6c34e839305960c744e6830f0eb61dd43fa8f670d921ab286dc2b1057a2f3c01a82eb00ce1f0c3a550d5844e2e940a480c3036242ea869c2b105d543461138ba50292030c0d890cf830a42ee07290bb02dd401e0ee869f0d36401c1c990cea00f0c9c78f80c30362027c052903d21a2302c869802f006200dc5af8c0501220ac42248c0908be3d9a143c149018606c41c1828706420de48038327207a3c7c8688c0b21a600c401b8b5f180a1124604845f1f9201b2869c227175203940a480c3036202cc05580a500d21b8c3f386bf0e1200340968395098a10fc6048399073a3014603841307e9434681e8227175203940ee811f03b6052406181b10166029486880690dc61f9c35f8709001a04b41ca84c5087e14e4604854521a54346018803721a22d7a869c2271752030c0d880690dc61b9c3f387d70d7e1ca400681f10732436c6024f1f8162029410b821f1e3d40f60ee811f044e076c86a8c0b207a30142018c0709c6434a86ac40521aa43662718c06a07b089c5d480e503ba047c0ed8149018606c486c812d0e121f9c37690db089e40f45af50db830a113c5af50d9898a434e2a88538a19f089c1908379064e2ea407281dd023e076c0a480c30362060486981f10e521f5c373870d219e04b4262853921aa435e2a88c0aa1ab0ffc05980ab080a101c6038c0507460fd2869c69f03ba089c0d5832106f20c9c5d480e5023e076c0a481b10a8a14e4262812d0e121f9c37190cf09c6301c2018405180a113c60550d1889e3012867c149018601b285dc71d0e361f5c3f4870d0e4e04b40f890b9898a151429c500787060a1c190837906de2f92143c1490186089c0d88287174a427438787c50df6401c04c507f806a019a803d06f17de07641c28be49ff705240618f5c9f43167431542878292030c0d88f5c844f074c7fd822720fe2fba113c0b301620a1c86290a7044e42e40e381b11f422ef4061814901321be485d87d70002401a85dd0b9038e429c5de814901863e3a7d0d0b9038e3dd40d880a5219e42ec7d08149216a2dcc01880f1013205f437a81810fce1bb415a807ea177433c11390b9036242ec0008ff0a19f071c03082eca177071c03082ed217542d65ab907716e50a1e11390b9038e074c0e881b1181a2f24061828701321bd437c87e70fae1c94386838521690a1e85381d317fe42e40e38bc9029202cc05290cf18523c9421f8c2100520e94230817d183230bc0c08037080611145b482b52145089e85c8ffb038e074c0d880b3016202ac0528321044e2fbc5e490a7018605245ff828917ba00d410d8fd100ce1b8c3f3877f0d7e433c6148f25087e30840158395074a0a1c0068c190b3a04a420183e8a19f02cc058846708d6308461b90cd8b8218aa113c22720fd432e1c28f66a0ff3fec864906f2172071c5dd814920fe42ea864c03100662d6c83b8b76844f02cc0588227218b11c42368f570c5617048128c22844f089c3c087d70df2071c0d8806117ab0bb404c4bd1870a0bca113d0b9044e2f4414480b3014a01845ec8f25087e2f5c1ca83a5099e2f541f24fc5816602c405580a518123c9421f8c0700560e542678fc5050d2f4685c81c703623f441488bca844f429c85c816d0542071c0d882270be22ef41448fd117a1089e19090b9218a089c2ce9017218e17041448bd6a18f0a245f04227816602c405582870c56089c5f050c5a172071c0d880b301624314315859d202e17047e88bc2a18b3f445e650b188060f9a812c0b3016216d43154ffb838e074c7ba81b121623fec5c48b9b018642dc04c86f90fae1cd405880a51ee209c48128b8e9ff7071c03082ed2162071c0e98f75036202947ae8fa102922dcc5e480f102fa060486187390f4a3fea861c0b1014a3dc413890c1a04a2ef27aed0010f4a1ce4138800700063d72800c6eb0e22400285fc4711ead14ae2958276a17b2f147928bc2a16b06c40528149025607bc06d90b4a16342c485ccf7503a62e6c85b81c71712030c0d880a501321bd43f386ed21722d4c01890bd1f422dbc078817d0302020285ecf7521722d4c01881d3173642dc0e38b89018642ee0d88fce9f1f3e3c37a50b99eea074c5cd90b7038e2e2406181b101321bd43f386e320ee2dbc019814b00cd42de234846d172e3c945ca50b1838e07441939079177e030c0a480670dc61b943f387e90dea1c2437790b0a16b06040be50b183a2071c5df81490186074c60681b121622dec06e812d099e301c7928c09216711a404c50b183a2071c5df80c303a630340d880a501e205f40c0809908d2118c236904d181142be07281bb064e05bc84e8ff70e393ea600680991f521b0a3a2c6fd053e1e943a24fb180f23ec2856cb7917fe03bc02d81d709ce04f23bdc7d70ef542ae11482cea1531dac3c2503fa07e)) (q (ReplayFast.packedGroup 6 0x30a4792843f18420e541d285a70a7342c460c4287836202cc05880ab014a0abc0158217045210fc5ee8c29006a11ac3a680990b3a169c37a8c210fce14e20c3c0c500da07540c382870c2e07543558f1e8c2f11c40d880990dea1f9c3a381d50e9a1aac05880a517ea0aac1589062830f1a6c34f806d03aa07241c98471044e06c40c38ba517522e8410f838517a514e63718f84830f11c406281b101321be43eb87350f021bdc3f4878d0e361bd43f386ed00da07240ea80b3014a061c792843f072a14e41d28487088a185c3bb86c916c60614826477797ce2d6c01b818501011b262d390228c2f2eec5e18bc10b4e42c229cc0a5016601b40ea81c908e206c404c86f70fd21c6c3c68187087e0e5479286f90fae1e0429c8bbb178e2f0c20290148a7301b40e481d508e206c404c86f70fd21c6c3c681871e4a1bd43f387950d56302c603854b080a124a0c3c471036214e43558c090a2e17c40c3460d8be22a3a29ccbc50be2145c547406d864601b40d880b1014a2e345cd8539216e18345c782af00561b245cf8617016602ac2ce85a7172a2e7420e83f68d9301b41918b9b016602c45c690b70a7206c4364474d9f0609ca306c06d06462e6c85b8b8d0a7206c405980b10c1a2e7c364c62b0b3a185e13987390f4a2fc2306c06d171a0c8c5cd90b7044e2e1c0d880b10c1a2e5c28b85f10d562e447bb8b890186026437b87e90e361e340c3c43d0012061c0b8460d81660294792843f172a0e541d285a7172600dc20183e70efe1f9c3bb83ba864701b40eb81d9172207345c4838500da075c5c6853903b2073419182730a722e2406181b10d3e1a6c1c98a6720e22e7c30b8bd28a7302c40528217043e0abc5c7432380da075c0ec81cd1712030c0d880b301621a7c34d87390e621e943f386fd0e8e0e4c1798a670c5a18343138b9e83fb1aac60141fb83621ce43d287110262149c2968a5f03fa28e20afc46b08de42f2036c06d06461b240af8327023e198c32b836b068a03140fd8a0b064e1d341b5869f0d3607341c98a5f0a722892505ca0d141628520fdc3270e9a07ec5aa4bd5816602c431586270b3a18b456ed00704ed1d3611380b3016202943a6909f0e621f9c3a386ab176e189c31680c505e5057e5ea806d177e0c8c78f80b11eb22b74364815f201a30440629070a01b3c7c0d8847117a7031404c86f50df21f9c3eb87470e6a0bcc139862d0c121674832415f9e3e06c404f80b1014a07dc0629071182211c47b382b105562fd480682b316be057c5e95071816602c431586270b3a18b413990079e420bca5eac0b100da1b241918f77016602c405280c517aa2f3431586270b3a18b4179874b0fae1cd4139902321813fa61578bbc97ab181c03846c980da089c05886c91eb22f545d48f7717413d660e681d9177d2f56058811f00da1b2456e83830646198c32b8bd5068a3c7c0d880b3016202ac7ac8c0b018e118c04c86f50dee1be43f387e90fae1b8c3c6873504e616743158c110b4e301c7928c090a2e10dc1ca80051f0b0fdc1ff806a9eb32efc78f83831f0a09cc39c87a50f063fa460484691eb13fa605980a51e4a10fc6038395099e11b41f64f85816602c4330859d0c5630442d38c0f180e10440b5855b0d32083c1ae8f618232130a7acc1b117e31bf406280988fab1fac3ea865497ab0c8c03680b11eee0de41908b5581ca2d545e284690362018486187390f4a1bf45ea4b55836202cc05880a51e4a10fc5e1802b099e0abc0988f8d17792b766068f7717911b26191806d023e089c331865706d60c9c1a28a0d16aa1b243a68539018a282e0d880b30162282c13b87390f4a1bf404c84330c3230a461b8f2520d5282e05980b10b3a18543158c368ecf01fc39bcf610e7114e619381cd01ca06c45058bc30ece2f1c2a88539098a04c438787c50e6e430a3b3c1cd0362031c2308766941707340d88f2509c62f1429c84330aa22f1c063876781321be43eb873521851d365d981cd17411b261938a0d023e089c05980b10cae198429086c90d5614b45db8a0b0c5613bc2d98bb48d9b1f5c84d46c986d6047c113852103b607ee50680e5036214bc292852d0172283c50581fb09f223740328a08864701b408f82270162198c32b8661174a2eec7bb81cd068a2f945f783230652145c5f58f2517d213bc267836f14150ca61b78a0c864701b45dd81cd17de41bc05881b1016602941918bf30c4e18b41948be305560ac406282f0865301b45dd81cd17de047c1138ba50cae19841948a5f0a2e14b45f58f8514b90ca6058806d177602cc1918bf30c4e18b40e68bef20de07dc0d8809f014a031417882b1056a0acc5ad815f179d0c8e0368bbb039a2fbc0588f77050f1aac5f2406d86460764143806d016602c4038862b0c4e2fc45f781dd023e195c34d866120e216cc2ec8bed0ac22fa4277854b099e101456e406d8292030c03687290e561f5c3e286e70e6a1bec3a68067029200c4001802f018606c405980b106520bcc04c8273030218b430886270d9901b60a480c3036207bc0c0806d0e121c3c3f387c50dc61d1c37d873700ce00bc0018031065306c4059809f0162029417582f3013209cc158862d0c2202443138b6c80db06c4061814903de06040fa86c903b2089c3b380e5030a0ca4096874b0e9e149c3eb87a516d2) (q (ReplayFast.packedGroup 6 0x20ba7e9cbfb06d61a7c34d869d01b2034c5e283931f8b2d9416786c9856a1b227d5c07b1eb53d6634f869d00f20aac15780b704523d627c5c3e500d213140a1813c9f0b18b41794f7980f610fc253801f016d3dce15982f49ec73e2c04c4f5b894e02da7acc0d305a53d5e03c82d9055e00ac23f843e9e3f16743a645c197f6309c03c82d9018e1702782c4790cbe195c03c82d505b2189c31586370b951706157840504522f6404c80350b8101b6062806c985730dc2678b9e98472fd40fec1fd17fd2f2e5b48445185d2f065ff8b5d17fa145c2228bfa96b32e7c072817496ab2e5c0c3822688773c9460485f10875248637f80988eef2e6c28b8b968d5302642e0c6f50fce1b8c0354539880a051c034443d828e04b2191c14902590a8e1508f05176d0a365b28b6d0a2e089e2f8843c844b00dc201806a83ab1e5424a41b1830a25220c3c009001605d421a82a480db01b40d880b30162029434d869d03aa18ac31390250b3a17043168649090e061c0e481cd044a026437c87d70f02089c61a8b9d202e133c61583ed072a10fa113c22700da429c0d880990dee1fa438d8bad18422fe45ca80e502ea3d9428b82b50b423072112cc2308da30d20c3c1d500da40940c38bca83ab061c113806d214e06c416d81d5044a01b485382db030e06c434f869b06460a8c04c828d0df22ef41c987d714ce1e042f88538854711ac151428d839a061c03690a7044a0c8c0d880990dea1f9c3a386ab17fe0a241468bdc864701b485381b1179a300c0e68c371eae026437a87e70e8e431c146c2b305d508960c38227036202cc0528225176e2f340e481cd173e30dc0728f5701321bdc37c87e90fae1c6c3c081750a2e30b4792843f184a0e541d284cf07ca100c60d4225844e01b40c382db214e0a340d88225064617c415180990df21f5c3c08539854602cc05286ab0c2a14e40e68bc51e4a10fc5e18395074a0f9c2018bc08a7302cc0528c291e4a10fc6108395074a14e2151c15f08e20a8a2f4c51b02dd0896150822506472ef40e686ab17fd08960d886a90d560c8c112873f0fd21bdc04c815f054711bc0e68616844b1a6c34e82a50546089410d82e5155a19042f485e3155e3bdc55043238a2a2a3a146d0a7036207567ac8bbf175230445fa8c0d03920a1c5c8809901ca1bdc3f4878d203206c414380990df21f5c3c08c091f8a3c941908c07099e02e20c3c06d016602c40c3862705b607541c2909683ab061c03680b30162189c16d869b0d3e07741c981d5051a429c0d8869d0eee0c8c3648a5f14ce0b3c7b38f5f086630cc2228c2c864706c4191477783623044191c6131ecd0a361728a67016602c4313806d214e182c60182b3218d075634d869f03ba01b405980b1030e189c16d839303aa29a4853838521262fd20eac06d214e02cc05881870c4e0b6c34d869f03ba0e4c113869d14d20e140ea8ba900fa06140d582cf124107561c28c1103aa1194235846f211d07560d88f64830f077403690a70d3e1a6c34e8323030e0b6c320839303aa0a3416546e7a03e30942338c2c83ab01b485386e7028605240a5877716aa1b2415981d496ab42b45c74777981a075c5c846e78c5a089c03690a70dce1ddc5aa81d700622d6415a86c917522e4481e818521452d6611381d700da429c0d88ba7219e2e3a373c03500ce1b9c3eb874b05de2f441598bf496ab01b411381b1013e1ddc0eb8b5517162e8c5ac8fd321752d56146806c8eef0a345ee42f18dea02620eac06d0eee075c1448bdc830f0bc40ea82b50d361a7403690250c9202cc058862b0b8218b40d88c23030e2dac233844518551dde0a4828917150756036902503a90bc634d869d00da4094324869f214e2d541678445064618b43bb81d905e11dde03680b3016218ac2e081b1184230a42338f6485e31a6c34e806d204a192434f90a716aa0b3c222862d03ba06c41c98777070a0bc452f8a67086630aa5aac1dd0d3e1a6c17a83930d921dde0369025181d1b261c2899a864701b405980b1218a18b403690a703620c8c14480991eca1bd43f3874717a242445fa432380da06c47b98383141602620ead0a71801061e04c86f50fce1d1c5e882f31ef2303a036c1b1016602c4191806d03aa07240c386270c5a1b245dd8be517de41bc0618b548d9302c40c3806d03920c8c05286c90eee2f24061838520e2085c10f82af17fd2fc615782170e992f4e10f874c972711a423690028eef02cc05881870c56167403681c903621ddc5b180c50e9a11a423690bc96c702c40528217043e3fa23bbc0c30d9202cc05881870c4e18b40d8877716ab02641c28a0b9ec60bca3bbc0b1014a11a4236838520e2085c10f82af20c11b2605980b1030e18ac2ce806d0392075419181b1177e3c7c60680c30e9a0a1e234846d18123c946034187818a01b40e481d50646089c0d880b30162029434f869b030e2fcc5db8bcd182230dc7ab80990df21f5c39a828718060abc0158217087e30b428b827106420ca41c98a5e850f089c5db81b11eae026437b87e90e7e1c6c059809f014a087c14f82b11eb605bc0b980090002145c6168f25087e30941d2904718362db420184451f5630ca0c3c0c50646061c5f7828708d611bc30bd00b18510a1e1438bff043e06c405980a501321bdc37c87e90fae1cfc3c082a50be2) (ReplayFast.packedGroup 6 0x40347c8d0330c4d3c2603d847d087e0e941ca8029003e01b429f855100da2fb460b821f006e100c03586e30fce1afc398800d1ee2037c072832117022e640ac813a836301ec289847d087e0e94036853f02da1a7c60d8f091f2230cc2018f03093e2f340d581b0a0c7144c03685e908fa14fc2a28543098a01ec21f83a5072a3c9416a81bd01321bd437c87e70fae1bb43ca878120c6304c01b909f0b420ad4041509f880e124a831cbd707ca100c2a88c168bd3144c03685e908ba150c7bd906309c6307284dc2dd2199418e28985e91ef6117c219806d08ba150c271836b0d3e1a6c60f8f0317860e4c83a4f7b80da117429f846708c23dea2f4c51300da17a428a909f18392f2e3d78b98905f06f45e545e9837a026437c87d70f021bdc3f4851300da145441785430a7e131482885e907c941462028f7b8aa2309a2f4c71b001217a2417c1bd013220bc28a86f50fce1e542898477184e3c3e202862f09292f4e0ad8bd2905f0b54289869b0d3a3c3c7bd8c2d090a0b74313882f206718ac2da86489ef70b540de80990df21f5c3c086f70fd21cfc38d851300da061c82880b505ba150c29f84c507ca10147bd4f0f85aa06f404c86f70fd21cfc8198beb043e3c3c14f503385aa06f404c86f90fae1e0437b87e90e7e1c6c37a87e70f2a1d1c14e836b0a2601b40c38bd717ce40cc2a1853f05c213141f6859d0c4618b42a8855517a22f1a828c2d5037a026437c87d70f021bdc3f4873f0e361bd43f387950a26061c5eb903380da2f9c2a1853f098a0fb42ce862b1ef715446194be788ee12146194bd7880a0f9485c849285ab06f42899033086201ec792847d087e00ac1d282d512b63d5c15682b117ae3d546098465006e168482890b097af3c94237846118363e4411280372142020a4adc07b08fa10fc1d2806d0a7e10c41b5816d0d3e1a6c8308bf708c2100c5fe84451e06127c5ae81ab177a0e4c0c2838512b50b56036847d0a86131403d843f074a0e5400f8f251ef60b547ab80990dea1be43f387d70dc61e041128be717ae2fa25f3c3e507da100c2d38be69ef711f403d843f072a10c483090491ef540ce289806d1f4240cc84f86e6a06740cc0de851300da026437a86f90fce1f5c3ca878120c6429c5fd909b213e2fe284dd0a7073a3dec23b8bfd0c5e101424c90b907c93dee03685430a7e13141f284051ef5418e81981bd0a2601b484c90632176145460e842d0902426c5cb50bb80da427c5f44bd780f21be43eb87350dea1f9c3a386e300da42c415882ad004e085c114827117ae0c84193907f172a050c09d50b185d60bbc1c2862f17863c0c60f506380f206f404c86f90fae1cd43c086f50fce1b8c03683d521622fac0ad827304ee085c005800306420c9c15783ed00ce2e5c05684c520c542c604c86f90fae1e04036839d17e2428c05a85430a7e13141f28405215b15445f650a380f21bdc3f486c30dea1f9c37182af042e08a45e78035001a01ac06f840316ee13045f34bf1873a01e404c86f90fae1e0403685a707da13142a180b517e1427e240909d89c6150a84cc1bd01321be43eb878100da2fec5f1909917f210b4240909b171d4266036839d0b4e0fb480384c517fa11dc2a150338a263e841b5806d0cc6195c6018c2d00f20b545f990330dce10cc216834521322e7a819cc0300f20b545f981bd00da026437a86f90fce1f5c3718781206630942168481173e426e2a180e5064e424e26280b8a06701b41ce9033080a30cc23b90918aa214fa819c07900da0f9403584c5006200d42a18b6d17c202d48194fa1890a3e8485382dd211f18ac2da8c009f4301b424285431f42138c813503d864e3d72813cfc3183a2fe422f8f05183d3f0e1ea846708c22fec7828c269f4301b424281bd01321be43eb87810e6a3f0c8138bf920160b647d05027890a150c26281bd085a3d645f18bcb171d3d6634d869d05b2189c31585b31eb21922805cbe917f201e416c90269f8701b42428543098a14fc2e0839d07da0f942ce84050c560b647bdc55117f917061ea8bfb1e0a17025e5c0e50d530c9c05c45138d52144c8058f2518423f0c5e58c19181a40f47f281b31ef540f661b903d08de087c81bc5a70e9930665e581bd18312f2e05d80c71795306661b8c191e4a308423780990dea1f9c376903720ca30bc222902516d1419634d869d090e18bc3228ae0a0c7050c0a04fc38d52144c61b900b1e4a3084237807b17fe0b545f785a7018a3f0c60681bd18323c9481b8c2098333c946108403080a30642208c2ea09b173c2d38aa6a07b0b6c5f74fc380da01e416a82d713722fbc157838106fa0ac410b8fc2a04b0ad480f4c11880a30443048494982310141f58523092520d641a8c10844b30941128c1aa03f00c404150198d5630b280ac15d201d1aa60368513201601ec792847f1eae10fc6108bff072a0e9460c803708061aa4617844516d202ec80682dd17de0ad410f829f00d61f0c3a0500d80f611fc21f801f1f573eac31346a9818e118480682df181a06f4354500d88c2031c313862b0c5a167424a8f072005402e28985151851401e22f839d200710141f34fe99ee21cc47f18fd38fce16743a38f850c4920be03684791eb23f4c41780b700ba017c835482f8d3e1a744174f5980f20abc00e8f58905f01d45b282cf056a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3439f871b01d60d0c0d885d78c1a1aac298cf55030e300a276c65f0cae1dfc61240eb8686121c03680eb05be0e0419b83eb00da0b7c1c08321090a120c5f48c21037e417404c902d17f103ae1a18487036203ac8538785090a11fc2419063183a41945fc40eb868601b42eb80eb037a06ec8318c0701db13b45c840eb890e0d0c30381b10d361a7404c86f70fd21c6c2988649151e05d400380ed01d63ebc546856d0cee16ac3ea87b69f5f16cc78f8be89e0f01b416c8f590c56167480545318686026437b87e90f1a1c6c2eb81b10c4605d400480071e3e10dc29845d7836202a405a84850906418c5f48c0701321bd437c87e70fae1d1c39a85d70b3a18943168f6505e60ac419482ab06423dc45fc45d797d2408c8054343890e06c432f86570d361a741ea85d70c8a0d0c16d8faf0eff173c84f45d98c162c521a1c4870d361a742eb8645068610140d8806d1fd206f483188350a8614fc317909f098a151478345d78686101424381b10d361a74303877f06d60b7c313862b0c9217642eb837b15c51dfe24383430f0a01b47f481bd20c6150c29f84c50a8a1dfa1a1c48703621a6c34e8fbd214e0d0c16d86451fd206f4831883517ea11f43178fe5981217c458c4f698c162a421a1cfbd016a01b42428f6920c60d0c7f24f699f7a02d40368f6920053ef61ea84870362197c32b869b0d3a3ef432285cf1fd206f441a909f8c5e2c6430a8b169fd310147e9c0990dee1fa438d86f50fce1b8c0d8909e9f7b02d4202806d090a3f4c0df906317de0df41c0838306423ef47f48bfe9f7b02d405482af0556085c1588fbc9fa7121405a806d20060e0419090d517de02648168fd2a1ab435403680b520060e04190847f01321be43eb873521ae3dc45f550d781321be43eb87810dea1f9c3ca840503620e7480383e50b3a1314312862d2172126286acfd32005417e2ce905e9fa702d4054840500da0df41c18fd3219f0aac1588f669fa72f8c04c8add1fa61bd2866c5eb14dd400e23f80b5080a026437a90030fce16743ca86250c5a12522f4c5e9218e433486790d18d561832867cc0b08ea301a866d0c7186611d461250c788f2120c60f50c5a1622fea289c0990a261bda860c4e317f118366108bff186e3c943068c28983306c461b8bff1832089c61450bd80ea01ec22b4227873a089a85cc52714f910ee603843b106942c61ce8436a13f05d4000806aa0cb026437b87e90e361cfc3c68186a0c706f40df8c0ca0071be43eb87810dee1fa438d900720060fa4604452b8a560262815c45d00da14fc2a88c1e9f2330bc3558c32830f061c21b4f7988c6117c30b4c1789d604f256ec0990dea1f9c371806b00061d3248ccbef0d562fca289c7e90f1a10da1f4c1bd036200240ba41b1818a06c41f4851300da40ac29f85430aa2138c60f449f85be01b47dc41b1a056127c48c82db0361246624387858d361a747c8449f893e01c40d8475181323fd4096449fa056121c1f481b107d701b434d869d05be0df41c086270c560e0c190862d0c9216742d98add17d106c61f4851300da40ac2a181b121b10fa6289806d205614fc0d883eb07d2127c16d90d6893f144c036853f0d361a7416e86270c5616d42a8864887d30fac81581b10a260fa441a846f02b61e043eb86f9013206cc038878287d30fac289806d205614fc0d8878508ce0fa4201905121ae01ec21f82df074a189c7bc8c1687d340ac1f5878508ce144c0368543098a14fc0d8816d0d3e1a741f482df05b2302c6048bf5088a3c0c5af82cf03562efc24f8185056a24621f4c3d500da197c32b86270c5618b42ce85cb0c6e302c831837d07d20e0c3a8478587d60f54289806d2056150c262853f0362197c32b90d705be0df4313862b070618b42ce85cb0c6e418c1f687518f0a0bcc3b58750a0c70e541ce90ad184d1e0e6058f03177d0fae289806d205614fc2a28543098a06c423084050f06418c41a862f09321e643eb878120ca0faa831c2dd213d1e0e202851300da40ac29f85450a8613140d8877f106a195c1ea865f0b9e4194831477f880a118484f82df05b22fd45f2821f0efe0f941ca839d215a30223bfc77f0f061f9c3d287950e721264139862d0b3a188a1a1c3430701427e23086270c5618b4783c59d1e0d056e23783d500da150c262853f213e0e541ce90ad02b641441f550ad80f610fa84fc46f00da150c262853f07da169c856506388de40bc783c3eb1e0e1262819c795092540ae0d88513090212148158071180d40ae0d88513090a11dc8158071181540ae0d88513090a11f481582db0a2a3022815c513090a11dc34d869d0c8a06c441a9033080a11f4240865f0cae173c81585f1209b17b43078aaca05701b40ad902aa067144c24281b12066429c16d8bf4a067144c24284770d361a7432281b1106a120432f86570b9e41942f64bd78c5e3d923bcc031073a020437886ef0fae1fa43c0879717ad06c606281b08bd311dc2408c1e85ab309c61985f107aa197c32b904d17d906c616a85e903621de2806c69b0d3a121c2328f551f230b747c8477980f6144c23e843f074a3c946098395053a05b434f869d0ef2168460f807d056a3c0c1678bc30356061448b4779806e101c03586e50fd21de41dd41b1a0c6144c03685e908fa0b5434d869d08de11840d88f0905ba) (ReplayFast.packedGroup 6 0x3b624f800581d606c403684ed000a429c04c86f70fd21c6c39f878d01da056c113843b09da2a3c436817502e60fa400380df01ca060414f82b1056a0acc2d0841916aa1aac2f8860d085a3072113c15b01da03ac27680990dee1fa43c686f50fce1bb40d8828d181620d41138c09088a40945af428d82b603b407584ed000a429c04c86f90fae1e0437b87e90f1a1cfc38d81b100da2a3c436817502e6002400380df03020a7c15882b505660fa414684190d56185460c83ed098a150a20ccb8516da2f8402885d6851b06c443680a308ee11cc60c828d0d5602445c2805117c10fa6547869b0d3a19147b48c3282b703b40758005214e06c45fa8bfd02b617a45fc83e91802017420c85b907f50fa660181b1218243420adc15b000a429c0758bfd17ea03b460184ed01321bdc3f4878d036201b434f869b07d20ca452f83931e061aac60c43e9a14e0c8419e8c23171e150c072909282b7001485380eb17fa13b404c86f70fd21e340d88473218903b607584ed000a026437b87e90e7e1c6c07682dd00ba03ac0d8806d10da05d40b9800701be060414f82b1056a0acc0ad84790c5602dc2da80d316d5056e5c08b6717b61e1402880a3012103b616e90a717fa11e4847400581d613b41f480990dea1bdc37c87e70fd21f5c371871b0e7e1cd40ad8005036203ac2768a8f02ea001c14f82b50b4203b4208c6d117e503b607584ed036205d400080db10d601b47b8902300ce0c842ec814302762d62002c15b01d613b404c86f70fd21e340d880051816301c5f28f25181203b42088c05073210da076c0990dee1fa43c68530800b056c1f4800517e642ec7d7400582b603ac27683e9036217040768225015a02d42ce80050bb31854547400581321bd43f386e31eaa3094002806b07fe1dfc1fd45c182b60fa40d88c0320c210c484c90d0844b01e404c86f50fce1d1c295874d0642085c19490d3055903b603c80ec82b703ac27683e901321bdc3f4873f0e361bd43f386e303620f542e0815b0cae197c2e781b1151e21b40ba8173151a001c06f81810c2a0a7c5c2822505620ad40298b6d0baf034c048415b8cae0fa432f83d50b9e03ac27681b102b62f945fa883500f2169c58a874d042e182c1f5c2ad05623d920adc1b101d60fa42e084ed01321be43eb878107d62fcc5f185d702b63eba2ebc0b508e6428c1ce8bea87d706c407583e90cae197c1ea85cf09da026437c87d70e6a1bd43f387470bae01e41f5862d1eca0bcc1588329055a0c8410b827087d7195c32f83d50b9e06c41f581b101d617041ea80990dee1fa43c686f50fce1b8c1128441216230b22ebcc030b4e2a32076c2af01da0aaa2e0c6570cbe0f542e7869b0d3a2fb43228c3307d7169c2ec8b1687d303ac27683e9218e0fac2eb85c117ca087c78f86230c6e303a2e0c0990dee1fa439f871b01d6431c0d8886d02ea05cc0038181053e0ac415a82b30b821e0e04c86f90fae1cd437a87e70e8e3dc478f836f20f9175e07584ed07d6026437c87d70e6a1bd43f3874707d2431c0d88bed1816087c7b88f1f0642188c1948f8487d703ac27683e9218e01b41f58c071eb22fd21f5c3eb01d613b41f490c7036201b4331865701321bd437c87e70fae1d1c39a8f0720c22f8c2eb862d05e62f441c18329177a0d1406c90148baf026437b87e90f1a03ac86381b10c4614c653a8f1e89db06f40d9878320c50fa61f484ed0362026437b87e90e361cfc298886d02ea05cc0038181053e0ac415a82b30b832d6c7f98bce8a631be43eb87350dea1f9c3a384791ee2408c190859d0c4618b431b82f30652303a276c0eb17da302c10f81bd17220acc5ed829518610fa61ea81b107d63c145fa81bd01323f4c37b84030fd22fdc38d878d08820fa421b85c087d703ac5f68bfd181601e416c82af055606f4076c21705622e42075c1b100da198c32b869b0d3a121c075845d08c2119422f8f791eaa40341f580ed0c9213b4076846108be11740d88c1d00f610fc1d28c13080e4332076c46108be3de40d8806d0cc6195c07684ed9e4a10b46048beb068a2e5c1a1c327141903b622f846108ca3d5422e86230362197c32b85cb1522122c2ee8a6e81d703ac03884870d361a7407586450362246407580ed214e06c41a184870d361a743228fbd037a026437b87e90f1a1cfc38d853081db175c243869b0d3a03ac3228343036201b42768c1b037a06ec0769062983703ac243869b0d3a19141a181b1183620d45f28fbd0c5e427c03c859d1eca1d341589082983703ac243869b0d3a19140d8891901d6026437a87e70dc606c41a184870d361a7432284ed00be175c7aa8bf3000a01ac1ff840718360e8c1fa877f898a13ac4178b9e800b026437b87e90f1a06c400284368baf121c34d869d01d619141a181b10efe429c7de81bd0bad3ef641a8c0717ea18bc7928fe48baf026437b87e90f1a1cfc38d90a7090e1a6c34e80eb0c8a0d0c0d88fbd0902175a7decc25123318bc548477f890e1a6c34e80eb0c8a0d0c0d884ed0902418c0d8834301d6121c34d869d0c8a13b479280b501521dfc41a8c090c5e2c647b285f105620aac5fa477f83620d0c07584870d361a7432284ed090202d4054877f055e0aac10b82b1172224627d7c6ab17dd2e4604c86f90fae1cd47b3836f04e11dfe04c86f70fd2)) (q (ReplayFast.packedGroup 6 0x1743c282dd21362eb403b8f6b02fe02dc0788b148953125407585b91eea246407584950b7201dc7ba806d018a05fc07880db14fa150c26284a9171a2ddc5f58147025a1c2438787e70f8a1b8c37d895b013112a6075806d14fa14fc24a85b900ee3dd4062817f003603c4014869b0d3a1e0c3118a7507ee12a42f586488f0703ac0368a7d0a86131424a85b900ee3dd47b580c502fe006c0788b1705b2036c2ce87832046087c39c8f1f0f4a1bac388895b172e0c9c098495b8cc6195c1a2800505421a7c34d845f0866256c21d8f03072529f607584950b7201dc7ba806d018a05fc0788a7d21922e345bb8bef028e41bc7e74a7d81d612542dc80771eea01b47b580c502fe006c0788b1705b200a43c18a7516b22d5453e4b598c461a6c34e83f7083a105c3244b55843e167478f902308d21ce45cd8b830f4a0c9c0a39000962f01b434d869d0c56189c05b8b150c9216cc5f4891914eb2e5453a8b7c962b1a7c58a478396f229d45c745b9800a01b45d68ba5213a00140368bad1eb22e9c10f80c503622ecc5c98782892b03ac036869f092a01dc7b5817f003603c42dc878505ba02dc58ac0d901a606ba2dcc0eb092a3dd448c80c500ee01b40bf80f10b720b642da8a8d97d629f65cb8b7f14eb0c9c0a38f5c9233001403681c1036e06c48048b888b6b0e74233807700da05fc07880db1eea026437a86f70df21f9c3f487d70dc61b0c38687350b6a24644e3cb8d16ee271c21e491980ee01b40bf80f101b63dd410f800d00662dbc1938f708b6b01dc036817f01e23dd45bc84ed171d12560758005175e125416e862b0b6a2ed224ac00500da1a7c33186570d362e9424a85430a7e139c2a884f90aaa2e1c1a28bb107262e841938405070a286a24ac005174a16e416c8ba7043e119c06281b101321d3437a8bb50b3a1f9c31187950c5a18dc5d88405092916e61ea906a81d7001403680a908ba11e424284830b7206c448c8f7502fe03c40758b9516fa00cc0a38fce8a7316e45bc8b8f17fa00cc29c40eb815201b448c817f01e23dd40028485036211e42dc845d01321bd43f386e312b603ac5cb84ed16fd256e2dc8b9909da2e02075c45d000a12140d884790b7202d40754919800a12140d884790b72120c22e80b5175e2ec40758bac90d71c243f3870102091ebe5cf8c0317e607041938f8d0c19185e35586168eff01dc036817f01e2036c7ba8005054211ac2f88be316f22e3c0a3832702561c3c3e286fb0132030c05d8bbd1f3a2d72354c005036201dc036817f01e2036c7ba8c370c1a42fc38787c50df61aa404c472180ee01b40bf80db1eea00140d88b9f18562fcc19380b90d53030c05d86d08547001415145e9816a02a400282a100da11dc5f3847d1762309c0bf85f1004e0abc5fe41d588ba001415085e901321be43eb870d0c1a17c45f58b9703aa2dfa306cb9f170a07545f945e988ba01845f18b8f064e02647fa8fd8812f02d4054806d02fe009c15780f101b63dd400282a10bd211f404b85d983822e7c5cb84118be22e3a04bc0c708ba001415080970bb2026437c87d70e1a10442d38b9f170a07561938bde812f031c22e80b50152025c6168beb03aa2e5c3068b7e8bd33dd432b83d5016a02a4036817f004e0abc07880db080a031c22e80050cc206c427786a90bd2026437a87e70f2a42e424946d1979a3e745b646a9800a06c461b8bff17de2e6c5c1860d843e0c9c0a38fee8bd3101406380050542026437a86f90fce1f5c3ca8781092630442918b9f0d522fca2eccc030b4e2f8a2ebc00520851706267843c8b73001403680c30176031c5e38b671f3a2ec22d0c4cf087a2e02276c033051b051c033428787ca089e7d686e283ab00140368baf17f6404c0bf41b1838207145cd8f75176503ae20280970132167437a86250fce18b40ea4097a092401a002c0c5000a01c424f8005800a06c434f869b012e42fc14680eb151e186461b8f03072610645e640eb800a025c85f80eb211a20d46068f2508de40aa04bc00509da025c02e82dd08ba189c03681b110da3d6a04bc00508ba01b42dc8097050e303484e8c06812f16e427681b100da1a7c33186570d36025c78183930876297c1a28385085a2f0a04bc5a10362089c43585b909da00140368bef1842025c506843b064e2e6c1ab84eb0281025e0d88bef012e01b41908f7106920d3439c8a5f0f4a0e143908bc902e603640c0820a8b4306c4075822709da16e42e0829d0d3e1a742d08445056a0b3c4cf45c1836200142948a890a6629f4234906f10d601b434f869b183a1704506843b064e0e4c103820906a242dc4a688e913a604ec08080ef16fd1706331865709d60d122dcc4ed044e0014236846701d606c42dc8f091ef516e614e869f0d3a30a422282cf16d214c615a899e89db089c002845d01d606c403686630cae302c3c28bed09da307c7928c2708d22f2c3d78327068a2832276c00508ba1e14075846708da309c7848c2e88770ca452f4227800a117407581b10d3e1a6c11390bf051a0fa4237846b0c2e3c0c815839302be3c946048419870a297a1f4c06d212230da146c005217e03ac6198c2f08de11ac8158f25184d089e002806d01da2fd41139061086211a47d08bfe844f11b47e1895b17fd03b622e8f571eb2409a002c00501da01c20adcf250b9d) (q (ReplayFast.packedGroup 6 0x2ce44e0841883ab10440ea84e70822016434f869b07260f945dd80cf008a0e1452f8517093e2fba273c41103aa139a20ac04501aa016432f86570d361a74818820108aa01cc21284150c92172c311453781be05ba27ec69f0d3a0b3c5b48517133e13b61498aa889cf104402c869f0d360e4c1f280cf008a055c24fc4850a7e150c0b9c4fd09f201ca0abc0cf037a127c10f84a90dee1fa438d873f053e0ac48188157030205cc0b780e50eed12a62118bc7185e0324859442388be14da0abc0cf0d3a40c40ab842308a9127e34d8561177a2ffc5fe843f870a145c2a58abc882306f40028b3d16922cfc066845f043e026437b86fb0fd21f1438d873f0ed20a7c15882b505662cc459d8075009a10447eb80d11666024406f818102dd10460de8005167210441c284850a860dcc19384e7166910f605e9046830f145c355818685470c9c072821f141a09e429682a30e71104634d8561000a27045a58b491672152c54443eb800a2d3c1f4c6ab16950f9634e8456868740fc04142a38f4a1c44098428d92660dbc4a341fd843209c20eac69d08ae11540228f0c8363198c32b8345000a2cf459a8b4113820d0a0c3cc370d36158461986ab1512152c5e6417b8b961892075c78d0e7e1c6c28b8186812f0a7c003821f02ea2fac28b8bee805f12143c24005800a00bc038406d8f8a1c1a017c49f000b0014036802f17521b7c03b8f7502fe031401480db01e2025c6048f25087e301c22e847f08e611f441a8c0d03860a3204bc005005e1b7c5d4807700da05fc0788b7b028e3dac0c080c520f2414c37287e90dde025c0da8bbf1f3a02045af4097805e001436f8ba900ee01b40bf80f116f6051c06290530dc61f9c38486f501b60264096845d08d213142a18c0c805f0014036802f012e01740d880eb1e4a01ec218800500da05ec7aa8bad02fe00a421f847d0c2d05ee03d806d03aa05ec0bf80c50052036c078843f08ba11cc23e81fd051b026437a86f90fce1f5c3ca870d1e1e2e642d08c2e83fb2e7c5c28c330066051c43b417b800a01b45c38bb7018a11bc04c86f90fae1e040bd90ad072a0e945d5840307ca1314267854317650756002806d1eea2edc062846f01321bd437c87e70fae1b8c3c0817b215a00a41ca83a5175600dc2018f8a8363017423f82dd1f561e1204bc02f000a01b404b80eb836211f42a184e71231025e0178f2500f600140368097175a2fa40628f7502fe03c453a4097805e03ac03d806d03aa05fc014843f012e11cc23e8f9083ab03ac2188005176e2e942d2846f018a05ec85683a51756100c56e417b88fa175a075cf25000a01b423f8f57215a00a41d28eed17562eb45d28ba7006e100c062806b0dc61f9c37a87310132408c230859d1762188c31b8bb4805f001415080eb005e429c1518f750bb203ac01790a7054601dc036817f01e203147ba817b03aa30745cb8b7f0066051c7c7809908ba42fc84e8c2883ab03ac01790a7054601dc036817f01e203147ba81d501321174373846908d6427461b41d5800a0a8485384110dea1f9c37181d50be213b45bc41d58dea1f9c37184ed170900be0bd80eb000a01b434e802f1eea07540e081b703622e247818f9d08ad0756075817b005e01dc036817f01e203147ba8a8d01d605ec01780771eea0314036817f004e036c07881d503fa0a34234846b08be0fa4619428da10e01dc036817f01e2036c0628f7501321bd437c87e70fae1b8c386860d07d643245c6828d16ed0fae04c86f90fae1cd437a87e70e8e1bb4158800505420bbc304874d04ee000c10c832701062e2c15e8b5283fb01dc036817f01e2036c7ba877f0f5d00be002806d176e0a8c5d78bad174a11ac01781c1036210b45c3402f818a01e400282a101321bd437c87e70fae1b8c3a38735005e2e1c193852b04e2182410b83ea805f031403c800500da00bc01380ef055a0abc5b882b10142414c17782eb0286052c31783831742403c5d8402f80be01e400281fd20fe019c5d1802f006e08a401683a3175507f6036805f0286305a0bdc0eb000a0a840fe90a705463dd406285d9054601dc036817f01e23dd41ea86e7087a05ec5cb8b7f0066051c04c86f50fce1b8c034840520a217a429f417b80ee01b40bf80db1eea0014150841101321be43eb870d0952150c29f84c50aaa05ec09644a981321bd43f387250dc600141508f75082201dc036817f01e23dac0c084770bd214e43bc85f116a21b441c281ee887b0a8c03b806d02fe03c406d8f7507aa1b9c00282a10952026437c87d70e1a10442da85f1185610f45c245b596f217045ff441188222e7a254cb9716fe30a40a38495899e1d420fec0eb000a12547ba81fd0362246404b85e883fb03ac24a807700da05fc07880db004e3dd406283d50dce07540fe85430a7e155427c855109fa05ec472840520a230cc5f68bf10efd07f6075849500ee3dd4062806d02fe009c06d80f103aa0f5437380990df21f5c38689c701d6125406283d50dce07f484382b107aa195c32f85cf0e423d942d3902e83fb125403b8f75018a01b40bf802701b603c40ea83d50dce16d40fe8bd30d51075605a82af03a912561ea86570cbe173c37380050d361a745db8ba50b4e12540db81b117423c0c32285ec892b169c00280c50e9a086482240eb800a01b407584950952) (ReplayFast.packedGroup 6 0xd1420a8b9682af025c0ab81d70cc6195c1a2869b0d3e0e4c0ed40978d361a7c1c98001037a001404b8b47185a2f141c280c902be4064614817b008a033c0b9845d03f505ee5e280c90d3e2d940d58133030a02d44b1853f0c32151443a415f978a0e140028b4700b230b434d869f07261a7417080eb00ea01140678a67027602dc30584770c8a29a204bc69b0d3e0e4c00081bd000a025c0ab818702f62ce45e68045019e05cc0af8079016a11dc1558bc7056203345eb41db8a2a10ea0bdc005070a076c59e8045019e05cc5f9865f0cae1a6c34e8477090219145f685cf02f5076e0648385037a076c23581f3008a033c0b981fb80f202d486741f3837a032423580990df21f5c3c08385000a07cc2a184c5105e2cd4216901d168907ce03c8005016a11dc15582b11fd9076e1c281bd000a2d3c02280cf02e6075603c80b517ce0aac1588f5e830f14840de869f035604cc05a853f0a861514262818717762f340af8b57017e026441786f917121f5c2168781203a2f0a0c3c1bd070a03240c38b5b030a07ca0c3c1bd03e606145b6846b105e02645a986f90f0e1f5c1ce85a70f020fb20abc00107d6416c34d869f0726145420c413380f21a7c34e8fb30555025e34d869f072600040de865f0cae1a74170809701da01640998075019e02dc23b84810c8a173c0c3815708461bdc3f4871b0e7e0754003851502e9075614f82a5056617c41498be0830f300c5de8bfd070a05ee3178ad482671a6c34f8393035604cc34e82cf0a2a139a0abc2d5183d04ce5de8b5d070a06142d2851912b903b60028b4f167e2ce42f89074812f000434d869f072614e424f841102ae061c5f7400181da1a74000807905b20abc04b8217002a198c32b869b016607243158627068a16741b981cd0392001459e89c116962cd4194827301ca0c9c0fd40ed8d3a1a7c000807905b20aac157822905a6025c068801d053a06f407680b708f21214099829905b201e415582b1000a2cf44e08fdf044a417c7b24133890611e432f86570d361a74324817a812f000416c8079055e085c15582b1053a06f404b8beb178a0e140648f6720e203b204bc69b0d3a000403c82d905560abc10b802b003a0ac432f865703aa02cc3158627012e04cc2ed86490b96138c7804133800a2cf459c82ed070a41c204bc09f0d3600ac00e8015037a197c32b869d03b6025c2ed86490b96106c780813300e5025e0028b4b08d2025a0eac69d0d3e01e416c82ab055e08a41698217003a0ac414e81bd01da075424280b7019e025a0eac69b0d3e0e4c0de8097019e02dc23c856103aa2fb45dd843f17dd07560de84a90df21f5c39a869b0d3a09cc2ce862503630a643244097800a2ce417690ca800306f43318657000202c4059862b0b3a025c5f58bfb036207240e68345172e0a8c61441b197f6087c5e28385019241c204bc001016602c4313862b0d361a7404b81c9039a07540d8804506e7176c789864883ab10ac34f869d059e198c32b8345000a2cfc5f18bff171e145c19384ed1321025e00080b30162189c316862b0b3a027c05581bd0d3e198c32f86570d361a741c9809703ae0d1421d837303aa13f402285db0c92172c20d8073028614bc5dd87a3070a2f44533874f08663e02297c1bd043e408c39c87350f4a1f5c37e8741054a0a7c21982b1013240c40648181215e2e2227ec005167a2ce459a8385082b0c9c50341d583ae07521b9c69b0d3e0e4c3318657000202cc058862b0c4e025c0eb8345087616740de869d059e07541b98bbb0d922d6a1b9d023043e1ce439a87a50fae1bf43a082a5053e10cc15a8f95013107565f18bbd171e0e14064832717a9025e34d869d0bb614e43244001837a001434f869d00022d1c5f58bfb043e07541b98097090a14fc781841505260b2a04bc005168e01140de8c29012e1fa437b84fd184e00147898b4689fb03342318098812f00145a380d50e361cfc04b82b120623f5c0c0853716fd0dce5fd869f0d3a0b3c5b282b5017e267c14f873f0fd21bdc04c852f18523c0c22b41d5800a2d1c34f869b07262f141c280eb019e011409d848502e714fc2a1805902e504ee52f8005168e0164614852d0a4a29740b98a6081d72fec34f869d1f8900060ea85b51e0600042158f7d1e0606f40028b3d036227045a5821f08d203ac0ae87e90e661d9409d88b1087504ee02d81bd000a197c34e838306e60c8409d80270026036c0ba871f0f8a1d0c14f82b105662cec227829506a2164c135442b837a1a7c34e82cf085613f415a80bf133e269c28b843317de026410f8744885700144e085311661000606c8f0308f206f4002865f0cae2cfc5ff805908d2145c0b38001008a01cc20d842b0b9612843114001800a2cfc0b380d916ba02fc04c86f50dee1f9c3f486ed0e3600042ad820c800302fc0c0817105260004554807e8b6b075423c90910a7116960de8b5d177a061405f838503e707cc4b1895d0e5610cc42045a18df6026229cc69b0d3e0e4c0de8411093e14e42d0851717920e140648a670866026437b87e90e361cfc04b82b305262f722d0c69b0d3e0e4c52f838520b514e603e869b0d3e0e4c2438bbd1782106224fc69f0d3a0b3c0d5849f09ce145c5e486c916d1139e52f899f070a0ad45ab449f96ba2ef45ff8185070a145c4ae4411800a)))) (q (q (ReplayFast.packedGroup 6 0x1f0c03542cd8aba1a9a164c2cd0d4a0b22373c04d01a20b1436fc1a301211b5e1c183768c2f185c08243a98c1a0e1a1d3c3a9074e19aa24cc067136e1262369c2df06fd1b4605f803b05723ffa367c6e5209e02020c3c04b033e061a365c1b51fa11b26234901681d706d40754323836a0c8a363c1b51ff51b0e00289c08d831f7c38a46bf8fbe1ec2354c7eb0e45139e3eb84e68cab1f5c39746178fae1c12178c7e705e1127e3f3849e8c1b1dd43b945ed8eea1d6a2f4c7750e3117663d587a88baf1eac3cf45c18f561e2a2dcc7d10f8116d63e887b88b4b1f443c4453d8fa21eca285c7ef0a1514e63b587c88a6f1dac3cd45318f4a1f1a297c7c50e5512a63f484a88a3f1fa4396450b8fa6195227ec7a10a3d0036369800c89db1b2c00644e78d8e0032254c6c30019127e35f800c8517030c145449981ca3efa23bd0731f7110fe03c8f2e857701e415d42a780f20a9a21dc0d91e150abe03c82ae855301e415442ad80f20ab21fbc05f07ed050602d814080e70164039409180ea024209fc05b027d04f602d813c82f301dc0bc417d80ee05f21fcc05f07f10fee02f83fa87eb017c1fa4435800a1b5a219c3ab1e2d10b60248f0c8857017476f4423800a2d2a20cc005169110560028b46882300145a243fd800a2d0a1f5c005167d0fa60028b3c87cb001459d4373800a2ce2194c00516690b860028b3285bb001459842d5800a2cda155c00516810a9622886a6842b032406f814b030600cc10a42a38c021a9a145d0a500cd05560e4805b02aa3e62112c033042f031410ad0530dca1fa4381810483f7031482941f387221a9c300835104d5061e06880750122082c0c3860503b70d8416541d58d763c720c3c0d100ea0244106820b0c0a0b1429e417f86ca181416541738d760d8477741678c0a11520afc55b041d055e0e68555041903b602f83fc8133128422a402f817e3dc415a8766800300047ba8005005e2d1c6048b97051e0a4c5f58bd9064e086413887390f4a1bcc04c81c71f3a3dac5b28181017e0ae401d807e813300040178005168e0a3c5f58c091eea2e5c19386630cae0d1434f869b07262f141c28a06805f05b41508f7500ee1a7c33186570d3a03b402c828f05320a4c1a2802f038e3e7406a81671ed605fc16981930026421c18f8073173a2aa404c8383040e3e5c0e081571ece117423484330a7e2fbc193899082af02fc5b540998426142c1ae402f981e1a6c34f83931eea198c32b834501da05b4150843b086610d40ab81c102e602c404f815f17762ee41938b6321861ce43d286fd0d9e026405f90b501ba00ba0afc1c11eea061c83b80c9070a02647b386f505621f9c84390310e4a06040af4187819204cc1c28aa91ecd05ce0ab807702fe036c078817317762ee45b98327043200fc138817b801a2bec39c417380ee05fc0788f6b030207047ba80c9070a02647b386f505621f9c843872502bf07bc0a28b7505662de20abcf7517122e2c0db80c9070a3d9c15882b3210e2e3a076c16d05423dd4002869f0d362d0459a815703820e4c1768b3901da0e1484382b11ece10cc20c4157838e3dac0c981811f3a3dd40028b3516c22cc459981c10072055c03f86ef0fd21bdc2118099169211a47818b4a82af001415882b5210e2cfa076cf75000a0bb459a8b3903820e140768b3301ba05140ab81d3169611a404c86f50df21f9c3eb87250e1a07d4095812d0642148c21d4157800a3dd459a8f6b030207bc394872b0fae1f1438686fb025a0264262845d08d2150c5a540ed800a2cfc34f869d20ee03c459882cf1dda0ad44d681d30a222d2a075c0dd028a04aa017c03f001900060028001005e0a3c59b402f800200140768001051e057c0758001214e00140b9802f1fc2001434f869d16760b2c0ab402f800a270410a802e82e700145a3869b0d3a2d3c0c38f030c8a07520afc001214e3f3209dc1c9016d03ae0759097000103b61478b4081d71a6c34f83930002429c002869d01da2d1c5e280eb070a01140678a670276057c616860b0c2a29a453285db0c81057e02290a700ba1a7c34e82dd090a1e14313815f05160b2a0afc0d7094201cc06b869f2062058c0d440ed80021a6c34f8393051e429c002841101da0b7424287850c4e18dc5a6415d800a2d3204bc0791df100060008005166e0a645da4001800200147e34001800a06f4000809702f60734781815d168e30b46138465019a18bc04c86f50fce1d1c3ca905702ce035402c820b042640842a281da82bb000404b817b039a3c0c0af817308d606f4002815d167a1e8c5f6805901aa059c317820b042640842a2807307fe12643cd876b0dfe108a0aec001012e05ec781869b0d3a19140af81cd02e6057406a81671ea1057678180050cc6195c5a4862f07ca03440ae8345166a0c9c50b415d839a05747a841db80e60ffc24c415f8d361a747818645037a197c32b838302be11ac0ed82990b8e1b0457085ec83b700147ef8b49013218bc50541d5800a2cfc5a485f11829057e1c18f03039a00145a78c3301aa0a4c22f80cd17c2057c7b38b6d05620acc8188c03040e075429f4187800a0fa20bdc00102e60fac14c86ab186905ce0028b4f053230e20afcbe1017e0ae47b341578566267a04bc0010d3e198c32b869b0726025c0ab8beb178a0e1480c8c2903ae) (ReplayFast.packedGroup 6 0x14e41578cdc904b100420280af01560164412853f19e52dce1c4837c96e302ac00d8eec96df02b4055883c904b20b4412483d87120dfa41cc31b06c604441ae482d815e02ac02c853f084520962fe8401080a089c0568059003a1a9c412836906ce0aa414a85db0bc620b442b86950fb63bcc5b7883d16d620e25b7c2b90566311c0d1854d1941215e421885704862312416c059003a0da405682a9196a20b415a8c430346153464e4b6d8eaa0c32412c2270a3a20ac34a83cf0fb6209477985db10522dae2b2858096bb0c9c7f848158d4e02ac04e80590036003c1af838f06c20d8c0488179102a205c62e8c3b030a316a40bc817188206246474817831a060c61f48159056205c40a8695079e1f6c4128ef3043b090c2c4400d843a0e8401f800d21520fb259fc0af0156150230bc6170101089e34c822696732d7442f488991061234444422789ea089a447c05918e1089e59c8b3f044e223c0938505069e216a447cb3f16d5089e59f80ab06b2027459c81430426223c05780ab00b615046ef400b8016000c1134b6b8a0a222a5b4c5411959223e282888e967f02ac59f80af0a822d6a5b3c05b00b2322a5b2c059195d23262fe88c896c7101c6ff4b618bfa2d525afc05f16be10142038da696bf017c02c8c690802319a5aec48d10c5048609181211f512d6e02f80591d9e2d662028d1096af180c3534b55901212344084b5186d60d125a0c6770c1e3caa59fc0af01562cfc5a04b4b990e05146364b419682050c055809d168e2d042828b510d2e1a6402c84231696342c5a9cb4d0d4d2d4634c814300b22d3c6888b4b969605247364b4f81560274109836304192d36057809d0bfa12aa5a5c05b1c312d260a381491b0d2d1602d805919122d146564b4786b2084a5a2c14518dd2d0e76785a71db52d0634c8b398a122ce259fc4f50a812cee59d86a6967b18343fa4b3980ba01641aa8359069e1fec40087fd05f20dbc33d86b10fe21d5459c830c9677003c00e86010c0a09aa3d0c3690f412ce611d829a966f016c59ac149029635c2447c88f100607b443e4b338292052c6b64b31901a200c1ef8804940f017c02e87998ae6172a3c9c0af013a281a3c7cfe304e51bb633286690471124e10c8272819f124c3768798808b011406780728ef7117c21b83bb0ef61e3a30ec48307ed14c605f9040887310e430e85310f252c5e0dd80e502612c560e1873c95f703440ca80908e7712ec323c3b30cd5190e32186a10c8d14e62f8821f0e9a09cc7ea873b05ce14e430e4ae183da1da63b4869495ab0f9c22b4aa98fb63bcc2c04a8d896a1a2c3354a7d8ace16022e9c5730ba529d6350855908b51e3630585670f1a17ca534c303021e0c7a52ec6090ada17ca1e6c3690c0a023c16743bf877e0f3401647b586de0e1a2f6c5ed0f69282e03a80790c060994168471f8e3e01aa2e9c5d30b25281e31b84aa93933ba435749c784be16524c8c5fd13211d6629e8758923301d403c891893830be4080830e935b01d403b81ac8e2f0d8c03a80770e2d264603d80750946115a4adc5670b051c5e10381aa8d031a0438b45ad8b5a19aa458c3651161247603a8079059d24662ff82ce9163095c168432f8cea0cba3b0c7610fe50cbe19782338d2608cc3f2464b80ea01dc0d542378c96193c26a4235846a08dc33548778432127a43ac46b203921060728750906b071482047ef817e032462047eb8432091a3f4c1d102f11f9e33b86ae87c303940dd8fa5208202e42548fdb07c209e23efc3870ede1dc43aa87dd1dc11f5e2b38ef68fa716243e8cef50d211f260e584f104251f1e2b385868f8b1b6c3f047c18ed23b923dfc6010bdd185e30b86f08f7341ec37847b38c02164a3d8ceeb02591ebe14a8d0c8f5712a4372416980ce1b94827901e81ab03540b480728f533ff417747a58c5e0bca3cdc47b0f351e8e6b784e31ad104be0da8ff9025d1e8604781ae8f3f182c357479b87560fda3c6c5810d7e1efa2f6c5ed06191e2e3ed8f3e8f130f3c26147878d1613ba3c2c6b90c811e0e35b86a68f030be41b7832e86bf0d7c353477f879e16622fbc60b0bed1de616b837c8eef1ae4353476b8ed60c3a3bac11709851dce2bb857500591dae3268692840b08142b047699e460e1a102c20503f202da3b3c119063d1d9634787dd0f7d1d6e2b385f88e9f0b5c844474788d60bc23a2c07501a202da209c3a308260fd21f3cf9b2159089e1f3822700d51d0e3a18c7f038a32223a1c1c1038633a239fc18d00fd1ce639c8ca90176352239cc0c3017a313a39ac1cf01e605e2398c60508b11cbe05180a10c4d1cb60e0832702551cae05f870b209e020a0bdc17b04e51c9e0de8f628e47023c0d545bf8b7e118c2368ec48b7f3b4c2308ec68b7716ec2df866a8e4315f433543af875e0eb4335471f923a09ca38dc16b04251c6623a83f68df3072c37c4715843241fc48e82708e1f1b8c23182f08aaf155c109415982b2047209dc05b02751b3e01886ce82df06f40b7470d8bfa1a9a383c1d90e0d1c260f88081209e1c9a383c2df1e211c164e481f08d9f1b3c033470388ea0fd237fc63d0c761a9a37ec6e303f50b1e16382c50d4d1bee1c686a689db07c430b872880db041403684ec8df3067c0b0820a8def0c8405c46f583960df2379c32106ed1bbe115826a8ddb)) (q (ReplayFast.packedGroup 6 0x184473085fd0eed184601a822702ca143c262882d00be016c00d800f169a1bfc3bb831b1bb604740d288390336351c1908e2305721cac58b4499806a20b411380ad00be017402d801b001e00740618611171a1bfc18d811d0302069441c836903360c841548b8f1bda38ac0a48498971f017c02d86c71a6a00bc6fb4b8d8186017c02d8e0d0292204c83f86950dc6178c2ed87d91f46202c40683230aca19c407380e90a1518460618227015e027402f805d00b612ac7498e0d04320524409907f10221a5437187e11f761b6c36582730c2218c25c5c28b07fe04bc0068b8d08060a541138165105a02bc04e805f00ba016c00d800f1bca39f473884ab169a1bfc3bb831b171638f25c6c28b07fe0594260812f001a20b4057809d171e39ec5c684ab169a1ddc71d4b8f852a04ba5c6c82d044e02bc04e805d00b6006c0078de31cf639bc25586ff06362e2e363811d064220e259bc5db095504be145800d025e017402f85c90c0e0ffc4168227015e027402d84c102ca2e342018b371d1a3afc2558b4d0eee2e2c72d4b8d844e017402f85c90c0e20b4057809d00b63b3474b8e1109562d343bb8e65171703140a481b5207a0dec409412f851600345c583ff00be3b345a680af013a12ac02d8e1100ba3a5c416822702ca143c26287771cca030c0a4880d10263d2c33887d91dd23d24356861b025d2e2e145800d07fe20b411380af013a017402d8403166e2e2c7468ebf02ca143c2558b4d098a1ddc72d80c302922e2440985a707ba04bc1bd47778e362d3c3bb4b8b89820a2a5c4c80d022214744144b378982381a145c28b104a371a41fcb37036a3f3a3a5c7550625173602f8db88b93173432c85c8851700341ff822700be0a2c6da87931b761d2c062883f1707146445a483f806a017c02d8d691b6a1a543f185d90a9e05240da851d20fe1b8c3728747209e36cc04084451a411d2e02f8b8a851700341ff882d080610e46d583cf05161d2614a8d8e851700d402d8d6d105a089c39c83830e920a2c1a8885685171a543f185d90a9e2ccc0da851d05151d261c180c5056218141b082eb0d4e1d2c1c887c31b0a2ccc033473980ba3664062821900b635b4055871b1b0a2ccc0da86c720fe40f419086e31b463eec36982730b4e371238dc0ab013a1c6a21cc0af013a12ac3c9873900ba364c6d885a708de18b4056801d0e9236a41ce84390be20abc6cf474980ba364c062862d015a007422286ff1a3e1d241548d9f056a408c39b901e8e7318b4220844f0dfe20fc5c18dbf08de1ce25c1c4670e731d2439c8b7f82d62d3a3a4c0ab013a0ac41b483610422016c0628f6505de1d24827901f1a3206d468b483f8156027402e805b0036358c6cb8d1b018a119c018883f05620da41b0834302f208440dd81b51c3d20fe02e8d9d1b2e02b400e82a91b220ad42f8883e8e73016c39c8d731b1636fc69580c5029206d42338b7e8e73016c02c846f17061ce46c18d6b1a4605240da8b7f80622dfa5c1c5a708de02b402d801d073a10e42f882a91aca34746be8031017605240da8b7f80ce1f0c29847a3834a0242006c00d00be016c3d18b891c1d1e8e3d1800d170602bc055805f16fe15046db4b8b852a36325bfc00d0c6a2dfc0b581430156017c00d80dd1712398c1128181030605e471a4617831a185a5c4c7a3167d2e1e5c38e230312351a5c3c18d030634fa5c2c56715512e0e0b28b7e8c9b194c32684d496ff1e8c1ff880f844e143a3d1c635080e0034246805f00b6203c0a187a316fe13046ff8b818292394a5bfc82d044e02ac04e88c9969e084c1c882a31191232e751882f1c5d1e8e40781430c6a101c006848d105a02ac04e805f00b61e8c5be8b4f04260e445bf81471c22232c6ff4b7f801a18d4407805b0f462df40558143013a084c1c88b4f080e1234416805f16be36e4465c8cb0b1a1a9a3d1c14b02921e8a5bec05f00b6376c5bdc1471b01232e4168227015602745a782130722232635388c18bfa232446588c10ace21565548694901f18d442a84f7080e089c40986950fb63bcc4074b5b896a1e22444c66f0d59203e25a84c3079e202c2c08567101d21560b287fe825f0c9c0974635801a016402f882519f901b6302808f08b500362468635044e232c200840500b6016400684f702d622945ad83cf06ae0d4c1a6888910aa218c03682f9065e0e1463b406d8c6a1234113834d10c60d5c44483d711961a543f2860d0fb61d54202805d00b201b464f8327070d2d6e05780ab00b214ec679406d82861234460835706a60d34444885510c6079c17c8129061e0c3401f823f00d900365ad848d0c6a10042028489091e0ffc0068b548a9b0e2c109400d844e232c34a87e30dba1534006850e8a9b017402d805918f632040a883cf03c217bc14a859d16ee31e2006c22711961a543f186dd0fb63bcc006854d02a52de62f782950b3a32e45bbc2190e99003625a84c501f6037426183cf0bde23042c485810b3a00325adc227091a18d446586950fb63bcc2008405105a02ac04e805916b62d9c67a84c118e20f3c4608b7716aa05145b282130722160440a856711912dde05780ab16eb13dc2a046358c6a2d6c412c0af015614fa31ac4050912209431a80af015a02ac02e805b00b2007c00e853f19a2322468985a716e232640dd90ad1a0a) (q (ReplayFast.packedGroup 6 0x19cc34787d91dd240f435843a180be016c2a8855b1c1e398c0a48813100a19cc34787d90f3a13542578806851704bc2818009025e0a2c3ff439f9ca6101472b432b9d7a156c72c428b8982017c02d828b080a3adc6ff855517010a2e1458ebd1c0615540a48e56851715442ad8e0502923962120c7771cb508f618d86a6846f02bc04e8b36825f04bc43740e986d220da004c23d0012017c02c8c6901d236d46dc8b5f00b635a4170812f0156027411b88090292360414a820d169e084c6c6818107060e4436886a708a6348211bc12f0012017c02c8c6901d236d46dc8699047a22f420380c716be01746ca814309ee0f3c44e8237116d08f6004805f00b231a40748db5080e031c5af850300b2017c634805b1ad236dc2aa8d81029236e434c805d1b2a204c27883cf100a202c11bc6730d1e1f6c3ec8ef30f3a08dc26a8585096212cc01a82190f5641fa074c05f001236dc2a880e88443017c6ba8d81034e088469040e9825e00242e6848707fe02bc04e84ab0bb622e411388bd0ce21a3c3f087d90b4a1e7420483b7098612b425a8f4311390026004840501d2370c6e38551104903a60048403025e0ffc074823d00b20b8421c423d880a02ac04e805d00b635b46cc823d101205246c2821307160d246d1832710bd08f63a483570e7103a60048403080a016c278823d0aa21a642aa8d8501862ccc281805d1b32016c6b6880510260f7c26584d307b61a3c3ec80e701d108f602d8dc11ade36b42ad8d87169208f45b88d76847b030c2278d27044706143674221830a1fda004c009044213c41134221825e0164637800909ee131426e84e509e2016402e8c6100b6316417080ab101222f43608c6d111e118411180cd140e1cf46398feb1f1208842d483d90d1e1f8c36e8153052a317c11e8219110609c41c283210da6319211ec38306920d44175885f109a08f412081208443088445c422380b6016462c80ab013a07040da8c650a9a3172110c05900ba318402d8c5905c2281c1958c7305ee16b2004c05918de0ffc145880f00b20174630805b18b2155462e81b50aa231b45af888f08c21004065869900120f7c26584d301d2016434c805d18c2086411180e718be1eb43ec858f0b0a1a3c46240e9836a1d32073c2230442142a004c05900ba318402d8c59114e281c1bd8327208202e481a800901ce03a41f685a90b4620b2195d041206a0fb400483a1073e02e4195882c940f169c820903507da00241d0839f01720cac192882d8d1e142c3ec428b8a06016459f8c6e825f02bc05580590a8a00340978227105a0a2c6368c6f16ea1b0242bc05b00b231640da805d18c2017c634879318e6032423785a720920fb400487508d830ffc057809d169a12ac02c805d18c2016c62c805f18d2143c26284b50eee130c62e8441089e06d46358c3b08ce02f4447879318e6412443a428b8a8a20b4113812f001a0ffc057809d00be017402c828b0d8233ec2558b4d02ca143c26287af10ae2e2437f8a070b9220340f688869713017402f80591996016c64180ad0036003c00e831b023a0d741b4819b06420aa464a8cd71f1a2c5a42bc05900be02bc2a2809d07fe33ec25581650036003c5c4811d17220a5437f85e3081a32ec1b485a510ae1f847a54b9180be016467f4b89815e151404e83ff0956016402f831b0dfe33fa3d7c01b001e1ae41afc6a706be0d8c08e428b851604bc00681650f5e2e442d38b888f5f0ffc057809d00b22e4c25587af197d2e4e1ff822700b22e4c2878d151a1a20b41138b4d140f02bc056805d00b2006c007801d0c721a9c18d811d06d220e4345829b04d6281c3154b9380b22e4c02c8793052a330a5c8c05d00b2334c14a8cb2971311bc0b28227001a04bc360828b07fe02bc04e805917122e442558b92971311bc3038165044e003409786c107fe017c02e805b00b2322c2e481b50982143c5c48cf5098a07ac1cb9066972301645c88b93852a32fa5c8c82d044e016c02c801b001e1bfc18d811d034a20e4190829504ee31e46218fdb036a14c23d3c69510250a2e0978227001a0a2c360c54f0f4e1b040a987dd0d2a0594409472b82c21dda145c28b0e552e362b9859490e7017402c84c119911cae02e823b00b20a6a145c3ff015e0274097828b0956003441682270f26059437f831b00ba016400d800f023a066c0d285e30bb61cac021887307ba2e34622843d19212e3602d80590b4e323462b81b51717032415c83428e5704641b488570b831a5420784998b821f8a145c059001a209468541e19f4a1cf43a684a91f1216a42d180e701d209c428581210fb21a3c409412f801a0ffc02e805b051604bc260816517161264201872b018607847458e030432052483f86e31f761b2c1ee827283c300d44168227015e027402e801b001e12ac3c986ff063604740d2883903360c840f08e8f1c523544237843c83c30864061805b0d8e09c438a8e091f120784237873c8e5700d41138165098220b402e805b0036003c3958611169a1e4c37f8777063639747208dd9023a11bc10c80c51072066c19083e11c4118460b280ab013a1842395c165015e02ac04e84ab0c23395c38d820d033e0e0c0c086d11ab1126611381650a1e131405780ab013a017c24c86110956398438d820d033e0e0c0c086d11ab518460b2882d00be) (ReplayFast.packedGroup 6 0x231408e8739033634cc21e8dcc848308dc0a184050806001401880030a420ffc02d84390482052470184c71c0d0906055809d0482184472b8e7b02c2084c1c8831d16750906057809d09562d3412084c7815e02742558699098e143a11bc00307fe00c42018405169208da263c05f00b61a6425f84ef0b5a1bfc345831b06b910e60028dab087236ba11bc46d015e027402e805b1c06359c6f58e070d320594409823709561a542ad87d91bb2030c0dc86cb0b3a13c440284cd098e039c3a646cb89e22cc211bc16500b601746f584a30c6e38242d38237101914c673d8219107e0f643a64031898200c2248c05b00b206e40e18c768443017402c8ccf0196327a018c003044211b424885310d96070c2678031111e370c2ad88c11b1100c60018221092214c436584cf076e1a64018840f0b4a1f843a4c69509e2229a018c6990006088424885310d96133c0e1846d00ba00c43a4844f089222d46cc47499a4a156c4608d18806311b436581c3099e1d242ad8295017600c440a88c182922cfa40ac05d1af61b3c6bc46cb80b635b4227855b1a2e357c0dc805b00b2316405d80311ae201746b186cf052a3582298c49100b20b8411083ff076e000c02d8531099e31646b684391ae114c6248805905c2000c110846d07fe0edc02e805b0a621b2c34c84391ada36640e188151a4a112445acdbd10eb0e7441fc0c5167e41040a18063206a0784137c3ed000e09bc05c481580b20b841ff83b708721d2605d803100ba366436787488d9714c402c82e108da02bc04e805b1b8635c4226844f0956070c694803101762cfc41f81430eee3622298c05908da016c6368c590882113c0e18c6b187631c402c805d18c21e4c6398875206a14c2248c3cf092114de02c805d18c2086402d8c5903861d3431680af015a01642ce860f0c5231ca248c221080a016463886990006016c62c84cf03860174630846d07fe14dc365862d092217bc2ce829516ee317a365c05918e21a6402d8c5903860b842c785fd0d96317406586d58daa125a365c1dd02d61ddc2788805114e054c2f487e50d29163e45d84f1114914de1108059080a31c434c82e1076e000c055809d0a8a152c24688c118ba05ac1098391102908861db80030156027402f8059082208842608db51b721a6429b85450a9612346c0816b119114de02f805918d236e434c805b1ad2070c23180c700ba36541ff904112421f0c32a8fdb0a6e163c24b862d0bde167414a8273043236322c7c57f0b1e363401a821920fe092c365827102860c2c6c08321064e0d741c58da091531b2c6c646978c1e16aa292c05f00b6199432c84ee8447183c1b787e68443000c11084c100be156c6c0805900be31a402d8d690292030c0e185450156113c6908031044635d47b581810e11088e0a4822284430ffc2268003015e027425584c10d2e13dc110889d0a5a22a2110c003098211342278221090e0edc29288b50d2a1264204469780be016c6b4805918d210443bb8d810292201c29288088443017c02d8d6900b231a420886970a121a9c5b88b4f044205246c042238186088a5a4c46d0386133c59fc0c505e21d443718f92966f02bc056801f215a3ddc00048c58036003c1b28369023921ce2d38492909b031402f805d1ce2354c01a8169857205a2412c1c12079203e1a187f9024a20ca0d0c1b5064e3d8a0b0c1610036003c18d81a102391e8e0bc8c948e7b17fc35346cf84320ae43674739813a003c3d146cf8686020c1ee86f11fb609ca2d4c37719c513960568059003a0ac4154812f18860acc623435f8cea0a2e8028f3a825f0ad415c8cb48013229443f82e51065000e097800900b20a2c00185510ab615646568d1100b6016464481b502ca108c00d800f019216a42608cf309ca0d7a2d6c63b0f5d16a634c816500b201746688423015a006c007801d098233cc27286a7063604741ae818106d206941908c53055200f40178cdc89cb016402f8cfd015a0074221860508a234141548c5308ce337401e84dd856a0d0a001c28b0012016426e80031a1610042608cf280070024097828b09ba0ffc2aa855309ca1004281887308c216a400185ad09821b3a369cf7307d51b3e02d80590036003c1fe8cf5190232943538699036a032c18d811d1072410419086cc8b5b118402d8059098233d46408ca50d3206d406585ac8b53016c02c85a9098233d46408ca5036a032c34c86c188c201642d6c6010bfa2de22d4c0ad00b200742d6815d055e1a642d483ea8b5b16b435386990b52173605680590036003c00e831b023a13041b482a919a916b602c84c119e916a610f8461015e02ac02d8059003e006c066823d065242b420a8eed20b20e740f0423d847a087c02d80590036003c08e84c10d4e32040cd88391926153619083e089cb04bc2a98009051602b402e80590036003c00e8419199e34340b28699098233c427286a7063604740c0836910720694154832118a2336c01e802e89cb13741458059001204bc68684c119e20e5c278805b190e155465581b50d32059402e8ccf015a007430282a9052a336c65f821f0566032402181e107b620ca26ec28b00b2017c0978cfd015e02ac278854287430df4671428b825e017c02e805b0516101c20184f10a0614041d08ecb1d2638342aa8e61018605240da8813100a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b402c826f18ce33d40b282951972086401d874d07b20782137c0bd000600c409482cd03720f84267846d00b20e5c01e82b7052a31c40b2892103c242a413742b7807a100405e823d08da06e40568059003a1494686815d1982156435386050552337c15b83428a4b06e411e83e1099e0e5c20080bd08da06e40ee852107fe02bc0568059124242a41f6859d0b4e133416984c7057232fc66186370c51133634e86a10ac21bfc3df43e180b601646408c3d007a02f464582950d9e31e211ec0ad00b6016400e823d190231646458165063616b434c8295118a06040d2883918f20aa461e8321008600bc63e423d899e02b402c801d047a0f8414a8c7118aa059446284f1055220cc15a8cde87c301641628739052a31c211ec4cf08da06e41f0823d099a149418d81a50b5914960dc805918be032429b8f64899b02b402c801d05621ce462f82a90566318a1f0c6a500b231c4660859b02ca0c6c46284f1098e2124121889e847b1a6434f86a30d4a016406484e50242319c6258cb902ca173401d823c824302ac02c801b072e131c1b483650b5a05e462f8c5b0432010c1f081211081131e2788832859b04a4018800300be017402d8059199631ec6308cc908da070c26781650802333c669855b0ab2327c11b88c5052a13c439c84e5106508de02c805d07d21a9c14a8451196631140218b8a8253000c29083ff00be017402d8005046e133420381291b2a37b47498e9702ca131c2ad85591c86052416686a7052a114442642cd82ca017402f88c5052a1ce43fc8e710572354a094c4cd006e08dc0018129059a14942ad85590c7606e42c745ad8036003c281811c8b1f030c2ac8545000a017c02d801b001e16b46dc8e110d4e059418d811d0302163a2d6c0c30ab2001405680ab00be016c31e8d690d4e052436583890b5a3682365c6c7207a0c841bb8da08c7b1a6400280ad0036003c00e81650d4e0c6c462811d0e72060441c82a906422e3a31dc005015a017c00d800f003a360473281650d321a9c18d88c5023a1ce40c088391a8e0aa4190802f1c9514961668129046e001401880030a420ffc057809d00be12ac292863b1b721cac732463b80be16fc6c0861182ca131a2dfc0af013a12ac31e80ab02d6084c10684c71dfa130a292c2cd07fe04a42668037046e000c0dc80c300be016c2928d691b7205243c98dbb08e23f3a292c0af013a12ac002852100be016c0b284c71c220524404852509ea2014291c523100d14960b2880900be016c28787af097e200427781e70d161fdc08c835c859b04a42668407046e001401880030a420ffc05680ab00be016c6da8e0d1d9a05940e18699052a0b3428784bf0a4a13bc2cc86870d1617bc3d7877706fe398475485ad864e1b1a166c0c500b6017c7068005015a02ac0b08e610ac2052436386bb207a0c841bf8ea882c30584166458f829214a63828066857f1e0c3bb4129899a101c11b800307fe14a4094821f0432163c056805f003a3a8473f82bf0551163e056805f003a0a5430282a91ce514a602f805b1ad236d46dc84430a6236cc6c08469052a22a2094c4cd006e101c11b800307fe017c02d801b001e05942948e111d9a070c5a685310a8a3994061814900ce1b94374851f0a5e07c40c0811d09e20c2c18e8347100a39fc3fe812904960ee425445298d3205942668037080e08dc00183ff052a163c294863b0886180422885ef0b3a017c02d80c504e61ccc7dd8f89209e1b8c03385ad1bca1b1469a45ad962a05242348e5e8a531a84290805f00b638347308561038605242878809098a14a459f458f899a101c11b83ff00be14c473e84cd080e016c11b805f07fe14c470680370006148406285fd0f7e167413987331f12413c58a84690b7e112c3628d5a8a63156c5a644cd846e0014018800307fe027402f805d00b6369c6ff8e8902ca070c2668eb5018e118c75c86990a62163c72981610aba1a9c2d686110bfa3e0c1388273064e167475185ef0716180c3e480088c23017c02e86111d1116b60018031046e017c2668eb51d72118c063805b1bfe070c02e8e890b5a049c7c182710c23086414a8e788b5b00c411b805f00b637fc00184c909a2369c26685311d6a163c72980050aba05843538eb90d32118c0e1816500ba3a24409868f0fb2039c2fe805f1d72031c02e8e8907fe1d34300859d0bdd163e02f8eb90d323ad46d3816500b637fc29081dd0292204c2b086bb0d6e2004408862f070a0dea298c05f1d6a3ae434c8463018e059402d8dff07fe143c2628531073e152c0a488088a63017c02e8e8900b637fc055809d042608341c581931195133602f8031046e369c0b28005000614841ff84cd098e017c75c44cd806208dc02f805b1bfe156c7298149090e369c0b28eb908121a6421cc5a5102609063f08694846f08dc03284050806000c236803100ba016c1208e031d163afc0e184cf0d320a542984241848208dc201803100b6156c21c8d67029235fa21cc2410ab2156c2518545046e019403181430806001401880030036003c21c84cf099a1a9c18d88c509e2163c08e883306c60b9443f44cd880600c4120855b046e052472d869900ba390400184cf038611b422188751ca910e6236805d00b637ac7038dd9037210e42288d33052a1b3c6f1443980b6006c00786a70636) (ReplayFast.packedGroup 6 0xc415f8c4c864b0e6409242bf813a003c04882b101920bba018c18d0061061e827805900be016c6418ca701ba017466580fb015a00740c087a101ce3134227844519da33e40208399030e049610f84a881cf00e4018c0bd010100be02f805900b6320c06e841107fe05ac017871b169e0e440188b5319f500c638d805900be016c641838b19c6070402e8ccb064e033405c816b169e016402f84110912122c45d85fd057d00be02c805f00b6320c06e802f040e156c2aa8cfb19fa016402f805b1906070c231805d199602b405580cd01720c8419385a8805f05ac02e805f00b2332c02d8c830156027400d81570416083467e838b0ab6338c67d80cd08c620bc3d1400980b2017c0188cfb0012000c02d8c83082200bc0a18127028a0494653855d0aaa33f423180e70d4e181423180cd00ba017c02c8ccb015a00748208fdb1ee2061a073c05d00be016466580ad0156027400e838f0416068c1b48c4d0552030481d8cd6805f016402f803119f6002402d8c8309ba12642aa8cfd0386134426484630a02204c017805900be33ec001805b1906037402e8ccb00821a3c3ec80e7019a41047f884e7064a0e6c285449989ba0024280805900be329c4098673000600bc0c7849889bb140c00444998006010402c805f006233ec065805b190606d4004854501ba13b20cdc05900be016c64181b501ba017466580ad015612640f887291fee03ac396832103351266055805f00b2006c206c18103061e8a1bfc18d0e1100c65c8805900be00242ad8031194d09be05e86168063000c02c805f00b6320c0a284870d3210342d287e10d2a204c1a6805900be154467e86990ab2016c64181b500ba332c2088865064e338c0648b6f054a1a9c626803904dd0026001805900be10441ff80af013a0024018848709562e4434c840d0b4a1f8437f8695069a017402f80591996016c64180ad01562194193819b907a338a094c3cf0b2600f633284c28063016402f8cfb000600240b58ca70062152c02e805f00b2332c02d8c83015a02ac1a6835706fe217c1938ce28063017c02c84c5015e02ac2a08cfc805f1a3c24c840a8013131402c805f00b6320c1ff80ab013a143c113800919f600bc5a38ca6805f05142a588088013131402f80590a1e089c02d8c83082202bc04e84ab169a1ddc65381450a462022001c3ff00be01640018521006204a4004802f007a10446348611172100f61ff80590a6e33d41ff85370a4a11b4057809d169a12ac02e805b00b2006c007839718e2322c0b284cf0e56070c6578cd30b5a18e4353831b09ba047462a819b007a10f464d45ad80be017402c85c91a2a169c45c880d07da40d40f590408a6f14945a6852100b6016434c85bf0c22316462e84cf10ae050c272c50f099b12d4261402f806204a40b085370012000c29083ff00be016c02c81650d3200bc2878491097e0e842778687099a13946808cfb08e2032c2a588b90c1e1b52272c031025214dc0b081650d320ffc001852100be016c004850f097e13bc34384cd005e0e84262849100ba016423685cd09ca10042a58cc919ee169c45c44e580ba01646678d0f0b4e22e440688c703d6281a266c0af015a18aa1d0c05f00b20b366528cab0802329a0b0c05f00b233fc090ccf508023432017c0030a42016c0948059006214dc0b280ab00120274109838b0e8608340cf818107060a54017846d02420582161c401199d058662884011895048605f84e51ecd00be02f8059189a1b4465d4009825200c400180ad0156017c02d8059003a0b340048121082233b46538c8318d205ac2ad8161038633ec0178463189a00f4060834305620ad40c3c2a919ad04861ff80ab00b60164292812118ce320465281650386156c0b08cf1005e140467a8c4b01821b02090c05900b6061c2ad8c77099e31740b28caf0d3212442ac852508da0ffc0d086a7052a137427287ef0241068602c805b18ee124423685210d4a114426684430fde167465490490d91061e1cb84010a4a11b405780ad0156016429b85cd195634340b281c3099e05840178c51030e42a41f6859d0b4e343c3198628830f02fc490402f9fae0b0c0c34009859a04a40188003015a017c02c801d001233b4634816519fe1a640d08c4d007a0e8418d88c50b5a060441c82a9064200bc66b43a180be016467681a1189a00f405e84110372077429083a10ab209bc35343a18ac21a8422d41a182ca016402f805b190610440ee8521015a02ac26e82a50ac233ec35d846301960a5465d821903420e82152c55905491376462873884df02b402f8059003a181422182a919f2335c23484dc8013000c004852103ba1a842b084510c7a04a402c826f18a918f627880030a420774018812900121a842b082cd037202b402c801d052a181422882a907c209bc2678c4718860acc419463b83ba01643f78920847b11b40ee8521015e02b402c90a907da16742d384cd0c523452004c0030a4a00c409482cd047a1a9c2ac85cd099e00222e6c05b00b232042c7c401190d002627880310252000c29282cd047a1a9c2ac85370d6e1aec004453780b22d7c636400990fe059440281e3103a01b400445258a4202bc055805f00b6016400f801b0cc2195c19490ad1dda13bc26786c311350ade3e2863084df140405e803102520b3400181b907c2)) (q (ReplayFast.packedGroup 6 0xf6c82044098806101401980dd00be01741cf8e451cd610246a58295065e38fa204c409052a38fa204c05d1c8a00cc10c84491cd20e743d581fa865f086405d907f0dc63eec43b83d904e505be2a7802f0a3a21aa0abc4f10a062012095c039036a00c405e903e820b133c402402f8386133c096400987fe04140018009005e00cc02f80590822016c0b58325065e1a6414a812b028e01947068de5081237ec0ab8d35091605bc0ca80df1b9d055e02d805f00ba051c6f6816b0066027415c81bd030204040ab87eb1c1e19542318834837b0ae410c86d100fe0e0c37886551fb61fac138830b06420d720b7c05b00be0ffc02c8411064a38340b5848b032a05bc6e78fcb037a168422f84491c15122e055809d001e082c106809108a607520b7c05b00be06040ca816f1b9d102602d805f00ba37b402c8411052a379410c816b015602741c5849904160c840c082710e66413c03f8d3508a6089203fc2b900fd04ae0048003005e0ffc02f805908220414192832f0d3205ac204848b07fe017c02c8411064a0cbc14a803300ba016c6f680dd00b6017c02e8ded018e019c3718fa302563a140e082f108be21342248e908257016c02f805d1bda0e2c24c871b0642155409581c31d29122e063881303ba00cc02f805b03f61b8c37286eb1f463eec28f8feb052a122c19086750d1e1f843f285b50c1a1264264821904e613446fd80dd10ee15bc2d583870f4913467dd821904e6017c02d832709a216ac2b7856510ee092412580df057203fc6e78d35032a1fda268c7a508ca0db417844c980be016c6f28e7501ba1cb224cc0ad01560e2c1bb448b80be016c3fe871504e20d241a38de5000e20043fd872d0fbd10260018009005e0ffc02f805908220414192832f0d3205ac40983b700ba3a4c20480c50b4a1f8414a868f1cfa19d438a432f865e051c245838b0e3615540a3805f1d9a3b3c06381fb03861c3a245c32f00be017474b8ecd1d56031c412432f80be016c7084105805e002402f805908220ffc0828325057d0416017800301f60ffc34c816b09ca017c017832f00b210442ae810509131a9c1c7822508b504160048003005e0cbc0b58489028e041410387f70a36201a082c6a5005e0024001832f0d3205ac24481471026037401980fb0156027410581810d2a1f643ce8105098613c438084ad0cd220147d1867309aa070c095832106ba0a5418f448980be016c5b18e0c865f017c02c841107fe0c96057809d02d614c42ad877709550afe75c84071d990896055809d02d61c6c105855d042f068c353402f8006017c01780090156006c10b8181057e000c004802f00be085c0c0805b1bb6037407d8b7d00ba390c0fd86e31f461cb472786eb1fd6031404e800f01220ac417583831cca017402f8e4316fa089414a8e3c844b02b405586f30e29085e02f805b1bb6037407d8b7d044900be00180090066017c02e805b029600bc1928217036a06dc6f68e0d073607ec70886e30dca1a647dd891b020a001c0708271065e22f42818812842f0024001814b0066017c02d84891c1a037410b44898012000c0a580c3006614a41cdc545073510360618066864b00bc00180ab00be006c0c08183064a05e471943258036060405580030012101c0bc81830296030c02f805b170e373c71781b5089238c422f82c59f9207ea0cec39b1041061e055801b033a05e2017c0ad0156017c02d802f036a06dc6fd8b73005e06d402d805f0372383c2a8805b00be016420883ff015e027425586ff1c2100be004800307fe02bc04e8187095600bc162805f00b2104437f814b00663574179c031214207ea162c0af013a0ffc2558b4d088a017c02c84110d4e1bfc31c8ed10296030c02f8ec90e8e1bf2017c3ff015e02740c384ab0012000c017862d0296030c01980ad0156017c02d80670dc61b943758fa3209e3fac0188d3501d62f4417983210dae355210ac7b9006100be057809d07fe061c25580090006052c061803300be02b402d800f003a113c222802f00ce1b8c37286e90dd6246c2978feb03de0854162809106ce0aa413585e3064a37fc06e8104864b00cc02f805d00b63a5c7088ec91d42037419242158c5a030c02f805d00b20a6c31b82151d221d1c74c4215818602b404e800f003a0bbc1588091033a0aa41c1814b0186017c1c282ef081a0854713440d815a02ac02f82b30e2a1bcc74e41878012000c0a580c30066061c83d8728830f151400480030296030c055805f003607c40c08187057f05e45c3419b8ab21a9a0c3c44f088a00bc02f805908220a92017c09d0302003c04881830296030c01980ab00be017402d801b05820b140bc8e311c4e38b47178e2b1b9e0e6483f80dd024a1b92004c05f00b2000c02d8c8301ba00240178ca7028a06d40968ff70e52061c15f8cfb0192151402c805f00b6320c0da8145082207c40cd818d054a313215fc54500b2017c02d8c83036a03740a2812d1fee1ca4055801b019610340f8418780b2017c02d8c83000600240178ca7036a03740a2812d1fee1ca43888feb0e160ffc0c38cfb01960e6c0f88181031a0afc626439b8a96003215fc0cb00b2017c02d8c83036a03740a2812d0e223fac78d82bf091616820c3c05900be329c057809d095618b40c3839b00720104626844f19d90e6e827805900be) (q (ReplayFast.packedGroup 6 0x86443b807d03c21e5431681c30c6a125a060c71b169e039c1c58b3700ba016435385fd08a618046228c5518921a642f780cd03820c9c2ce852a810300bc004840507fe0034001805901022cdc2ae8555018231542458453040e0892060c46100ba016434c8295018217f4229858d0bde31146298c430b3a070c10c80cd0e99030634c8b3708c202ac04e805d00b21a9c1c7820b044a0d9c0cb8c4518860d7461f803f043203342a64081880a01645b28081007e0af2040c059080a31042248ca9073a114c1ff8b650d32118424380dd1e5a01641b980cd0a8a01f431686b7092e1a9c3cb8295043d01f602c805d193e17bc2ce829502f63272017c00908c21014243800d00060374056801d00fa00e40608189005e13c40918b6508ae1814154808082471554060807d08c2101424380ad00ba016400e84570c0a0aa40408cd31a0e337c5ac839d024a070c7d24081852a0164097880e805f0304230840507fe02ac04e805d00b2003c00e81ef166e1c6c1068b4f01ce060435385fd16c207d4302808103e61bc481a802f0d3217bc287859d098a0d241f68b39073a048c66686cf197900be060840500ba016401741f58182101402e80590b1a1644017ccd3005e33020f7c07d090e115c2fe840516ca016402e8c9f01822d54095c02f0579039e1c8871a805f086436286cf0de2048c366400d8012000c017812b01ce07bc230848702d60034110805900ba05ac64f81b5028603743a8805900ba02bc05584c5099e33442818540801b140c00641f1819606d406e82c3031e07c2006c4f70012000c017812b01ce07bc230814301ba07d411b800d091e070c24a423782d600bc0048059015e02ac44e84cf16d107d60018009005e04ac07381ef073622741ef84cf09a60024001802f0256039c0f7839b044e22f406581b508c2121c1db8f2d116e2ddc3e941ef82d6050c02c850309ee07bc68181f5195505ee10c817a83eb037423380af0156016411b84cf0a76342a0f7c14302d6140c27b81ef01ba02bc0558059089e313c6208467046e133c29d8c5283df037402e8059007207bc1378c9e83df01f405780ab00b207d465484670fde07bc0e18b6883df07d401c807d01ba016400d8ff103de0c9c8278ca3010206043f4881683eb00e406e81b5017a07d401840e782561124220802f02d60024001805901ce32ac620846116ca033411e81bb16e2323a11ec03900b20d0c15c82bc81cf04ac2248441005e05ac0a1800301ba00240558059003606d40738c5101960e6c16181f1030205e440b40e7836a050c00180dd0012063405e80e703eb413c0f7412b8256062600f80af215904ae004802f031205ac0a1800301ba017402c812b047a119c1ce81f51992329467081b501922d720fac0dd00ba016402081f5193e32bc651872d0e1612a410c82bd852a32720fac1b50082037405780ab00ba016406482bd198e0e1411b82c3098a133c0fa8cd10a8a14ea15ec0c9036a037402c90411fe2139c193821919d60a5465b423d87fe017402c8ca9199a33940da80c9070a0c9c68382c303ea3fc42a2846f0f263422095c009005e05ac0a1800301ba02b402e8059003a04ac6548ccd19de06d41cb8041019207bc82784a9024a086466c8cbd05520ac415e873f189d04ae05680ab02560e24177421f80ba0164254823d065e087c10d8cb2865f017402c8cc5043232d211ec0ad003a0b041544237836a03243a8412b80120cbc017818902d6050c00183ff069604ac5a6845882570cbc0b580590aa21564286812b036a070c656412b8d4e119c1ff805909460f6c0958caf034232b2095c46700ba0164095823719a504ae1ce846700b204ac31d8c53099e08f21edc059194a04ac625434b81ba0a941ff80af013a12ac1ed81b501920d2a1edc0590dfe32ba1a5c3ff015e02742558467015601643a884c5099e14ec37f8d10865f02b4055834b00010aee0cd84aa83df1c2c15d8fa483130024017816b074203240da814300060374197818907360b0c0fa4189831205ac1d080c9036a050c06e80ab00b2006c1ed872d1fee1ca40f78181030605e464b43db80b205ac1d0814319ce06d406e82c307b607ba197c059005e00240b583a1019206d40a180030156006c19784010736117c0f88181030605e46494499a0aa0a7a22fc1b501ba0b0a197c16b07420e1402c832f19cd0f6e02c801b0302060c3f48c96865f0e0c05680ab05df0d341bb42c38e521c947fb82f105770f6c096418980ba01641618cc882d3133c688402f82d6050c004800307fe100c22f849902d2113c72d8005089e0374057809d018a07ec3718fa3005e39642a884ab0f26111437f8e5d1caa061c3a381bb1c4105a624c8003006605ac0a1805d031239246a18295017605a471b41898932117c0048003099203141ff844102d6050c06e80af013a07ec3718fa3005e020c15d8d4d0c5a1544255408383f61b9482780330312020a15dc03301ba07ec37186eb1fd60bbc0c48d4f1a920a541ce88771a81062615880dd03f61b8c7d1872d0dca413c019801b003a0cbc04082b50302062426882951ca20aec72644d19c721fa470e44c9893200242018003006605ac0a180dd1cb6351419782951c751266004800302860c8a22fc009000605ac0a18409064706d406180dd03f61b8c3e18fa30646) (ReplayFast.packedGroup 6 0xa543c980830296030c019805d00b6019c37186e51f76413c0188d3110e634f2041c14b0066016c1798d2e8103016c02c8329064a02b402e8dd91bd6381c0a587931c1207ec2d386e31f76408c2498df5054e378a017c0050012000c01780810806020c01985510ab2156c2a2805b00b20ca435382a5089a37647028d330186052c0dc837e8107100c01985510ab602b4055805d00b6020c04980bd029606dc0dc8e191bfa37c414a838906ee37a41908714817b024c02d80ad0156017400d8dd91baa37846ef844f0d320a540df81c51a5a374c6e58dd707120ddc0bc832103021c540a181bc8107100c01985510ab6016c02e80831bb237546f08ddf089e11b469680bb1f4a0bc4827851f0dc6019c14a8dd304320ae403f8101048d020e201855100b6030c0a58083024202f4702412180b6113c69c80bd88da0b12041c14b018600cc2a2818d0a51020601785510ab6016c02c8005065200240018c7719121244040819b017a020c61e40bd88da016c02c844f030e32042228c75072e321406f81830a2e10dc3c881708107016c02c8005005e00242ad8551191212442368c77000600e405e818d1916016402d8fa5209e01fc14a8c788103156c2a8805b00b232242488c7700ba31ec226845107c100be02d8059000a0024001805d001a00bc6438c7b08c22d9c34c8503019a020c27884530c0a0a5461e8c7900720ae410c88430ff20204419408380b6001402c802f190e0ca40048b670d32000c28180cd00ba31ec23080ab013a006c14a8c790432020c353812103aa0da41b2820b02f20d7463b8c7509e20c840c181b30a560f7c40e4121800a00bc004800d00b601641948c8716ce1a64001850300ba31ec14a8c790432020c353803f019a11840718c3d0572210c3fc8081098d041637886550491038e04e805b00b2003c0c3809118ea11240d180df190a31dc1ce81b31f51020e066846100b2016c02e8c7b0aba1adc2a98c8909223c7c02c805b00ba31ec05780ad0c5240dc646408187be0f5c339874d04e61a3c39987d90fc612a43ce86dd01c605440dc84d6805f0ffc0048005001a016c00180fb0066101470b8699005e377459980c30a06204c002805b0012101402e8def1c2e000c01981fb0dc60a547dd8de704321c54139867507b2168c347849f0fb6038c07087d4805f1a6402d805d1bde0a542ae8de70432031401785fd0b1a17bc229859d1a6e09cc39b86c4805f031402d805d1bde05ac02c832901560274353838f041608940c081bd1a6d003602d85cd0806101470140058012017c017808108061014002800d01060e7c2aa81210655020e00480810006051c191400d801202040178003028e003407d83ff01050016040800507fe0c9400680030102051c004802f01f60ffc0828083899a020a082c0030102051c0048403005e154419181048243000c04081470012133c0ab410596923962060c4011a1502060018009001a00bc04080fb01ba051408284f1024204b40578059003e03041d08555024a10042308cf30386133c091839d215a33ba092c55500b2342c67881c308da133c1cb812382c20ffc09185fd0c02181445285ef1066167417390668247157424440c1824204b41ff8059090e156c2a88cad099e226c09181a116e2323c28b8ca9088a1fbc060410582420ffc082850e824304b41ff80590d3204842438122810300bc006800900060ffc0408083020b03ec2664083820a143a040c02f001a002402c808110261a6427d8121100a15440b44081801a00bc004800301f60ffc02f805d09e2201459884cf09a6130c347865b0cca1f642e78ee90c0e1ab2017c00d00060edc01780810d32020c0a288130b82020434c800d0006020c0a281b501ba0ffc01980c302560494287412b8106030c001803301021a64006814510260edc06e800907fe13c40ab8b3107ae134c34787db1de6019c2ea86e31016127c2b58580824b13143d8408381021a640068003001200bc0b78125076e020c21c840e8107000c004802f010205bc092805d00661024227812b02ae15442678e471a9a0314041412b80060024006802f010205bc0928699025505be09680810d3200bc1ff800d0012000c192829502de00cc0a3817b025704ac79487a682f7051c01980dd00ba15540ab83d7099e3a6c74188770df905be1ff812d01020c9434c802f076e00340048059081e16943f0816f0aaa342c267874882df0c9414a8059197e02ac04e80e7169e1c6c10686a707060604368845318a104ae06e816f1011049602e8059028e327c655844f188200e43f7812a8183016402e8c9f025a066c2a88b45038611b426780b906420492040c02f07fe000c04080c1028e04b4091412fa15a115a096c059166e0dca092cb6f064e328a091c0591a1a0c946574105820a089a060c00d0ffd020601783b7001a000c06e83ff028a06d404085450182143c3d384c50fc204b42d28f1b0dd2103c019840c818302042a28549044d02060018145001a20242808003028a00344048813001a00241ff805f00ba13c40ab8b31099e134c2e4860700fb1b84356402f800600bc1cd8009028a07c2017c00908c210141ff800d000603ec02c802f010203045b28c410d32143c2248b5b19520e7415e8009080a016402e8c9f019a2d9434c8461001a000c06e83ff007e)))) (q (q (ReplayFast.packedGroup 6 0x161a31fc16f0ea60f8231ec5670be918ee28c89e28c6f1d54389463588fe0f6c85640f581ea04fa319c4311e9d18a621883b708a9189629382468c47182c162429f8436139c3a0829e8c2f15cc2cb46118bf6166a306c60b0c61174e2f185cd84c2166a2e0c0031005148e29184c28503172c2e282810c4d16fe0e581a88b5b026c05282130c950dfe1bf84588b530ed401645918c1622222c6c2030725152625686530a9115ee17c9080825714b4095456f8c1e18c22b5c5cb0b8e120c1fa42a78c020a9a15bc2b71e7d153607d8f468a9714b435645499e82130a29fc005138906261ef81888a6f090c298c66f1e7e3bdc3ed865116d914be75e8ecb0806342a245c52f0a3a122a297cb0b0a3625ea295c9971382235a294c51d128114961b790948a470444287451f8d1215ec33545178a2e2c3c28d897e8a2f146428e89768a1b022c1e8845a89f713ec496851b13ed13ee28c851d125513b64ae851912bd13961db84c289bb03ec79d44d38aee09442ca443d887a1f1a268c27d0af608e2264c9270a3a2792263c0c916ed125e1b78ee5064a1f642a48ee91e79125602a849380a2130a248c6b90c91123e3e88a7c891714644b944898c2a19dc356447385f220b2236c0d10121119e1ef86930fc216d42d5445f85f219fc28544458ada1854110443f8c0e191221ec759062510e62f18648886f02c4105442584860e761ce8ee4882b128c2b0440d894618fa204c1e703c6236a1f6c24307c30be418643db8762191a1ecc2830b9d0ea6239847f0c890e861d487f4873b0be4845439b85be19121ccc47309550e3e0f381e312090e161b082d2845f08bc349437fa15a11cc22d41b7836e25821bbc1e711a50d2e0f1832486870f443ba432f80062262195c00310f90c961b787c08647000c44a42f3804e00a415780b521590bbe0e8837c858b19ec1b786ae85870ecc85642bf89461adc32242bd8ada19c441642a98ce21d9452e42a78792174a152c0d9095509c63ee869484df1cec856424b8f7a09263e68630848f19dc30786ac847b182c30a8aec846f182c30a8a02845f1d2c3ed42258162084a110c3df0b55087e305807c81c7038c57742158baa1652106c60b06f507ee30787e683eb071c05b41f38c1e01f20f8c003108d07be12d859a83c319bc77b41bd9f620b4a0dbc1e511ed06862ee85c8833b07b446641978142027c157802702f1063616c8626819f031c06741898cee1a5a0c3c3990ef5039e24380e6830700ec362417b81a21be20b8c0c917a105be1b78f3c817702ec80f416982fa00a47b580b3215a0744000401f815a006c0558eed00b6016419482d501ca017c208801f015e42b420a84670a4a108c2a184c5037600047bb82ed0dee0e020b0c3651415055e2f5842e825b12042718412825719e4356412581a21b7a091c6670b950316062800a80d326dc034400b80161e3a090c48501ef076429f40e98d161a241fc40e7880a0afa071c60f0c162baa06fc66b074e02f62bd802c80fb19bc03e409387461c0a041c6b90c890206117843e80ff03dc776406788fa14fa020c36900731adc39e40318c4602d4312402f843209c4125851f0e6500360278090801301242128072800b19c42b28aa90d21000e02d8059000a0ca400483ff015602740178031000600e463b816b064a039c38d820d001a0e0c0c08b67052a31e435386d108a630f201cc3ff00b6016419480af013a0104202803900b60164194800d1bba114c07386a680730ffc02d8059065202bc04e8039008312ac19286ff1bc100e6202805b015602746ee8e171a6e05ac14a871b041a379c1c181810da1000e018802f00b60014004800301f60ffc0ee8039006610140a58041035e019c1798d3680cf016c02c8329015e027402f805d169a12ac35386ff0c7234ec6f98e1b0b9206342d3882880830ffc201805b00b20ca4057809d008212ac22786ff1c0d01060a580c3080a016c05780ab001a1124709846703f61b8c17881b90a7e385201cc003000a016c02c8041187a06340ee8031005e03ec1ff80af013a06bc0ce8c870956016402d83290071010602c800500b600c401780030082321c1cd8067031e2082033c059000a016c02e8c7b001200bc0188041190e2d9c34c800d06520e6c45e80cb08c202bc0568453011e1a9c41b8067117618bc1728c8d11060e3414a8c7f0c5231e40db859d16ed019e06581dd0c5a1b5424881b70fd9010602c805b06520ffc057809d095600e637f8c8a806300bc002800900060ffc05780ab00b601645bf8031076e100c02085cd18ee322c3c98c8d019211bc01c8187088a31d464280df030606cc7d385170a7e322201cc05900b631dc03f8c3c806300bc5bf805b00b200140048003006231dc6408067190e113c2208c3d190a00e4233807f96e210f463a406780b2001402d805d18f60024001846116ce0e6c065829518f200fc10c8067187a061c0718c7506d2060c41040678736000c0c682b901d20672018cb7f00b603ec01984050062385c14a8de71bba2ccc061907f0dc61b948278fbb00b601746f7821904e60f640338d37030e374406f887680cf063403f40318066016c02c832907fe02bc04e84ab064a18b4040844f0062378469682950176374c15c87a90d8900c61ff805b089e00cc061814b0062085469d4031889e) (ReplayFast.packedGroup 6 0xae408280be848f0b7c313422786c606aa0b4cdc3080a36e20acc16905a903be0778158842b075c0a041cf84360acc7b640f381e6073a0f5c141027e027c009807281db11ec1d580ec83b715cc10a41c78bfe076a0d0c0ef027d015602a826a832b182c124895a82f3071406684631ecd05ae2b3853d0b721f442c1414386c203ae35c839280d3092c2f9401d80aa1d0a00dc67b0ec23cf2007c195038e05e400d87448017089c437805f00ba016c00e880f1dce1f64774800f0a4e425403e836b0c0e002c42283450cce173c428848910a5002e007886f003a203c3fc87fb0a4e3b9c3ec879d0016194c79a400f901e007405780ab0a8221bc0f581a1001e050c0b2816b069a1fbc034400f803a203c11381eb034221bc77387d91dd21a3405780ab0a82143c293824701d601f4431835d0c0e003a0d0c86f0d1a02bc055854108de0d241a6871b0a1e000c02f805d00b2149c03e86070342221c401880c88df000c3f7885b10c201f430381a081d73b9c3ec879d1dd21f6c3aa867300be017402d8527212a01f41b586070c360d1417b846f0b4e2d0c37b8e0f09aa109c0e084b31d96031c7f88147061d01a63fb800300ba016c02c852700fa03ac6f88e4719a201a46cd40eb80be016c2d386f71cc6383c6db8069818603ac019806883d70074407886f1dce1f6477482f90a4a07ac005446f80be017402d8e951be2167c265850a83d70d5c402400b803a21bc407852700fa181c1908ee70fb23ba4001868d015e02ac2a0805f00b60164287835d0016068440682471022003e2f5800e8343017c02e81a080173b9c3ec852700fa1f8c2ec86dd0eae19cc09383311912383c3fa846f00161f9c0f5854e901f21bc28c889a9017016c5a2880b1b0e05246b7480b828e052c6ef48098cf21d8484a48078a3a21ba402c5070655200e03e81ed1c8e398c656846f0fea0312342c68d06b9089e342886f044e017c02e807d0c0e200c2e4851900061774446480380fa1464457861511651bde02f805919fa169c68946858d0a1bda400c3c709851ff62a386308ff3141c0f847f78c0e01f23fac5a700f91e162018ebe844f1a1400ec86f000621e411385050a4e222a007c05900ba0a6c007801d0f0a1f342fd826a8fdf149c42e46858fde1a14279832e8fdf1a1c00187ef09e6224a3f7c68b0fde000c33684f310b60be43fa854d09991fd627983b700060f3c00288908fdf13cc0f847eb8d721c323f4c147028a32ba3f3c0c7019605423efc461019d1f562ee85ca84670be411983308fa318f411d829d05951f362ff87848f9719ac25f831e8f93017c02e805b0d121e0433383448f8b033424c47a38bb61e8a398c08f0e610fbe2ee83ee892317ac24845d38bf6174a3bfc6bb1f0d060e300877e817f02fc0c1417b871605ea3bbc6030eed1f0e79280008f7f011c03947b98b26134c1df47b186ca3bba3d7c3650d4d0dd606c83748f5708ec2c447a982023d1a3d3c573138d165605880b30c4d02b62fd85e3015a0d9c12f85950cce1d9a3cbc5fb0d6e1dee2518648815b1e442fd85e309a61e5c1e787930b36164c11d86650cce1964261810d0f3600b402d80ab015a0df43d2877a8f3701d403d84588e331e6c38c84548f4b0a241a246f980ee01d404d80a50df11e8e31086428f2f178c2fd86b91e623d4a3cac689050615aa3c9c5751fb91e462fd83d30ba51e3e1b18207035d1e1e0ec837c8f031a242e5477b83e20cbc001839d10b51c561e987148b5b26b408885ac8eef15dc12985948ecb18841574225814208923a8c4bb0769042e1b381af0356042c3a842f585ea0b723b1c4871db91d4e1e284b709851d4603b802c8e8701ec3a1474986de26323a3c0010da60f923a0c5c90dd210ca0e7c1cf02790bd64dc82f5056a0faa156c2290559007e00f81ab035e01dc3a080f11f6e014c0008743874a00b216bc2d7055d1b4e4dc86d28e8300ac0138eed1f3e02cc39fd0ad00011b6636c830c8937027c24d41c985be18aa0bbc1770352072407c473d8cf61e0239dc7190c3a190a39cc6890e4e19aa382c70514d51cde54e8527150d1cb61d187288e573b3c5ac8ed68e530c04181802c8e2b0d9c1e287148e4f0c14183802c8e4b1d8c000471582321c4e534831f060200b2388caaf0c2a2aaa257c4af0a5a3d0a387c08f08ad1c2610c87268e0b0dbc50c413982721e1a364c66f0d911c0605180b304251bf617c8a0e8df3084c0d346f790de149c4344085810a06aa1f3c3e708ad1bce1b7837a8dd73bcc53e46e98d0e171a370ce03190210146ff46df944a23e40938aba8daf000c41845f9853a17e236ac62f0da917e621885f88da30e8c1fc46cf8ace17ca26bc67909ad1b2e29686ca8d9b08341b583928d9712bc79942218c120882124cef304911b2633c867b146d0f9e23e83e687430dbc1d082c48937028c2a140b7894a126c05b46bf8d0e19ac05ec579017902662fe83c701311ac625b86c089af1e7477484af0a5a135c358811f16a112462fe84a1092109c684a82710fe517b62f687c68b0f1afc79c8313061a03ec328858709851b1677186c18782130a34cc24f04ba00b21f7c689050615e41f785ca8d2f17f422d467f819a3db2120c53d048119de33b869488e719d423946779dea256a32ac9c90f95191e1b78a388117022c0d74587876e)) (q (ReplayFast.packedGroup 6 0x148403e432380ba017c19185c90c0e0dec02e805f0b920cac1b587c90c0e1bcc42c43238bba0b160018866857b078c41a416f869a000c283816f06b622620b7c507058a05bc283800310b60af42f1805d00b215ec14d42bd85f219d4001805d00b22244348839d0fb608ec3aa829b0bb6224c191848f0b3e0af20b7c50702de0b161a981f082df000c283885b0cea0cac44b888f11221a443ec87571dd21f8436d868d00ba016417c8531047608fc174829b0bde1674162863102de184c39e85f31e4d0b1633a832b0d221f64774862f0589223e2838003112e0cac447825b05ca1b5a447c0030a0e216c1a981f105f219d47a3888d81f600f23eac6650cb6017c02e87d491130da4047860505a516262798588864f0c9c3e048878a0213d4005488398ee100c6ed48818bfe1eba403c4ff10dd0cae195886f0a322202195c4ff06551e1627f88068b1313fc005408584060212272c4e50b11039e0738d0d0f0a3b323fbc75d1d65039e07387f719fd04a630081288be33acc75685f11d3d21fe85382ca83eb01dc0fa486b9dc6130a0dac66510d5047e08f81b50366070c712487d8d221f6c3de82b30be90cfe19f866a8d3319a425b84b90d32030a006c457001a115243cc08f0c0a0dfa43bc3af0b9d0cb6196838690eb146c4fe47dd83a63daa3bbc9490202239232ac51d13a918461b484f10ded10e612d86110c821ddc21c844f0ca90e6e1cd837c8edf093412c802c8ed70e1c3b787710eaa1f743b548738a3a24d2435c0f9017920be417891290d33a1c7ea8e9e90cb36243f48de0832f065c164437786ee2b244bd81e3120d11be333865d0cc619a411a90a708de171a2c6c109022600b221cc5fb0871155e1b1858c839b07342ab41ef8c0a07ba131c36504c50bd67da82f4891317f4244418d88fe06321c2c5ff070910a62148804848f195c32f80310b96120c79282470001218e2ff82d290c319cc233401f8d3e007a365c6790d95147e182851e875b0e8c1d640938866024c22b485f822e043405e437786ee07940f6896286ef0ddc47c48578bfe3bfa41ac1271069214e25a84ee90a308a423745e78d062e341448798877f179c1df484f8866059a423c57303050f26200884683df0f242f381ee909b0a242b54849896e00a436044158d6e1052423c5650b551d763ae8b2d0c2a2cba3aec60b0c1e2caa32ac46f05910926305824914f917ae32a8630865b1d74196458384863bcc3aa85eb0b05211635c8816861308c4184478785be0764422878706c63edc0d745a9822e13042d4478785be1e1a422c22706f90056014857d1e6e005408e483388fa20ca396c05f0e590ebe1d783f4886f028421b45c38c1618f2143ca7103da296a132c5c308c20a1a108c09b014a0842119c77304ca08ca421c36504ca1c4a31bc101029a18dc79d4841875e0fe241fc7290e7e19aa402c16310091ee62fe87828b9b12d425b8794877f1ee42698773077e173241ec6b90bfe192241cc3650e2520de1e884c28ed3078c3b448358d2a053436e87e290670e9485648318d4a2b52014c029002e0472417c98502022812416c3c70a1d20a6400850e9047074c7764767878e116a3a6c9b30a3226c238fc2f90f5119b63048630862341cc1be42338c06166201ac687006a29fa061c3670ecd00d641186870d0619b432d859d105223ac0938ee70fb61f8c3aa86dd0e9a130c29180fb02320ffc0a6814f13aa030c17c82330622086401a871e90531a1c341865b0a0e148c3a6c3b715321d341e78a94904f03247b24825876e10c439847ab876e1eaa411c689141d098e131811b063d1b16362802c9043115422c881f81a60242387c6050e1d076e301825b03b50bc623181c505e1207646e836f11c5205e1b1839282e705cc25545c3880a031a0b8cf2102e116f62de85c30cd520561d783f684f309e47bf8b168a7311ac29c413d83ae04f2063c0c700d50ec623e83b08b4f12d42d348138bfe1872408ca6306de2842274ca6506de284a26fc4e909be19aa3a4c74913350eb61d684c2901f074407c480d86de283a402c0d70f7d200e1b78a088ff3078c1d047f7880a100467a40118022008c3fb826a8f4f18043d3410b8c021fe2012c07500f222c200cc01900ea0094008802310062034085881f0a322012406c84b0a32264442748059322208a401c51d0a36264445547fb80ea01dc11347f9879e1e6a3fbc36912311fd61b3811913591fbe456851b104d0416082816e8fcf01d403c86a10d460b423e8c65d0cce17122cdc3cf0b351e3614785ca824719740914765805600a41844761850617fc2ed829b069a011416982c90d46192432080d70eca0054039403d879e00f40c1474d8ce6123a37bc6f70e372a2428e894c8def146c28c894e8ca7116c22b83b708621e32276c4ed0a3a146c55e42538aee094c0c1462784b6060a30ec36504ae0b2a07fc2fd01fe0c3a30dc4310d9d17ce0e1874c8b0b3bcc5b686510b0917ae328830c8bb3118c06745b98d120d122d3c4ef09e618721d8c3b12159167e1db85488a9f17542a0c573037f18047a941b3837606cc0df8dde8a7b0bec18745278d4a06aa26ac73f074a0002265c60b0be902fe399904f017d12ce300859a8913128c22a437580f20b641ba446f85b20aba15cc47507f5092e32984d8820b2cf43da403b8076) (q (ReplayFast.packedGroup 6 0xcc410c82730e6612a42b884b10a15202e30586f28c47276c31189e690131a8435182ca90030464210880084d3046402c8255898609a412a480796462c8430a86f29007146c51f47ff948e14744a147ed925e14744ff47e592fa146c58647df8cb6199414047d585f2285a0a7c811051a2074367814f02a6078c36f441b8bfe095c4098799214e106c2e48f050c721eba3ccc87f05350f2e3388798877b0f2c1de816e87030e744f240a18142027c101838110891f260f188de8f830f3c25947ab86ca17fc409825708560b4c14d835300891e663398675146510e62ff843884ab0954062478584fa03123bdc68d050d1dde5688471949a0ac42384775893615823b9c88110261dbe7ab80008e8b011414d4743952a1f040f688ec892f258424b89788e7b24f428e8a428e7316541c0461f889e007c130447186de1fb43798471064a06e4413459b8c3e0fcc2e4456b8c06096c2cd43c38aea0f0c3d943a38ae61e641d1856a84a312e412841e9825204340f442618d763bea128c26104a200b2394c5750aee043a37dc65906890e261c486fa8e4f16342b0462186ce1e0a242c0b3090a3dbc2b042f585ea0002142c6890c420a142e347238c3e0fcc2e24715878e000a023c0470985043e08d810e881b1adc2fe840c8d7f1adc35f471388ea0eba0bec0f102f91c1e33480e107961dd2087c10f00591b96086800284e309c455c46e395ce146457146d794f60a1e14385be8d7f17f43bd4287850e184e538851914dd0a1e14386130dae081c35f87ec8daf0dac31b45f38fea1082143c6130be6282452d86d714e209c453684f711ca0a1c3e046d794b60c943f681dd0d7d1b161b487228d7f148420a4699824e2022309c61314f5006e093852d0035184e34c86131412273c33a82f91e8e173428187768d33184c53989cf0a6e14c4005899c8cef130c3d581068c2729e41a885f30c2518de35d8207102d186e305816a8c27083453b45f39006296a2f4c51d13d5176625a83268b9b252428e8a7081f303e441b802c8b8324dc28d8a288b7f252428d8a6e8b5301cc14d43238cd2199c36088370645168e3358635097a11522c6c0a30166082a2c4ceed044d15ee00583e088e70edc2a484728a9b0d0c162453b8cee276a04ec3690139149e33285cc89f31994334887688c310b402281ae884f029405880b303a2072c10284510a4d10960e885be8007000c43541f5800607d20dac003036910860018698877f000c3b743bb800616321cbc00310bd0dd600185a8865f000c421432b800620e2119c003046508160018204817b000c05e432780061afa191c003107d0076001801c858b000c362426580061ce2110c0030ee507c6001837483d3000c1df41df80061d0a0b7c0030e5105460018714816f000c05b410780061c4a070c0030e4d037e00180de819f000c3a240c780061c1a016c003005903160018ee2815f181c30d404f809e0492055c2010f410276302808f05a1025604781ac80d71a1c2874007811e218a001c00706b2000a02fc4031d1501762b6822080670e5c1dd400b84762222001c00300ba1622001c00b065e13c4281805d000e000c2e081f1111600cc1a4885a80673b9c3ec87570ce6000c00386bb05f21c7c0938681103600cc1b5881680bb0d44003400b800e000c197834906a2216c00581f10cea12d417c854d0006001c1a4885b0cea0d5c2e0835103e21c7c40d84c300ba0f3c4448891084a1b5a02ec00700060d2442d83510af607c202dc5f3063d016608c873c806f100c7304033800e077410386371035001e0b787ff058a13fc195886f03da02ac0b7809d0426001c3c2803700b600cc02f805916f6329a019c86f065607b401b816f00161e1402d8033000e02ac04e8213015e133c29d880a806700cc003861306560d1c193885c806f13cc1624033800e1e140b78003065602ac04e805f00ba01640f4886f042607b47218c9f028e35ec0198e450982390401b839704ca131402dc119001500ce055816f013a084c02e82c5084e3922003c32b00d6184c04a86710d261f8c36e805d00b601640038c7b00be37b40b78003015602746ea814d0426404401985450fbe37ba04ac05d00b601640038c7b00be37b40b780030156027404a81df1baa1f8c10990110dba15146f7814d08c200cc0674095865601ae07082c4800f0cac16280e1018a02540a880c70f0a060400181df0fb61f8c3aa86dd029a00cc03586e30dca3eec48d827704e6001c10c83e1020d077e1918613058a3b9c27988a2818b0544063816f000602ac04e805f00b6077c0f48213018a376a0f4c4ff0589077e195800303d2077c56e4151818e0cac16280e10c260b14191816f0156027402d805902a231dc2f482130fca13e477388a2818f0b1419580c701c307b440340c78c2619c434987e30dba05bc00180ab013a017c02d814d02a200cc0638ddb042640442aa85450bb1031e30986710d261f8c36e814d02a2168c01980fb0c261a4c3ec878503020b140b780030156027402d84ff0b12084c1858de1084e10846ee84c3018e12b4372850b123603840834613858a184c27f8b8310dd176670685d91c1d1e1640c878505891cf606185f38cd2130a191c3230be60cbc309c355110d17ce40384f306461514005851d0faa0d5441581191001167e12b80c286b7) (ReplayFast.packedGroup 6 0x97c0a84467800a2c8c17289c2807f27b447e803f15bd092e1e5868f0fb21e743ab88f90dbe2aec56983df0496136426d864f0d56119a2cfc0af0d1a12b41ae451393e611cc57e44e984b62222264c623140500fe3ed87550fb20f8401f8f3a896715ec4ed44ad8fea0c0c2cf40af8d1a02bc1ae447b879e11c62f184b288d70e741af845f847622321b6c3cf06d910fe2f1879686db1f6c3aa87d90a92117a119c39d007e0d7a057c0af0447097c0c4c18302161ca401e40af8d1a143c11184290796062450a82330d6e02bc50d8a21144628742b384670c0e0d2e25185fd0c8902be1e5868f142a24cc3ed87bd1de60d2c3bd856d0d6e02bc51884a30bfa10fc43040af94fa0edc35b84a30bfa1224057864486972384274876884670f2c34787e10db616d43ed8ef30ef60fec53e82330696288c1e48a2686970f2c34787e10b6a1b6c3ed8ef314fa146c1a583c9147d0d2e4ca82e514a508ce4a1893900ba24fa0c4c22308520624119846b0a36297a119c77b08d608cc1a588ec84670f2c34787db08d61ef4779895b0772146c474876906da08cc3a4446b92a61dec2b6894b0c2a21821e9c61508cd08ce17182b30eb618f423585128313088c21483cb0d1e1f643ce818904662ad455d8ad3159e1b7c1ef800509b613641db8521095a073420a8fd7098508ce4aa88f107961a3c3ec879d0d1a078c36b8aa715422a1400283df024e20d41db84d901f612b42614189844610a41e5868f0ef606244d382e5155906263f085b515762b4c567818915ad088e346835d04461a34119850e848f1bfc22a42338bfe095c1b282d30d6e1e0c1bc80010ee6406a111c68d06ba088c0b0c25b04660f141e984c102c108ce1b28a690466046c02d42238d1a0d743bd84290d1a0f2c34787e10b6a088c1fd82470a1d0fee5268a491496017451842478ef61a342f783cb0d1e1f842da87db1de6091c1c7ca5114aa28d40c4c5650311088e34682230a1d06de264838f036e2b1a111c77b0852088c1e5868f0fc216d455083fb159a2b4402e8ab887f7202c238422384ae1dec214868d0bde0f2c34787db1de6088c123ca7d076e095c1b2805b02360af4302807302ba091a1e4c609079219b2111c36514d204fc3bd868d0bde0f2c347822315762b4c36f83df000a38441db83fb08f60ae40b3422386ca088c594890f13022c1400281e3076e20d407d805a84471f6477485dd044624322eec5dd024e2e743d885590c5e385a2eec7d91dd2088c58144398bc610e2003c369000d02161b0808482a30544134c7f504d10736251869681b303640e645818d3e1a741694375897e0dd2197c5d10bcd05860b0832e8ad319d438f423382c208ca02ec67d00b914ae29b89a689cb256c07ec3b70476027201fc03f05f203f204ec09d0bf21cc21dcc3b90ad21602264c96111a207b44bc4409881214743e44409927607b4467419d899210240ce892c88e71a543ed87551de6159c2398a7c885f14ac48f442980321a12210c5d50c2d0c9e4a0896d0a4a25ea0a8c7f502a10c8e32d84f880330d4c00c42bd8c0a02241694263802e014e046805306fd05fe7618ed1080634520a7cec11d9e100c68840259d5633ac2018ea680330d4400c814f068e0de425a868706ca095c5348605004a1084181817f04c602f42ec87c30645053e0a785db00320d1c302802503b6177412b842106060d94534860505a6023405e817f11120d9418f80fb0cde1a3434887db0f7a0a741bc86050a1e130419386570336115421882bd155a1d6c3bb42bd8bee2854542895511e20af4533441b8a362552193c31f097e0c8c3e5843300010c0e3348302864719ac3b785ce850f42b422a41cf8d4218720a7c3510032053c0e7424789e2066c22a843301cd073e2108605004a0d9412b81cf068e076c346828714d20de4191805b02360c5c05e841b096a091c193441b897e143c20d87410002066c22a442184ae429c0bf441b8e5e01cc0ae819b0b76039a191c605004a095c1e083d109820caa123c2470dd1073e2ff816f8f32055e02282d2829f0d4400c834706ca095c27981db0d1a0de433783c700b6016407d84ff02ae1af4409841b0132429c14d864308620184303868f0fb61f8c3de86dd029e0dea0abc36504ae29a43028025078e016c08d80bd0f62195c000815d1e4a10a42174019803217543d34019868e0d4c1a88019039e176c35f401982de073c18580190d1a055c08c84211051055e0b7868d0a1e073c2fe83c70942026422d906d1e4a055a0b7c30b039e05bc00cc09b014a084c00c416f8dee046425a81cf0bb60de434386950fb63bcc0b786670e460c8a0b7c0c309ca05ba2a6c8110e85073e0e7866f0d221f6c7798aa30a9a1fd408c842109860edc53e8aac8a9b255c28d8a9086031fd408c80c3084229a4180854c877b01641de80c2839f0d1c0e744e584760c7427241cf86a2073c53382e5134d0b9e28e8ac8839f3cfc3ed87bd0cde083430588110e9218f417387d705ca073a087c6690d82043a3c6c9170a36267a379c9150a3a264a0b7ca950a322a2a087c301021e20dc0b745298a522912181c30106060c5c41b86c1005918be31786f28497049c1258680885f17743c6842e8ae31fd4400450b89fe1bda198c2070f1e03c411340fd81fa0cc2258c9510a3a2a52198c757024e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c14482ad035e05dc109872f056b17c415a4327871e0c9c63844a799d62cd4728449799d639440a58da4851b0d541a8828c80b30d541a88295051a0d9c02c847308111116018801906f211121d2c3a5088220cc39390ac88e7006443d4247848e244215ac2b510d10e661cc8458888b1c14222446791063762230c2b5137a3ac222fcceb1d5e101475544458bde1fda16ec351003107960f281e315950ad674f82b51aad0a3600c851683cf24240f388fa824f29640938b06830b0064382415986f20aac0ac837305ba0614146406b8d0601aa123c247122510ae4c2851b163910a62008ec284d33b441348d14884f100c73e44198c6e0b7c038440989820c0e181831e87f739ac2028e6487a7112417982ce871f2cd4432429f871e0a7c20184071d510e3e7528ce1080a3a8a1c0c67b04510dde0ec8426864f1fa4645429f99c6100467341898312260a11ec6e1053e163c64140e3847a038a173c77b11fd030667980c119f9017e02f82e6864b32ec65f840119710b9e1738cce85bf0b7c39c42e799921004665405f80be101c2028e8880bf017c749429f880e100c7064271863a130c1d6865b0cca21341fc4269880a3b62129c41907fa100420842478d9208a630585ea844319e422241d3816a41a20c4c51b1635034e01e810b079e18043a9837f009a000c12980910146034c8568f2c82a33bcc3de8a7d0c521b3a08ac66f0c1621f203cc5ff00f1007644483cd00da1c3c11482f3003901e614185db0e8a0b4a00cc1d3003201e2084c10b007a060c0848113044101e65068519141d006603c801902a2042c08a818882a305444ed86750d221f6c3aa83e104760be47a380fb007a01e6123815100f2276c2958aa080f3054403c801904d209c4281846084e313dc28186750d221f64774832684d3258c28182e684cf00f41e7825304ce000a03cc1510cea1a3c3ed875500320d4c259407580f201d4168425f8ace1394247415182a213dc00c4251853e1d6a0a8c151048f0d4c00c41518032140c1238151003213ec1e7810b0d1a04442838523007a1ac4128424788d60542055c1110155063e43a893082a30064281824702a2097c3f686750d221f6c3aa8f3b04d225e40c7832484d3147424b425f88e613ea12ac5e91251091e0a880190a0619d434887db1de6097c12386750d221f6477485251529091e239820d93aa14644e9415182a2074e281801883130f3c12a818882a30544276416183a640a20a8c0190a0600640a8811102c20f3c01e826904760e020b0c111079e00f4134823b073a18ea0a8c6750d1e1f6c3de87551de60544563856714fa256c1db823b00b202741e9415182a2204413841518cea11cc3eb848f04760edc28c805913c5046e3aa857a81fb045c0868220807f00f40c18117021a042c110401986ee2854106868504460ddc0a88019071e00fc37982e50ffd00fe342801906ee054401f86950fb63bcc3de873d0de617f453e895b096a0edc15984c30eb6046c218845908aa129c04840198d0a058407e868504ae006401f86110d1a181430e82d3085613cc2f7874481fb1a541bb8151007e1a141c7801901fa083c3ed87bd1de6204c14e86110bfe095c169873d081213cc53e875b0f5601141db843106e6091a1c7c873143d05461bb868502a2092c1db8695170a2842106c4f1007d05e6305820d0b2205e43184377807e13c41c7846706ee0e3c33a868f0fb63bcc01f845f07f60e3c33a868f0fb61d5401f89db1e7603ec21443fb871e132400c815107f513261c786750d1e1f6c3aa84b288cf0e3c01f84f11592146456144618a3a2a6222fc4b502a22a8412587f502320d9c1a183c10ced10a64d383ed16b62a821bbc37706490fee12583b715420014553438f871e088c34240fd83de03f21e9c9e507da26ba1c7c03f09e21a1437b838f1dca1f6c779803f049613c41db8a7d0a990e3e01f838f09e213b21c7c6750d1e1f6c779824b076e29f4531436d80e2000207ec5e30f5502be2b380fc807f02bc01f868d0ae20d7212fca8114fa097c1db824b8be63d82119c41b151d02be285803f815e1a3401f877b02a20d7201fc03f0d1a08cc1ae40fd81fa29f2119c0af08520f2c34787e10b6a1f6c779868d0be604641b3815109860edc368850f08c208cc1258a7d146217741fd424b8fc216d451a8a4b07be136c1c74233949229f4528403f815e08cc125803f13c22ad41ce835f08e608ec07d803d156500fe3468429015e167c119824b07961a3c01f83d30ef602b42b6836d13120b944f743d387961a3c3ed8755136a276c29b839d1e76117c574403f807e2baa125c1510ef508ce0578429079608cc12586850d1e1f6c77985f30232054426183b714fa2b3455c856d07a508ce346823306b9097e23989d08467097c119859f015e10a41e5868f0fb63bcc3f0868d0be604641b3815109860edc368850f14fa118423385dd1501119e2da846700ba201a233c9bb05ca2c02119c25f015e10a41e5868f0d1a119c11980ad04661a3c3ed875509920f8422f8f3a89931f6477484c884671a3c3ec8513046611cc4ec4233921608cc50044678fb63bcc2f9811902a2130c1db8a7d153d097e2cf80af08521a341ae868d0be604641b384c3076e1b442878461154e0544233825f0bbb0f7c26dc4110f71097e0028afe82a3) (ReplayFast.packedGroup 6 0x1a3406f836300fe00d4337868f0fb63bcc01982090bfa1ae453e8efd076e12442914035884a20b411340338d1a19bc34787db1de603ec1048a7d076e037c3fd80330fae08ec0e48035071a19bc34787db04121f6477487e10db6037c1b183830a3206242c1817902d107261cb8117021a0b7c4dc81c905b61e14184866a8393171c2e781c90dda03120e4c41d0a4500ce0e980df06c6072400286b900e21c32002c66f0d1e08a41c180050cde1a3c3ed8ef30066021a113c227035101fe33780df06c6044421281a900fe130c1db868f0fb6123c10441f184fa173a019c0430aca0f2c3f086db0b6a1f6c10482470c120f2433681f10b56033401982eb1fd61df2123c7db1352160c4ee42298fb627642c189a4844f01fc261420993b6160c4d341f18f7a160c159863d13b5071e14a883d03e21f320a1c08f044e050c3a783cc831f1f6c7798a7d076e1f8436d87bd0d9e18c4218848708aa1a841c940d781ae3d320c5c6570d4d021e4ad852b13b5020e1038415094617f438b80830c6e031c043878682d7176c0ae40df81be0062093c60702a1037e006866f0316123c1db820906c23cfc3f086050c3605ac09383610d763bc426180fb01be0d7c0c7416b9e7e1f6c779818b12b608ec10483610c0a1ef43f086b9038e05ac14e86070eb610c41b6870c831700340c5848a84271464547418b93b6255410483611e7e1f6c3aa86bb0a3628f479d818b05423bba104c00d042608241c1851b043a26fc111cf3f0fb63bcc4ad85670fc21b6c3de89a9130e182c265823f0cfe18c210ecf3f0fb63bcc29b89db0ace256c08a89dc842700341094209801a0824109821d0a3a268210ec5370ca908262fe84a30412181c0414209894617f479f87db0eaa01f40a8852113b6105429b8209085d084e48b853712490806141857c81f31ac407c41e7821a0dd2051c0a30909079600686ee839f1a841bb41b5873a29120d8c759043903f633280fd098506ae35d856109e2126a0d0c207066216220c4c6cd13f906161db876282d30a2c50b41598d4e06bc10086bc827f0f6c3984135874e04d209ec13d068904d61158720825b199c0da41278fca147428c8974823304d440787a4821f0bbc37a81aa820f2ccc5a5409186fe012c40f809108aa028c16141058cda18cc15440df9006250a006c34706a200341aa8184801b037c1a88379001a04142fe86b70c420aac25181b0820b0d5416e8105128a146c5204105821e041c1aa82dd001a037c4ac81e30742181c0828710821f0d4c1aa82dd11e9041e1a8835505ba29aa082c5db0819037e1a8835500322a741a883550032146454940c3901a298205fc6471579016e0f2805b03da25fa040c16918e1016e47d81e512c900de166839f080e00da02cc5fd09421d9a006c22306a20d54239805904ba093c18e8715001901661a88355001a11cc1de835100320d5400684ff0a2d00361aa8351088a0d4c1aa83510b3a003414c804505260a3c00c83790e0a3a1c73b80bf1aad003600684ad00b60164006836706a60d541a880c301be26b42f984f100320de436b870505560204181824f04ba0a2418a82ad135a0f041628177028203e422f82ab0b3a16ec21988f5094e2bec15a40df82320032061c00d06ce0a541804081889e11342af81ae80b7092c00640259e4a1cc2006c0c3001a0094227808104ae0d9406f805b08de0c7a06fc36504ae11341684081801a0094227835106aa0b74061805909e2156c2a8844d06f21c140ac819b06320a6c040846080b71304012c00d06a20d541a982dd020a016406184f100b6130c06f83790e0a009206fc317063a0d541a883790e0a0aac06f405b8cb6199425b87030fbe11e42e2400d86a20d541a982dd020a0164061800d04ae0d9402d84c109e20c7c32e866708de041c3e882810e5e073c2424107820e1a843cc405b801a016427880c3109e039a006c05905ba030c1a9835506a2041402d84f106f21c1422f84330826041c05186a10019041e09687270825016e1a8835506a60b740828059018613c40738271020e016c1d686a307ea1204393410780b213c4061835106aa0d4c16e810501ce10cc1bc800104e20c5c25f80de820b0b9c5798969156e28bc578860b0ff1037e2de829a818701641a9835506a20a5414880c305ba037c1db84f1020a121c0c487050d92043c124842a820b13c4358847307a2041c19586a50d460e94006845701a21dd206fc3790e0a0aac27886d70986016c25c86a3027e062409385b3053e037c24386c90209049e332865b09f2173c240858d08ea1582061c29500b20d441aa8353062e0c6c27884c103420de436b80190e0a0aac093829f090e091c36480c2820b08a408240c386f20064382829f0ab60aac0cd8559090e110c3d880c2824f16bc2db87ca820b049c48940df9bf231fc2018dfa8187006406f8467020a030c4c281e315b5030e00c82290186144458d40df8032049c06f8229137a0b9456c410f964e08a459241059c02382c2018c8481bf049c061cf2b0c162b644c18a5703c6041205fc219017e09ca02cc35500b20d44222406b83ce235202cc05905320a4c147828d0186092c3fa812300921cb202cc35506a201641bc828d00321c141aa83510d7a0d9c15586a706a601ac2f987f5049604642ce83430812043c3d8844708a6)) (q (ReplayFast.packedGroup 6 0xc2c124825b03b6180c01786bb030604243e0803d1092199c32c8052849713a4124c349048e29e452d82e51339038e371824714f23cfc3f086db0a9e038c03e86310a8e006a123c43f069e02b42e641f394e607cc0df85c083e7178c2f285d514f228bc5168f3f03e61f8436d8247126e3cfc3f086db0c1e0dec0f9856f0a3a0722123c52109d2263c172856f1436121c2a3877f1455090635a802e846f1a0c2e883a30b2d06ae2fd81aa84530c9c19c8496830f156c0c3401b8186153c00d4227869a143a00dc0c3152e089c54d85e300362a74338868f0fb61d543e0823b001a275418980fb0251089e00d8a9d018619c434787e10db618041e781051531030e54a801b153a00344ea80c3129e146c54440c38a6e1a544d087db1de6222411d895b1531006e00689d5069e14241ac84f50dfa23ac5078a7f0186006c54442238a0600a210ece651cb6100c6574189831226620e4c463019a0722109c349000902a62ba8598814f029c054862a8313062452740698c16181403441bf837e0f3c08580fc841312947a641f18c160ada0f7c3ff0f72128c2788489039a10cc022825283d300ac00b826a83cf003408e41d582c61efa06cc0d90d7210ea034c567011e194c243806883a7182c3fe8590839f222442883cc831f0f9c3938830805f096c3e081a10c063c7412d81090bca076c0e78aab03de06841518611150e00bc1ef8a7a805f10e40e786270bca076c30185750b16096c0f781a105461c640c7875d0c222a1c55585630afe074c33e85ab0f6e1eec3aa85d7005d063e21c86270b16096c0c7402f801a3aec740829905220d740218d011d320c84363802f0a9213620e9c60309d2189c2ba858b03a610e40f785e5039e076c38c81d50eba00c473341d58b1a156c14341d38bca07bc0e986110a1d073e30181d50c22073a0eac6270aea196433385e503de096c274843903b606843018109007a143c0ea80538d2a1f6477480190cde079c00686af06d60a441a2805301dd079e82686152095074e30181cf8d4e068630186610cae197c331869f03b610e412d8031034201c4000844905a507261789032836b1ae442b41ab815a17840f441a98cf2182c2a541a18b321a74335418f884200c20adc46308d23b52099ced108523b62087c133079903ae1fd8cae802301643448010813314c429d401180b215fc34685fd0022199404c879b01370e5c2614099876e1a342bf80590022158c42a40118bb60d24141828501321e042e383c707a20f0424187950a4e13dc00882650d3e057426a8045021d0046006809b002216a204cc5db050603ac33086690a4e056c04c40eb8bb60a0c3c085fd0686130c08880eb02ba107c01a40eb8686176c14187810bfa1e6c335826501d60eac24483c1076a0fc4291415b8c6a056a0c4c2430311049e25186b70bfa049c322418b8d760a8a0c4c00d139505b61d7871302d9061e38082a4808f361465581471bb900260398009008d05e63bc82ce82db12042b0406789761d4403384ee818314bc0608405080e3ada0b5c3bf059105a634483d881db03b415c86d108a9050e34787e10db6041208bc1170aee06fa026c04d08d9045e1e183bb025101561358055092501a6124882500d1044e491810111b103ae1f78706812710cc049845881af39e473d84050649028e35b849d01461912037c23713b5015e037805681630a5c44440a1816202cc3154057811a044c1e88056812f13040d74087849a096437283be80b30064002c00d000900ce0c386ce800b037c002860500b2021c0194059811e0e140a183cd03ee071a019c033076e037c002866f111208ec3e9403381be001434a87db0f7a1cc421883cd11120a7411d875b13b6084c0da400581be0d8c3468005040e00cc2fe86b90e1a062c77e8059071600041d484d480b317f4261819f02aa016434b84590a463c0c792885281171a34287403387061a543ed8209043a088a002c0df06c600cc0418005076e1304337878f03521a3c229816d0fb6098437582a080ff113430f4005806613c406f836309fe022c3fd8005010e01fc35884c3044e000c04b865b0cca16540f840878832098203fc005006613c433780df09fe15fc3bd87fb0d3a01fc04380970eca00cc35d80df0a060d8c27f808b097e1a3c3ed8ef30412256c11d85bd053601cc3e78556812f0fd438184810efd021e3fd83970a060d8c27f808b0d1e1f6c779820912b608ec04381e70886039c0d58072810f09f409185c9012e134203fc69d09e213fc14882950c6e26e40e982df039e0c8c03f8f190eca0fd203fc3970b9e197426881e708960682002c03309e2001201ac0d700e500ce01980df006a01fc27984f706c6022c35c80a10e1a01cc0b5407f8d2a1f6c03f836b043a0dec104860b135100d606f803309e613dc1b1808b010e0edc01a86b901421c34039801f02ba0a542248746806b090401a40878cde037c01984f309ee0d8c045868f0fb63bcc04380eb0d72028438680730da60e4a075c03301be13cc2bf877b09ee0d8c045868d0bde045c0e987cf01d601cc255815d01ce137c3b283f6822f19bc347807f80fe1f6a075c6590cce197c0e987cf095601cc40a80e68117045c04540338066037c1b180eb0d2a1f6c019807f8412037c1b1821d1352182c0c7403596d629f410e89c48067) (q (ReplayFast.packedGroup 6 0x158402683cf06fd041e4ce800d14f629cc29b89ce81ef3cfc3ed812714ed03d6010850e818f1054063834a81e30f8450640e584b6042206cc4e101e9025e1d583b30b9d02563ea81388123036419f4085811e1e3a03cc36101c6062a03bc3dd07c629b203ac3cf0c021ecc0df83c3012101c63528453012d019e0e989da80a3003429b820c804b1844028809500ce181427984f1004a06d42608051010a023c03a406789ee13d40108114804b13d402884f7004213c426081150cbe195c01286c510f207dc0aa806680a313d41e684f700420454028819903260434308874f07261a84014807080eb0e640364071a10a0aba028c6b100a1011e083804680a301443d081f7096a0d0c047860500ee008430883cd111200a43a7802d038e01c4179800080e313cc308808f0c0a00a41e68203055e0bcc05a81730e1d014627b84f10c22181404787a1044a06f41e64029a1560b4a010c349004200a408980510d1612d414a807500520a5402d80150d160144014829500e21844325813f010d01c601080290226014434584b500e201d602d813480e3005427b802900a21a2c30884b509e2130c2d68225033e021c398810f07b5005601084f70052044c028868b096a01ac5468135001a0054261406b852a016e149815c804300a412c8283096a0144038868b005208ac27a86110c0a3bbc03a813705260d141c4806b0042130414a84f100b6166c35e405b8d16014409b83450c0a0e2427b84f1041e00a425a8113151a0a543088eef0ac608ac11d84f506421af402d82d701e218142ce82b10c5a09bc07b84550c7201e40d9811f1b9501e603c8cb1193e32a429c8ca080f3392481c8276804301440388a8d0d1612d43088eef00ea0a0c09b83450c0a0e2401084f509e2130c09681d10d7a18140bc837d089e1e8a035c60509ee0144086806a80eb01c4308860500a224742ec405b80b607840db4071805201c432f868b05120a542e5407180520c8425a84c507aa0fc41f98f250e7e01c427884c301ee3edc27582931fce0ca421a842305aa11a407282f502f60bb405c407180521cfc79283d50642131427880f7098213ac1498329086a0b8421180dd038611a417a844f1fbe02e2014c4f709e61814308816f00f200a430884b500ea1a7426182d3064204742248001062201c43b08594823b1a74158838305960b4c853804508920fa41f2800103fa0e2c1768fc080eb181430882cb0c2201d403c8051151a16c425a851f0052047441b85d8823b1a2c09b82d7068901e630880510052044c27a84b500f217bc2ff82cb05a604742618349089200043928070823b1a2c25a8a8d046a15f41d384c280f300a408980510d16184425a86050d6201e4546857d046a0b2a03cc6110d3a055c0ae40298c0a044c028868b096a0484546802900f208c41004079823a1a2c028834502422a34014861109e2044c27a84b50d4e0e2435e8079046a202203cc0790af900a609080510d160f6c260800d0e6200a2090c11d0c22055c26084f1064213141f283fd0652010c090839505a641dc16a8b1701ca1c2c254821904360fa485383ea824312d4090813b1e2a00040ec847682771a2c25a84ef0b4e3c941b6412186521a2c19084c50b3a04842778f2500020cdc7db83e905aa086413c41218cbe1a2c2718f1500020cdc09085ce823b0474047861105a5035e06b8325080e109a08ec263026e079a089cb5b01c613c4308825b09ea13045ab834908e21af206cc3330535014617f8305060e04ec06c86050f36014427b84cd005a04741d5873081b313dc09d80d9060e0bfc25a8051099a047408986c48277014430884c10c0a1ac448e80e081b30364028c611096a1814046883700a20b4a06cc6630c2203647774139861a277206cc4f1060e0c143088391027200b427b80d91112083a09cc5ad0421036606c83c1072213dc398820e81b30c1427b84f305260cd418382ff05ee1a2c25a81df0756130c27a84ef01f6036414a80e714f61a547a2830f139d044e183882302723bb2035c4b5098613c4308808f0df21e8416281772022068422b405b80b601aa068c1131315033e0d883ec814b146c4b5400f86c21a8c352869f1dfe083c00786e70ab60292007c6a30d4a1a7c77f8361041e156c00786a30d4a1a7c77f8361031e083a052c6a50d461a7c77f8361031d003e068800f06c21a8c352869f1dfe1404107400f8d461a9434f8eff06c2082c052811506c21a8c352869f1dfe083c35186a50d3e3bfc2c68437001e1ebc424855b031e42b4044808d0582033c0b3813b01c2072c26084bd01f209ec37d8238801f07d4007819684af212404841479bb232940a38d7e849f256c4ed42498492092e280805c822b00341ae405d80ba23b412787d91dd21f8436d87db0f7a3bcc12b88f30496239c47a88f10ace182c2c8895b0b8618c42998535022a086c3e2405d80ba093c3ec8ee904ae23cc12588e7054e23bc31284ff0035017612787e104ae23cc47288f10496239c2da805d0a9e23ba12bc257087e092212bc24911da23c412781270fb5093e79f88f4849713c4124c01b0a3223a211bc573046d072679f860b0fc214741bd807d0db6072431842478bfa0afa085c10b04cd045e0858116834318141e94119860e0462071c69b0341014e53981f3069e038c1238a7b0496) (ReplayFast.packedGroup 6 0x4e01e80510d2a1f6c0088605002603ec3a5823b00560da408881568057004434a87db00a2004c005803d06163bcc0158049876e29f420d402b82c6008e4248605008a0dfa009c0230026009c030803d0066014434a87e10b4a1f6c77980110c0a02541db840f01aa29f42c284870f4208ec01580450a06122a015c60508ae0bcc164402380c2002c01e803300b21a543f085a50fb63bcc0088099076e012453e80af0042102c0158023007a00cc02c8011150a0f7c55380bd0f2a02c420d40af807a00cc00886950fc2169430286b1005a103c24390bc8133026402c803d013b0d34022409980221814358837e812b1e6c00140078f4207fc1b4808f0c0a001c2c0815880a31a543ed8ef3001a093c11d87bd13b600442b38a7d076e027404c40118426003404a8051002214dc17289dc812b025400689cc812b14dc028c99b001a261c0088531047e1a543ec8ee90fc21b6c3ed87bd1352269c337821f0c1a1e7c2e182e9038a118c24c4011812a1e2c2fe800d002201442c184a313b60544056c607048d004601e80330bfa00443c58ef30076140c251850d015a0edc0e6848903de04940d284150d623c52056ca7d0a7d0256056809504861e32056c00d0133002c28d8924812b003404c4085807a001203cc03d0a1d01d61998122809b27d4080896e807b13fc01d40198d1a0172002c08500f200f403a800d000a212406980fb00320f3c300823b04b6153c337868f0fb61f843ec87550db63ba404a831313b60414026810e810b001403c816501a501e600281bf052a00f6002803f000a01d40068033007a27742358a16807b006403c803d0c1602b44ed40798cde1a3c3f086db00f2021431840ad88d614a2042c48d003501e600c803d80f200f203ac0050bc615ac00285e300ea04a2032c49503c9001600c83570076001479f806500161f643ce84f10d1a2a04365805c80e30984103807080f7081c35d8361010a1b147db839280cb001450840638a36002a01dc01b003b1464005c01d14be0d64005401d820e0074284800a803b007401d8063049201940f6800b05f219ec1b780bb065a1a6411d826d09ea2bdc2828236803b007401dc24900ca07b403d803a80c700ec124806300ca07b403dc2430176002c1a78a0c80c7092403281ed0016007417c836f0f6a1a643b684f51dd22a0c0fd80ac803b007401d800b05ca018a032c065003500ee4cf803b004a0074124807b03da02bc11d8a0d01770be41b786d8815f00ec444899e80f7267c0328249070600ec57a801d147202fc17c868102361d7a032c501001500761a7800b952600740058537020d002e005803b10da06ac545401d8076267c00e84e91515007601d899f151e2a4c34a87db0f7a3bcc337825e801700ec03284e90016019454986950fb61ef4779803b001a276c03d80af13f1002e01d806515261a543ed87bd1de619bc0058b1904be2c4a005ca930076019400e8b11001614c200eca930d2a00ec03287e10db61834243801c80cb2a444cf82e500c901ee12789f880cb297c0328a8b04262a4a032c065152600ec79f87db0eaa00fc11d834901e1019601d8065001a212c0d589fc80cb2a4c79f87d91dd21f8436d80650036074c5474065952600ec1b186bb040e1b34547403b8e3600ec12585030e3500ee38d803b01bd018e51d807b147d00ee07b8a93129a041c080866f0176030c0f1822f0ed61a4c2b487a90fb61f643f182fb05fa1aa43ce86dd02a6053401d806300ca07040c881750e3a3f2c7fb84e70b4204c41eb85330c99030e38d866f01862afc21f8ac5045e08ec42383cf0c022b040a18ac281772534083810101861a543ed87e31de61aa43aa85830e961b7407f853d048a02ec0f18a5e8177054c0a680bb0772139a05dc6f10e3a02ec0c881bb02e9041e00689d281ef140438d40c38692030a06fc4ff0065030e0618a0d01be003423589d281bf037c00689f9147625c41af8101120614742818b0881870d6454940ad95ee01ec57c40679562182c55740438c2a010a029cb1f0c162c82021c60f164500ce01985010c2500ce53d800d00ce014c53986950fb63bcc056824f13b629f402186950fb63bcc3ec8ee90fc21b6c3de84f114da00cc07b8a78815b29ec0298a730a6208ec2df8889015900ce53e860b0c1a06a401940ad820e014e53d8067015a15fc2358052815b10fc53c800d13b602b40e48928815b00344ed843f14f202b435d8363040e1b32056c00d09d2262421f8a7905ca2782033c0c300ce0c84029800d003614644f44067818629cc53d801906a207cc33a86910fb61f843ec87550db63ba408f80ad14f211ac033801a823f095426e80d2818729ec028874d14f6016434a87db001a00845368673013208ec0618ae50a3a22244b340c38f7a3bcc2bf825f018614744a440b7816e08142b0847f042e115a084caa50486277a01ec6010306042401e83cf04ad025604a89dc81fb2a8c54f8a5d1541029e67e8e0f0292398a03dc5fb0bbe1ad4324807b082e0f0c2a0873a80f7029c03d85fb0bbe1ad432484410bf6177c26982410f22031403a84c2814f17ec35a832f079e174c2ef85930c82090405380fd10410476084850e82270b641d4862a821f006c28c89fa81530f14054410d85060d3407985b8809b18044ed86bb03e2164424385210efe)))) (q (q (ReplayFast.packedGroup 6 0x21243028003217a038412680c5007a0a5402d801501163bbc163845b08ae1304007856108fa00143ee854303ae03e2001c00904b60a5401e8005010a005400b8289001a212412c824d0c0a1c0c001868900ea0082001c03d010a022c2a88049000a057c00688490e06004414a8293006608ec34a87e10b4a1f6c3aa802501c200640118003029e03ec00583130a5a27c2011c293052a0a2404286950fb20044260832715020d0401740178a0600aa004c009010a1a543f085a5000a00f400a80330c0a00443468017004a008c02b83d1011a03d422c81cd08620182012c79b114242f40c288be80471a340048017007a008c2f78031010a009c07a8011004a0a6c06a8073094a1584290804300f9008e01b8085001a0014013884901c21a3401e80f50c0a005400b80ed004a0afc027804b004600e2027c03d0c0a1a3404280f5002e0afc303802500921c94777807d0a42003c20a404b8c0a112408982c88073128c01e803309861224129865b0c6900de01880850d1a00f401380f50c0a001400a801701da009400483210066130401c85ef0c5a128c0f781cd0112011400780c700be035c01b829f02e207f201cc03d004e13043028039008a201422d4039853600c6042868d007a009c07a80170062021413f80090c0a00f400280490d1a17bc15f80a30c5500c61478027001a0014424808504f6031400b800902ba15f4048401780120214002800d007200c400b80e1069a212200bc08500620c1c3338009007a1d8401c82830d12001400a8605002e0f44046809308b2173c0c6816a8073004400287ee80630214002801500121a241418020805f135c0054025805e00941e083d1010a1f9c00482830d12038400280150043002c00280210d2a135c3ec402f807a18140028085002a03b401286a3057a1a6c004803300221a34260802f0bde00c401380f50aba066c2a9803908920b440c6804304d100e6395808101d61a543ec879d06420014008815b001600e4114832702961cd419e8d0d1982334c64d80cb0e1100e648584af120100c6346803d07a2012403985030d7900be01e8085000a1a8c34d80150d1a00e41134025800a1a8c15e869b010a00f400a8605001a0094141802f0866024c0b3870300a211d43588223095500be04280250506167435182bd0d3618140178031098600ac351869b007a00cc002800d0336154c2ae822308aa035c060805f006e42b40dc845d098d00c604282830d1200f433286690a4e173c2ed85a308f20aea017c085007a0754358809d06fd0096004802500570214002803d002a0152012c03d0c0a0014042801501da1a8c34d803300221a3401c8031008617bc0cd8132801302141908005007a00540198605001a1a3407281db005e0f3c071810b01521f041fc86a3023a12fc15e819b0aa615740048a751e5a00dc06b80c10096032414880ef215a017c11e845d03fa3e2458a4005807e0044438803f00222a8401d803d0d2a1f842da8033000a2a7c11084f11501001601f802507a2013c01d803d000a0f04070800b05061a543ec84f109ae00aa027c05900a6091c02985fd0cae1e0c01e80050d1200941e0860701420d6c25186b7008226442fe8415016e013c05a812e80b300f4002868b00ab1a341134053807a00143458025078203a4344803f064200cc02480110d1a17bc01880431da20cec1a084c11d66386c6e480dd0382014c03b83df15722c0417480b880a700f400286890d162a0c267807c8087010c0294027807a0d340024025807a001434a87db0eaa009c27b84cd01f6009427882490036012401f8011098a1f8c36e87bd064201ac189830f14c6268c550865105fa07b4570814d05c60acc1b885f50c3202e2013c0270075014637f809d0535009e02a88890a0600f4002803300b2014435b85fd094607340f782090a1a06940d180030986031c20a802704f60c1432d813c80a30144032803f0022268a032c03f002201241728a6280a300fc0284059807e012400888851076264417288c280ab00ec27885030526003401f80590c0a07a42fe869d047600f400286950fb61d54019868d00da015426180650a3e03ec07485ef00620c4c037817e80db00f4002806d052a149a036c6690cb617f4352869d007e00f401980490d1a21042f780e7030e114425f81ae80b300ec02c865b0cd2002c01f803d006613c400880050d2a1f643ce8a8109ae12bc1418a9e80d700fc006801113ad0166006803f007601ac0f4803d006613c4008879b0476001434a87e10b6a1f6c3aa834300aa130c070822d01f60164189868913e2280411089da80d70da4036806b033500fe01f8295037d018600886950fb61ef407e405980d619aa028c011154501261a4808480570044540402180220292009c09b0cd50046009800b007a00cc02880590d2a1f643ce87db0f7a1d54779832100220ac4010802b009203ec0be874b048a08fc0308a7d07720edc28d830f0a92252c17e82510952144428a87331e86193413a895308060a0c648406180a21a543ed8011005608ca024c0110d2a1f6c028802b00163bcc02480510d62004402c86950fb600ac3ec860509861e6c1bf865b0cd212e4046802d0042002c28d894b04f6135a015c60506d2023c01586b106fe0edc169823b0b0900ae04783690c0a03ec3a5823b05a5) (ReplayFast.packedGroup 5 0x9401e80510056004c332800b0042160c3f84013801a000c00c8243004e009401e805100560f542c380130fe6002c010c0090046009c01282430a5a04ac31f860702d20052009c003001e006400682430b0e1fcc1a1803d004e009401d850300ba1514028802b006600440c0865f0cce196405e8013000a036c1db85ed087a1f1c02582fb02061eb424f84fd0256135c30380490b621032004c00906ae009c03c400d801a0082013c4f10075002602d863706d600243bf848706920d8c01385010d760014041801708320a8c0018381005e0652013c50100f6003a004c3490a420034280800900b60d8c31b836b03b211dc3f580490d6600843f8875500960c3a004c0090106016a004c05f09fe003428080fb09e21aec1ab805d008a15841a4802701e607ac06c81410016130c04f80b3076e01640b98789009e00c400180090041009e35d80450ac2121c28080fb06ae017427f800d09e2014c261865b0cc21994334800b0e2601540138043008e0a6414785cb168200aa02ac4c30d761584330878f08a23bea029c0450d7614042b0804f001d010e2968042808f029c0238c89028a32b2023c0fb00aa052c0a3404586ae13c402283490429011635d80fb06ae140402e855109fe13c402284c30cb61984334816d00c2011c031814700a6015c65340638296051464080571905018635d84ff01f60114261866109e219a432d816d06ae140402e8551053201840a28e071c2e015c70840619cd6396c02b8e64808b03ec1ab850109fe0184022878f001d01861ab850100ba016c0388373028a0ca202fc20700b7140400740098202033c004405988821b0a019c3d70065015e200803280ab100c0194053880e00ca028c3df00650136066804c809f081c03f404d88ca1b52007c063001d012e17c80148007000c55240498006019a021c003009900e60018108806f000c39b403180060342017c003031100ae0018aaa804f000c417402580062a1a011c00314d5008600189de8033000c4d5401780062ac200ac00314310046001887a801f000c4ac400980062512002caaf0007000c002847b0011001614a80050d7e000a002c011001e0014258400f8d2a1f6c3aa80030bf6178c3c9823b000a0124006803d0a9e0f3c08b81290e3200cc10780fb05260874189819c8007002c002851b12ae002c28d8003000a01243c682e5128d002600280110016146c4a84003807a001404280150012096c00b8259001a21243028003217a0384144800f01d20082007c03d000a021400a800904b6005c045800f0aa6000c14a829300661cac00580110a5a2a02007c085001209640068005002e)) (q (ReplayFast.packedGroup 3 0x6401c803d004e009400880070126004c0ee8545097a15542c3800b0ee21fcc296838702563b2c1b8804c8027128c2fe8457004e10542608161034d001601e80070006009c302808f012600540098004802b023c00181cd0009004e0208411085a007a008c0090045001e0038011004e0094015803d00a1001e00780090046009c009800d002a00840888029006e18fc11d80068053003c05580128043002408a4005802e01a400240118d12003c008800900260da41ea80270c0a023c01482d3050609640108087018a038401684c1023206b40bc810c804312dc1e08579076a073c04b4013801a0f5400180270032) (q (ReplayFast.packedGroup 2 0xfc007800d00760014281803d000e006400185fd0d6e128c000850d08aa073401a8431086a1a9c10b81a5082a0ec4261400380220b9400b40018006001400c8027004a19e41858039001217f4251800b0892000420a84bd0a42161c3f980ad0d59000635b81f9042e0e6c000400b894617f400180050616) (ReplayFast.packedGroup 0 0x7400d8501001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35816 : (runProg 6 (evenMask 217) (s35816,get4 s35816 0) p35816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h24 h28 h29 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u88 := (R u24 Z1182 24)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,Z5403,Z797,Z797⟩,⟨Z1819,(R Z6488 u52 52),Z1819,Z1819⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7266,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R Z4438 u109 109),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u84 Z950 84),(R (R Z5553 u29 29) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z7551,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z452,Z4870,Z452,Z452⟩,⟨(R u121 Z1270 121),Z5804,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6868,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3412⟩,⟨⟨Z652,(R Z5051 u117 117),Z652,Z652⟩,⟨(R (R Z1605 u93 93) u127 127),Z6152,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7075,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z5437,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1858 108),Z6644,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2858,Z7299,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),Z4600,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R (R Z5573 u29 29) u93 93) u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u102 Z2068 102),Z6781,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3201 126),(R Z7671 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z496,Z4934,Z496,Z496⟩,⟨Z1341,Z5854,Z1341,Z1341⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3447⟩,⟨⟨Z690,(R (R Z5228 u29 29) u93 93),Z690,Z690⟩,⟨(R u1 Z1675 1),Z6236,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2626,Z7138,Z2626,Z2626⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z881,(R Z5486 u109 109),Z881,Z881⟩,⟨(R u102 Z1951 102),Z6716,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2926 u88 88),Z7415,(R Z2926 u88 88),(R Z2926 u88 88)⟩⟩,⟨⟨(R u7 Z338 7),Z4682,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1110,(R Z5627 u109 109),Z1110,Z1110⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6804 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3318,(R Z7815 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z544,(R Z4962 u117 117),Z544,Z544⟩,⟨(R u92 Z1377 92),Z5996,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2452 u127 127),Z6932,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3521⟩,⟨⟨(R u7 Z722 7),(R Z5290 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6320,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2658,Z7164,Z2658,Z2658⟩,Z3806⟩⟩,⟨⟨⟨Z141,Z4350,Z141,Z141⟩,⟨(R u84 Z906 84),(R (R Z5514 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1984 7),Z6735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z7469,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4808,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1177 u88 88),(R (R Z5683 u109 109) u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2219 108),Z6848,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3341⟩,⟨⟨(R u92 Z584 92),Z4985,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u126 Z1541 126),Z6072,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2504 u110 110),Z7039,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3575⟩,⟨⟨Z765,Z5340,Z765,Z765⟩,⟨Z1779,Z6400,Z1779,Z1779⟩,⟨Z2704,(R Z7200 u52 52),Z2704,Z2704⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z803,(R (R Z5419 u29 29) u93 93),Z803,Z803⟩,⟨(R (R Z1839 u44 44) u52 52),Z6580,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2826,Z7271,Z2826,Z2826⟩⟩,⟨⟨(R u102 Z289 102),Z4458,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2035,Z6761,Z2035,Z2035⟩,⟨(R u121 Z3059 121),Z7605,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4887,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1282 u93 93),(R Z5817 u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6873,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3422⟩,⟨⟨Z657,Z5196,Z657,Z657⟩,⟨(R u92 Z1633 92),Z6176,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7080 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z5446 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1862 108),Z6664,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2876 u127 127),Z7324,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4622 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1072 u117 117),(R (R Z5578 u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2073,Z6787,Z2073,Z2073⟩,⟨(R u63 Z3229 63),Z7777,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z509,Z4940,Z509,Z509⟩,⟨Z1360,(R Z5863 u117 117),Z1360,Z1360⟩,⟨(R u63 Z2409 63),(R Z6899 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3471⟩,⟨⟨(R Z701 u110 110),(R (R Z5232 u29 29) u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1695 65),Z6260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z7146,Z2633,Z2633⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4278,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z5494,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1957 102),Z6722,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2930 u88 88),(R Z7421 u52 52),(R Z2930 u88 88),(R Z2930 u88 88)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4710 u117 117),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R Z1123 u88 88),(R Z5634 u117 117),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2202,Z6810,Z2202,Z2202⟩,⟨Z3322,(R Z7821 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z551,(R (R Z4967 u29 29) u93 93),Z551,Z551⟩,⟨(R u92 (R u84 Z1425 84) 92),Z6012,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u46 Z2458 46),Z6940,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3546⟩,⟨⟨(R u71 Z736 71),(R Z5307 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1750 102),Z6340,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2662,(R Z7172 u52 52),Z2662,Z2662⟩,Z3825⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4386 u29 29) u93 93),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z910,(R (R Z5518 u29 29) u93 93),Z910,Z910⟩,⟨(R u7 Z1992 7),Z6741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7474,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4818 u29 29) u93 93) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u24 Z1202 24),(R Z5694 u117 117),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2223 108),Z6853,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3355⟩,⟨⟨(R u108 Z590 108),Z5000,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1546 126),Z6092,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2515 57),Z7046,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3610⟩,⟨⟨Z775,(R Z5355 u109 109),Z775,Z775⟩,⟨(R Z1789 u3 3),Z6424,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u84 Z2710 84),Z7212,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4038,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,(R (R Z5425 u29 29) u93 93),Z808,Z808⟩,⟨Z1845,Z6600,Z1845,Z1845⟩,⟨Z2831,(R Z7276 u52 52),Z2831,Z2831⟩⟩,⟨⟨Z294,Z4490,Z294,Z294⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2049,Z6766,Z2049,Z2049⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7612,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4899 u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5824 u109 109) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2297 46),(R Z6881 u52 52),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3428⟩,⟨⟨(R Z673 u30 30),(R Z5214 u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u92 Z1651 92),Z6200,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2605,Z7095,Z2605,Z2605⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z5475,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6684 u52 52),Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7377,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4632 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R Z5584 u29 29) u93 93),Z1076,Z1076⟩,⟨(R u57 Z2097 57),Z6792,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7794 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),Z4949,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1365 u28 28),Z5956,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2417 63),Z6904,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3498⟩,⟨⟨Z705,(R Z5250 u109 109),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6276,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2643,Z7151,Z2643,Z2643⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4294,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R Z5499 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1966 102),Z6726,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2946 57),(R Z7459 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4745,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1127,Z5640,Z1127,Z1127⟩,⟨Z2208,Z6815,Z2208,Z2208⟩,⟨Z3326,(R Z7832 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4973 u29 29) u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z6032,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u108 Z2485 108),Z6963,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3551⟩,⟨⟨(R u71 Z745 71),(R (R Z5331 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6356,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2694,Z7183,Z2694,Z2694⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4400 u29 29) u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5525 u29 29) u93 93),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u7 Z1997 7),(R Z6746 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7494,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u24 (R Z1206 u23 23) 24),(R Z5703 u117 117),(R u24 (R Z1206 u23 23) 24),(R u24 (R Z1206 u23 23) 24)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6858,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3375⟩,⟨⟨(R Z621 u5 5),(R Z5030 u109 109),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u63 Z1563 63),Z6108,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2524 57),(R Z7051 u52 52),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3616⟩,⟨⟨Z780,Z5384,Z780,Z780⟩,⟨Z1805,(R Z6444 u52 52),Z1805,Z1805⟩,⟨Z2735,Z7224,Z2735,Z2735⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4066 u29 29) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z5429 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1850,Z6620,Z1850,Z1850⟩,⟨(R u63 Z2839 63),(R Z7290 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z4506,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2055,Z6776,Z2055,Z2055⟩,⟨(R u108 (R u92 Z3117 92) 108),Z7617,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u106 Z485 106),Z4925,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u92 Z1325 92),(R (R Z5832 u109 109) u117 117),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6886,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3439⟩,⟨⟨Z683,Z5220,Z683,Z683⟩,⟨(R u1 Z1666 1),Z6216,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u122 122),Z7102,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4230,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R Z5481 u109 109),Z859,Z859⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z6712 u52 52),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨Z2912,Z7402,Z2912,Z2912⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R u24 Z1088 24),Z5619,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6798,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3305 126),(R Z7801 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z538,Z4957,Z538,Z538⟩,⟨(R u92 Z1373 92),Z5972,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6914,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3505⟩,⟨⟨(R u7 Z714 7),Z5278,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1715,Z6296,Z1715,Z1715⟩,⟨Z2649,(R Z7156 u52 52),Z2649,Z2649⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4314 u29 29) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z5506,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6731,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2955 121),Z7465,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4782,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5648 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u44 44),Z6823,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R Z7848 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4977 u29 29) u93 93),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6048,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u108 Z2497 108),Z7011,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3568⟩,⟨⟨(R u71 Z751 71),(R (R Z5335 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z6380,Z1768,Z1768⟩,⟨Z2698,Z7194,Z2698,Z2698⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4414 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z5529 u29 29) u93 93),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u71 Z2013 71),Z6750,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7539,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z436,(R Z4834 u117 117),Z436,Z436⟩,⟨(R u57 Z1239 57),(R Z5793 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2273 108),Z6863,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3385⟩,⟨⟨(R Z646 u93 93),Z5036,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6124,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z7068,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨Z788,(R Z5391 u109 109),Z788,Z788⟩,⟨Z1815,Z6468,Z1815,Z1815⟩,⟨(R (R Z2744 u54 54) u61 61),Z7257,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,Z5409,Z798,Z798⟩,⟨Z1822,Z6492,Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z7267,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),Z4442,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u84 Z952 84),(R (R Z5554 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),Z7558,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z454,(R Z4877 u109 109),Z454,Z454⟩,⟨(R u121 Z1271 121),(R Z5807 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6869,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3413⟩,⟨⟨Z653,(R Z5052 u117 117),Z653,Z653⟩,⟨Z1606,Z6160,Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7076,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4096,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z827 1),Z5438,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1859 108),(R Z6648 u52 52),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7300,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4602,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1047 u5 5) u23 23) u29 29),(R (R Z5574 u29 29) u93 93),(R (R (R Z1047 u5 5) u23 23) u29 29),(R (R (R Z1047 u5 5) u23 23) u29 29)⟩,⟨(R u102 Z2070 102),Z6784,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u126 Z3203 126),Z7769,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z499,Z4935,Z499,Z499⟩,⟨Z1353,(R Z5857 u117 117),Z1353,Z1353⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,Z3452⟩,⟨⟨Z692,(R (R Z5229 u29 29) u93 93),Z692,Z692⟩,⟨(R u65 Z1689 65),Z6240,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z7140,Z2629,Z2629⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4246,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z5488,Z882,Z882⟩,⟨(R u102 Z1953 102),Z6717,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2927 u88 88),Z7416,(R Z2927 u88 88),(R Z2927 u88 88)⟩⟩,⟨⟨(R u7 Z339 7),Z4684,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,(R (R Z5628 u109 109) u117 117),Z1112,Z1112⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6805,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3319,(R Z7817 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z546,Z4963,Z546,Z546⟩,⟨Z1384,Z6000,Z1384,Z1384⟩,⟨(R (R Z2453 u109 109) u127 127),Z6933,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3522⟩,⟨⟨(R u7 Z723 7),(R Z5299 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1744 102),Z6324,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2659,(R Z7165 u52 52),Z2659,Z2659⟩,Z3821⟩⟩,⟨⟨⟨Z156,Z4358,Z156,Z156⟩,⟨Z907,(R (R Z5515 u29 29) u93 93),Z907,Z907⟩,⟨(R u7 Z1986 7),Z6736,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z7471,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4813 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u24 Z1196 24),(R Z5685 u109 109),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 Z2220 108),Z6849,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3351⟩,⟨⟨(R u108 Z587 108),(R Z4987 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u126 Z1542 126),Z6076,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,Z7040,Z2507,Z2507⟩,Z3579⟩,⟨⟨Z770,(R Z5344 u109 109),Z770,Z770⟩,⟨Z1782,Z6404,Z1782,Z1782⟩,⟨(R u84 Z2705 84),Z7207,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4026,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z805,(R (R Z5422 u29 29) u93 93),Z805,Z805⟩,⟨(R (R Z1842 u44 44) u52 52),Z6584,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u63 Z2827 63),Z7272,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4478,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z999 84),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2036,(R Z6762 u52 52),Z2036,Z2036⟩,⟨(R u121 Z3060 121),Z7607,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z472,Z4889,Z472,Z472⟩,⟨Z1288,(R (R Z5819 u109 109) u117 117),Z1288,Z1288⟩,⟨(R u108 Z2285 108),Z6875,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3424⟩,⟨⟨(R u46 Z659 46),Z5206,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u92 Z1638 92),Z6180,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2589,Z7081,Z2589,Z2589⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5447,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1863,(R Z6668 u52 52),Z1863,Z1863⟩,⟨(R (R Z2877 u117 117) u127 127),Z7325,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4624 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5579 u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2081,Z6788,Z2081,Z2081⟩,⟨(R u63 Z3231 63),(R Z7780 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4944 u109 109),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1361,(R Z5864 u117 117),Z1361,Z1361⟩,⟨(R u63 Z2411 63),Z6900,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3472⟩,⟨⟨(R Z702 u110 110),(R (R Z5233 u29 29) u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1698 65),Z6264,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z7147,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4284 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z888 u20 20),(R Z5495 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1960 102),Z6723,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2939 57),Z7427,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4722,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u88 88),Z5636,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2204,Z6811,Z2204,Z2204⟩,⟨Z3323,Z7824,Z3323,Z3323⟩⟩,⟨⟨Z557,(R (R Z4970 u29 29) u93 93),Z557,Z557⟩,⟨(R u92 Z1426 92),Z6020,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2463,Z6941,Z2463,Z2463⟩,Z3547⟩,⟨⟨(R u71 Z739 71),Z5325,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1753 106),(R Z6344 u52 52),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2663,Z7173,Z2663,Z2663⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R (R Z4390 u29 29) u93 93) u109 109),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z915,(R (R Z5519 u29 29) u93 93),Z915,Z915⟩,⟨(R u7 Z1993 7),Z6742,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7481 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4819 u29 29) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u24 (R (R Z1203 u20 20) u23 23) 24),(R Z5698 u117 117),(R u24 (R (R Z1203 u20 20) u23 23) 24),(R u24 (R (R Z1203 u20 20) u23 23) 24)⟩,⟨(R u108 Z2224 108),(R Z6854 u52 52),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3357⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z5023,(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨Z1553,(R Z6096 u52 52),Z1553,Z1553⟩,⟨(R u57 Z2516 57),Z7047,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3613⟩,⟨⟨Z776,Z5356,Z776,Z776⟩,⟨(R Z1790 u3 3),Z6428,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u84 Z2711 84),Z7219,(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,(R (R Z5426 u29 29) u93 93),Z809,Z809⟩,⟨(R u108 Z1846 108),Z6604,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2833 63),Z7278,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4494,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5564 u29 29) u93 93) u109 109),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z2052 u38 38),Z6771,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7613,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z481 106),Z4901,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5825 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2299 46),Z6882,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3433⟩,⟨⟨Z679,Z5215,Z679,Z679⟩,⟨(R Z1656 u88 88),Z6204,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2607 u122 122),Z7099,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4218,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z5476,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z6688,Z1885,Z1885⟩,⟨Z2905,Z7378,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4634 u109 109) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u24 Z1077 24),Z5592,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u57 Z2099 57),Z6793,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7796 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z526,(R (R Z4952 u29 29) u93 93),Z526,Z526⟩,⟨(R u92 Z1369 92),Z5960,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u63 Z2418 63),Z6909,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3500⟩,⟨⟨(R u7 Z707 7),Z5251,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6284,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z7152,Z2645,Z2645⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4298 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z5500,Z897,Z897⟩,⟨(R u102 Z1969 102),Z6728,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2947 57),Z7461,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4747 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1128 u88 88),(R Z5643 u117 117),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2209,(R Z6816 u52 52),Z2209,Z2209⟩,⟨Z3327,Z7834,Z3327,Z3327⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4974 u29 29) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z6036,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u108 Z2486 108),Z6964,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3563⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5332 u29 29) u93 93) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1758 106),Z6368,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2695,Z7188,Z2695,Z2695⟩,Z3833⟩⟩,⟨⟨⟨Z189,(R (R Z4402 u29 29) u93 93),Z189,Z189⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5526 u29 29) u93 93),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2007 71),Z6747,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7505,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4823 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u24 (R (R Z1207 u20 20) u23 23) 24),Z5705,(R u24 (R (R Z1207 u20 20) u23 23) 24),(R u24 (R (R Z1207 u20 20) u23 23) 24)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6860,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3378⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R (R Z5032 u109 109) u117 117),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R (R Z1574 u23 23) u29 29),Z6112,(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨(R u121 Z2535 121),Z7052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨Z782,Z5385,Z782,Z782⟩,⟨Z1808,Z6448,Z1808,Z1808⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7225 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5431,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,Z6628,Z1851,Z1851⟩,⟨(R u63 Z2842 63),(R Z7292 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4590 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5569 u29 29) u93 93),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u102 Z2058 102),(R Z6777 u52 52),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z3195 126),Z7624,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u106 Z486 106),Z4928,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u92 Z1326 92),(R (R Z5833 u109 109) u117 117),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6888,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3443⟩,⟨⟨Z684,(R (R Z5222 u29 29) u93 93),Z684,Z684⟩,⟨(R u1 Z1669 1),Z6224,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2612 u122 122),Z7104,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5482 u109 109),Z864,Z864⟩,⟨(R (R Z1895 u5 5) u38 38),Z6713,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨Z2916,Z7403,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z335 7),Z4662,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1107,(R Z5621 u117 117),Z1107,Z1107⟩,⟨(R u121 Z2123 121),Z6799,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),Z7802,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z540,Z4959,Z540,Z540⟩,⟨(R u92 Z1374 92),Z5976,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2449 u109 109),(R Z6915 u52 52),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3506⟩,⟨⟨(R u7 Z716 7),Z5279,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6300,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2651,Z7157,Z2651,Z2651⟩,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4322,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5509 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6732,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2956 121),(R Z7466 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4792,Z387,Z387⟩,⟨(R u71 Z1172 71),Z5650,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2214 u44 44),Z6824,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R Z7852 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z577,Z4979,Z577,Z577⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6052,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u108 Z2498 108),Z7017,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3570⟩,⟨⟨Z754,(R (R (R Z5336 u29 29) u93 93) u117 117),Z754,Z754⟩,⟨Z1770,Z6384,Z1770,Z1770⟩,⟨(R u84 Z2699 84),Z7195,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4416 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5530 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7541,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,Z4836,Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5798 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2274 108),Z6864,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3386⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5038 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6136,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z7069,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨Z791,(R Z5392 u109 109),Z791,Z791⟩,⟨Z1816,Z6472,Z1816,Z1816⟩,⟨(R u126 Z2809 126),Z7258,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z5415,Z799,Z799⟩,⟨Z1825,Z6572,Z1825,Z1825⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7269,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z287,Z4448,Z287,Z287⟩,⟨Z961,(R (R (R Z5555 u29 29) u93 93) u117 117),Z961,Z961⟩,⟨(R u71 Z2023 71),Z6758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),Z7598,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4883,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1276 121),(R Z5811 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6871,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3415⟩,⟨⟨Z654,Z5054,Z654,Z654⟩,⟨(R u24 Z1614 24),Z6168,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7077,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z830 1),(R Z5439 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1860,Z6652,Z1860,Z1860⟩,⟨(R (R Z2873 u117 117) u127 127),Z7304,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4610,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R Z5575 u29 29) u93 93),(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R (R Z1049 u5 5) u23 23) u29 29)⟩,⟨(R u102 Z2071 102),Z6785,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 Z3208 126),Z7771,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z500,(R (R Z4938 u29 29) u93 93),Z500,Z500⟩,⟨Z1355,(R Z5858 u117 117),Z1355,Z1355⟩,⟨(R u63 Z2404 63),Z6896,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3469⟩,⟨⟨Z695,(R (R Z5230 u29 29) u93 93),Z695,Z695⟩,⟨(R u65 Z1692 65),Z6244,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2631,(R Z7143 u52 52),Z2631,Z2631⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4254,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R Z5490 u117 117),Z884,Z884⟩,⟨(R u102 Z1954 102),Z6718,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2928 u88 88),Z7418,(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4686,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1119,(R Z5629 u109 109),Z1119,Z1119⟩,⟨Z2189,Z6806,Z2189,Z2189⟩,⟨Z3320,Z7818,Z3320,Z3320⟩⟩,⟨⟨Z547,Z4964,Z547,Z547⟩,⟨Z1393,Z6004,Z1393,Z1393⟩,⟨Z2454,Z6938,Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R Z5303 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1746 106),Z6328,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,Z7166,Z2660,Z2660⟩,Z3823⟩⟩,⟨⟨⟨Z159,Z4362,Z159,Z159⟩,⟨Z908,(R (R Z5516 u29 29) u93 93),Z908,Z908⟩,⟨(R u7 Z1987 7),Z6739,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z7472 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4814 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u24 Z1197 24),(R Z5689 u117 117),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 Z2221 108),Z6850,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3352⟩,⟨⟨(R u108 (R u92 Z588 92) 108),Z4989,(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u126 Z1544 126),Z6080,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),Z7041,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨Z771,Z5345,Z771,Z771⟩,⟨(R Z1787 u3 3),Z6416,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u84 Z2707 84),Z7208,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4030,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z806,(R (R (R Z5423 u29 29) u93 93) u109 109),Z806,Z806⟩,⟨(R (R Z1843 u44 44) u52 52),Z6592,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2828,Z7273,Z2828,Z2828⟩⟩,⟨⟨(R u102 Z292 102),(R Z4482 u109 109),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1000 84),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2047,Z6763,Z2047,Z2047⟩,⟨Z3071,(R Z7610 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z473 106),(R Z4894 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5820 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2287 108),(R Z6876 u52 52),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3425⟩,⟨⟨Z663,(R (R Z5208 u29 29) u93 93),Z663,Z663⟩,⟨(R u92 Z1639 92),Z6184,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2598,Z7088,Z2598,Z2598⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4198 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z5449,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1864 108),Z6672,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2878,Z7336,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R Z4628 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5581 u29 29) u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2083,Z6790,Z2083,Z2083⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7785 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z515 u3 3),Z4945,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1363 u28 28),Z5866,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2413 63),Z6902,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3489⟩,⟨⟨(R Z703 u110 110),(R Z5239 u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1700 65),Z6268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z7149,Z2640,Z2640⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4286,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z5496,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1962 102),Z6724,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2941 57),(R Z7432 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4735,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R Z1125 u88 88),Z5638,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2206,Z6812,Z2206,Z2206⟩,⟨Z3324,(R Z7825 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4971 u29 29) u93 93) u109 109),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z6024 u52 52),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u46 Z2469 46),Z6943,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3548⟩,⟨⟨(R u71 Z740 71),(R (R Z5327 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z6348,Z1754,Z1754⟩,⟨Z2664,Z7180,Z2664,Z2664⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R (R Z4392 u29 29) u93 93) u109 109),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z917,(R (R Z5523 u29 29) u93 93),Z917,Z917⟩,⟨(R u7 Z1995 7),Z6743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z7486 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4820 u29 29) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u24 (R (R Z1204 u20 20) u23 23) 24),Z5699,(R u24 (R (R Z1204 u20 20) u23 23) 24),(R u24 (R (R Z1204 u20 20) u23 23) 24)⟩,⟨Z2233,Z6856,Z2233,Z2233⟩,Z3372⟩,⟨⟨Z599,(R Z5025 u117 117),Z599,Z599⟩,⟨Z1559,Z6100,Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z7048,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3614⟩,⟨⟨Z777,Z5358,Z777,Z777⟩,⟨(R Z1791 u3 3),Z6432,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u84 Z2712 84),Z7220,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,(R (R (R Z5427 u29 29) u93 93) u117 117),Z810,Z810⟩,⟨Z1848,Z6608,Z1848,Z1848⟩,⟨(R u63 Z2836 63),Z7284,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4498 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5566 u29 29) u93 93),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z2053 u38 38),Z6772,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7615,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4922,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u92 Z1316 92),(R (R Z5828 u109 109) u117 117),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u46 Z2304 46),(R Z6883 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3434⟩,⟨⟨Z680,Z5217,Z680,Z680⟩,⟨Z1659,Z6208,Z1659,Z1659⟩,⟨(R Z2608 u122 122),Z7100,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4224 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5477 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z6704 u52 52),Z1888,Z1888⟩,⟨Z2909,Z7380,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z332 71),(R Z4642 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u24 Z1079 24),(R Z5594 u117 117),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6794,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3301 126),Z7798,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z531,Z4953,Z531,Z531⟩,⟨(R u92 Z1370 92),Z5964,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u63 Z2420 63),Z6910,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3501⟩,⟨⟨(R u7 Z710 7),(R Z5254 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z6288 u52 52),Z1706,Z1706⟩,⟨Z2646,Z7153,Z2646,Z2646⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4302,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,(R Z5503 u117 117),Z899,Z899⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6729 u52 52),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7462,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4749,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5644,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),Z6821,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3328,(R Z7835 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z573,(R (R (R Z4975 u29 29) u93 93) u117 117),Z573,Z573⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6040,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u108 Z2487 108),Z7002,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3564⟩,⟨⟨(R u71 Z748 71),(R (R Z5333 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,Z6372,Z1765,Z1765⟩,⟨(R u84 Z2696 84),Z7189,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5527 u29 29) u93 93),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2010 71),Z6748,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7532,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4824 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z5789 u109 109),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6861 u52 52),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3382⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z5033 u109 109),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1584,Z6116,Z1584,Z1584⟩,⟨(R u121 Z2541 121),Z7061,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨Z783,Z5388,Z783,Z783⟩,⟨Z1813,Z6460,Z1813,Z1813⟩,⟨(R (R Z2741 u54 54) u61 61),Z7230,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z821 1),Z5434,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u108 Z1852 108),Z6632,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2848 u23 23),Z7293,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 Z319 71),Z4594,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R (R Z5570 u29 29) u93 93),Z1023,Z1023⟩,⟨Z2064,Z6779,Z2064,Z2064⟩,⟨(R u126 Z3197 126),Z7653,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z487,(R Z4929 u109 109),Z487,Z487⟩,⟨(R u92 Z1328 92),(R Z5835 u109 109),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6889,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3445⟩,⟨⟨Z686,(R (R Z5223 u29 29) u93 93),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z6228 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7106,Z2613,Z2613⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4234,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z869,(R (R Z5484 u109 109) u117 117),Z869,Z869⟩,⟨(R Z1897 u5 5),Z6714,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2921,Z7404,Z2921,Z2921⟩⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R Z5625 u109 109),Z1108,Z1108⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6800,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3315 u127 127),Z7809,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z541,Z4960,Z541,Z541⟩,⟨(R u92 Z1375 92),Z5980,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6916,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3517⟩,⟨⟨(R u7 Z719 7),Z5283,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1740 106),Z6304,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2655,Z7158,Z2655,Z2655⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4334,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5512 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1977,Z6733,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7467,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4799 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5673,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2216 108),Z6826,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3337⟩,⟨⟨(R u92 Z578 92),(R Z4983 u109 109),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1443 92),Z6056,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u108 Z2499 108),(R Z7020 u52 52),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3572⟩,⟨⟨Z758,(R (R Z5337 u29 29) u93 93),Z758,Z758⟩,⟨Z1771,Z6392,Z1771,Z1771⟩,⟨(R u84 Z2702 84),Z7197,(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3860⟩⟩,⟨⟨⟨Z247,Z4422,Z247,Z247⟩,⟨(R u84 Z947 84),(R (R (R Z5551 u29 29) u93 93) u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),Z6752,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7547,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z443,Z4844,Z443,Z443⟩,⟨(R u57 Z1245 57),Z5802,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2275 108),Z6866,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3388⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5039,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6144,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z7070,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3639⟩,⟨⟨Z794,(R Z5394 u109 109),Z794,Z794⟩,⟨Z1817,Z6476,Z1817,Z1817⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7262,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4018 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z800,(R (R Z5418 u29 29) u93 93),Z800,Z800⟩,⟨Z1831,Z6576,Z1831,Z1831⟩,⟨Z2825,(R Z7270 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u102 Z288 102),Z4450,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z969,(R (R Z5557 u29 29) u93 93),Z969,Z969⟩,⟨Z2030,Z6759,Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R Z7603 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4885 u117 117),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u121 Z1277 121),Z5814,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6872 u52 52),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3417⟩,⟨⟨(R u46 Z656 46),(R (R Z5194 u29 29) u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6172,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7079,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z5440,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1861 108),Z6656,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7313,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4614,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1070 u93 93),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z2072 102),Z6786,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7774 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z503,Z4939,Z503,Z503⟩,⟨Z1358,Z5860,Z1358,Z1358⟩,⟨(R u63 Z2407 63),Z6898,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3470⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5231 u29 29) u93 93) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z6248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z7145,Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4266,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),Z5491,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1956 102),Z6719,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2929 u88 88),Z7420,(R Z2929 u88 88),(R Z2929 u88 88)⟩⟩,⟨⟨(R u7 Z341 7),Z4702,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,Z5632,Z1121,Z1121⟩,⟨Z2200,Z6809,Z2200,Z2200⟩,⟨Z3321,Z7820,Z3321,Z3321⟩⟩,⟨⟨Z548,(R (R Z4966 u29 29) u93 93),Z548,Z548⟩,⟨(R u92 (R u84 Z1422 84) 92),Z6008,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u46 Z2456 46),Z6939,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3545⟩,⟨⟨(R u71 Z733 71),Z5304,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6332,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2661,(R Z7170 u52 52),Z2661,Z2661⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4374 u29 29) u93 93),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z909,(R (R (R Z5517 u29 29) u93 93) u117 117),Z909,Z909⟩,⟨(R u7 Z1990 7),Z6740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7473,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4817 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u24 Z1198 24),Z5691,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2222 108),Z6851,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3353⟩,⟨⟨(R u92 Z589 92),(R Z4998 u117 117),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u126 Z1545 126),Z6084,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2512 57),Z7045,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨Z774,Z5347,Z774,Z774⟩,⟨(R Z1788 u3 3),Z6420,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u84 Z2708 84),Z7210,(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4034 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,(R (R Z5424 u29 29) u93 93),Z807,Z807⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6596 u52 52),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u63 Z2830 63),Z7275,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4486,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2048,Z6764,Z2048,Z2048⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7611,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4898 u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5821 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2293 108),Z6877,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3427⟩,⟨⟨(R u46 Z665 46),Z5210,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u92 Z1644 92),Z6188,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2602,Z7090,Z2602,Z2602⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R (R Z4200 u29 29) u93 93),Z35,Z35⟩,⟨(R u65 Z849 65),Z5452,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1867,Z6680,Z1867,Z1867⟩,⟨(R u24 Z2888 24),Z7370,(R u24 Z2888 24),(R u24 Z2888 24)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4630 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z6791 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7789 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z518 u3 3),Z4946,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1364 u28 28),(R Z5869 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2415 63),Z6903,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3491⟩,⟨⟨(R Z704 u110 110),Z5240,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1701 65),Z6272,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,(R Z7150 u52 52),Z2642,Z2642⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4288,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),Z5497,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1963 102),Z6725,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2945 57),Z7454,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4736,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u88 88),(R Z5639 u117 117),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2207,Z6813,Z2207,Z2207⟩,⟨Z3325,(R Z7830 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4972 u29 29) u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z6028,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6944 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3550⟩,⟨⟨(R u71 Z742 71),(R (R Z5328 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6352,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2665,Z7181,Z2665,Z2665⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4394 u29 29) u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z932,(R (R (R Z5524 u29 29) u93 93) u109 109),Z932,Z932⟩,⟨(R u7 Z1996 7),Z6745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7493,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4821 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),(R Z5702 u117 117),(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨Z2241,Z6857,Z2241,Z2241⟩,Z3373⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5027,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u63 Z1560 63),Z6104,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2521 57),Z7050,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3615⟩,⟨⟨Z779,Z5360,Z779,Z779⟩,⟨Z1794,Z6440,Z1794,Z1794⟩,⟨Z2713,Z7222,Z2713,Z2713⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5428 u29 29) u93 93),Z811,Z811⟩,⟨(R u108 Z1849 108),Z6612,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2837,(R Z7285 u52 52),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),Z4502,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1012 84),(R (R Z5567 u29 29) u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2054 u38 38),Z6774,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z7616 u52 52),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4923 u29 29) u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u92 Z1317 92),(R Z5829 u109 109),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,Z3437⟩,⟨⟨Z681,(R Z5218 u117 117),Z681,Z681⟩,⟨(R u1 Z1663 1),Z6212,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u122 122),Z7101,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4226,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5479,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6708,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨Z2910,Z7398,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,Z5596,Z1082,Z1082⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6797,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3304 126),Z7800,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z535,Z4954,Z535,Z535⟩,⟨(R u92 Z1372 92),Z5968,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2423,Z6912,Z2423,Z2423⟩,Z3503⟩,⟨⟨(R u7 Z713 7),(R Z5277 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6292,Z1712,Z1712⟩,⟨Z2647,Z7155,Z2647,Z2647⟩,Z3786⟩⟩,⟨⟨⟨Z87,Z4306,Z87,Z87⟩,⟨(R u84 Z901 84),(R Z5504 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6730,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2954 121),Z7463,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4780 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5647 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),Z6822,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3331,(R Z7846 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z574,(R (R Z4976 u29 29) u93 93),Z574,Z574⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6044,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2489,(R Z7007 u52 52),Z2489,Z2489⟩,Z3566⟩,⟨⟨(R u71 Z749 71),(R (R Z5334 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,Z6376,Z1767,Z1767⟩,⟨Z2697,Z7193,Z2697,Z2697⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z5528 u29 29) u93 93) u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2012 71),Z6749,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7537 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4832,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5790 u109 109),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6862,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3384⟩,⟨⟨Z626,(R Z5034 u109 109),Z626,Z626⟩,⟨(R Z1600 u93 93),Z6120,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2542 121),Z7065,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩,⟨⟨Z787,(R Z5390 u109 109),Z787,Z787⟩,⟨Z1814,Z6464,Z1814,Z1814⟩,⟨(R (R Z2743 u54 54) u61 61),Z7231,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4092 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z5436,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1853 108),Z6636,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2857,Z7294,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z320 71),Z4598,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R Z5572 u29 29) u93 93),(R (R (R Z1044 u5 5) u23 23) u29 29),(R (R (R Z1044 u5 5) u23 23) u29 29)⟩,⟨(R u102 Z2067 102),Z6780,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z3199 126),(R Z7658 u52 52),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z493,(R Z4933 u117 117),Z493,Z493⟩,⟨(R Z1339 u122 122),(R Z5853 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6893,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3446⟩,⟨⟨Z689,(R (R (R Z5227 u29 29) u93 93) u109 109),Z689,Z689⟩,⟨(R u1 Z1674 1),Z6232,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2625,Z7110,Z2625,Z2625⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4238 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R Z5485 u109 109),Z873,Z873⟩,⟨(R (R Z1923 u109 109) u117 117),Z6715,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2925,Z7406,Z2925,Z2925⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4676,(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1109,(R Z5626 u109 109),Z1109,Z1109⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6801,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3317,(R Z7810 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z543,Z4961,Z543,Z543⟩,⟨(R u92 Z1376 92),Z5984,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6925,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3519⟩,⟨⟨(R u7 Z720 7),(R (R Z5288 u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,Z6316,Z1741,Z1741⟩,⟨Z2656,Z7162,Z2656,Z2656⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4342,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),(R (R (R Z5513 u29 29) u93 93) u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1981 7),Z6734,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z7468,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4806,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z5675,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2217 108),(R Z6827 u52 52),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3339⟩,⟨⟨(R u108 Z579 108),Z4984,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1539 126),Z6068,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2500,Z7038,Z2500,Z2500⟩,Z3574⟩,⟨⟨Z764,(R (R Z5338 u29 29) u93 93),Z764,Z764⟩,⟨Z1773,(R Z6396 u52 52),Z1773,Z1773⟩,⟨Z2703,Z7199,Z2703,Z2703⟩,Z3861⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4434,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z948 84),(R (R Z5552 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2019 71),Z6755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7550 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z446,Z4847,Z446,Z446⟩,⟨(R u121 Z1265 121),(R Z5803 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6867 u52 52),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3390⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5040,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1604 u127 127),Z6148,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2560,Z7074,Z2560,Z2560⟩,Z3642⟩,⟨⟨Z796,Z5397,Z796,Z796⟩,⟨Z1818,Z6484,Z1818,Z1818⟩,⟨(R u126 Z2813 126),Z7265,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3994 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35816 ok35816)
