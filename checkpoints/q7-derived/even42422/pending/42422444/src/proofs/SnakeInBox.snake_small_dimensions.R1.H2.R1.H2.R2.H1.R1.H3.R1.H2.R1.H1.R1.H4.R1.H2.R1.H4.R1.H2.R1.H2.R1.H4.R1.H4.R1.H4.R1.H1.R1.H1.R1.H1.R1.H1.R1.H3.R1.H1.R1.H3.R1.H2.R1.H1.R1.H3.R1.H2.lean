import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060401228) (lf 828755801064947750) (lf 57349)) (node (lf 57727112241189) (lf 136351656640566) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 6125012663782550487052) (lf 893021) (lf 893021))) (node (node (lf 9195012228) (lf 136349911810076) (lf 7453376422963449479230) (lf 9195012228)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (node (lf 1810525) (lf 1130525563401519142) (lf 1810525) (lf 1810525)) (node (lf 3277089) (lf 738671705165398036) (lf 3277089) (lf 3277089))) (node (node (lf 116558232961156) (lf 1026920777309929512) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 139646433149000) (lf 16644513974) (lf 16644513974)) (node (lf 61029808136231) (lf 666607513789169672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 909809593067241494) (lf 3408215) (lf 3408215))) (node (node (lf 6375612447) (lf 8412535047308448284716) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 9371981937213971415130) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974947) (lf 747672311913824264) (lf 974947) (lf 974947)) (node (lf 1026906486276390940) (lf 909817289648668704) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1204359) (lf 136348770959446) (lf 7453340380972290916390) (lf 1204359)) (node (lf 10994736874783047434250) (lf 100062672289846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544182333624451366932) (lf 137999044313114) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902398014) (lf 76972793528332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95118293049477) (lf 85767678951452) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 136354743648356) (lf 11879702701) (lf 11879702701)) (node (lf 69825364451407) (lf 909823890007081008) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 7305649324896429572116) (lf 3309867) (lf 3309867))) (node (node (lf 5972959255) (lf 105558217064488) (lf 5972959255) (lf 5972959255)) (node (lf 106115691372703) (lf 1035944469373550668) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273498697) (lf 6124994647185017716744) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408231) (lf 7969786155846221561878) (lf 3408231) (lf 3408231))) (node (node (lf 4362346525) (lf 8486367059599694495788) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 137997836353544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 882806691161735176) (lf 2023651) (lf 2023651)) (node (lf 11543863340) (lf 118759604551712) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 2483134469) (lf 85767678656540) (lf 7453376411968333201450) (lf 2483134469)) (node (lf 97318390292621) (lf 9371972910223507357750) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641470535) (lf 138000118136864) (lf 52232641470535) (lf 52232641470535)) (node (lf 3383707) (lf 909828289194442764) (lf 3383707) (lf 3383707))) (node (node (lf 1433759) (lf 1116978477548617756) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 1026926274868248640) (lf 34638307680295) (lf 34638307680295)) (node (lf 6778806339) (lf 1130525565012131902) (lf 6778806339) (lf 6778806339)) (node (lf 3522869) (lf 855785094202769428) (lf 3522869) (lf 3522869))) (node (node (lf 87421711769747) (lf 119852807847976) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926222913568) (lf 139646433312844) (lf 175926222913568) (lf 175926222913568)) (node (lf 58830516477995) (lf 7969687068957837836296) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 7969903249436533407766) (lf 3408249) (lf 3408249))) (node (node (lf 12013887651) (lf 1144008871808434220) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 74775045931016) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147479) (lf 8191246156226359771144) (lf 8121147479) (lf 8121147479)) (node (lf 622603) (lf 111057654333472) (lf 622603) (lf 622603)))) (node (node (node (lf 188423) (lf 819740899189112860) (lf 972881985465417790) (lf 188423)) (node (lf 1433647) (lf 15301640264) (lf 1433647) (lf 1433647)) (node (lf 16711885013) (lf 138001058660388) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 7969669061156398088212) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 94562832187432) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 125351037075528) (lf 135802102669479) (lf 135802102669479)) (node (lf 13134568226422339960868) (lf 1130534363252768862) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3342663) (lf 8191246162823429537812) (lf 3342663) (lf 3342663))) (node (node (lf 10478164982626875768844) (lf 136347495612456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13356277955) (lf 1144030862041235540) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833871) (lf 6493992579054663139336) (lf 61030076833871) (lf 61030076833871)) (node (lf 3383707) (lf 7453232287984164061210) (lf 3383707) (lf 3383707))) (node (node (lf 125355869642884) (lf 1026915280154820652) (lf 125355869642884) (lf 125355869642884)) (node (lf 14631395466) (lf 1130534357749841932) (lf 14631395466) (lf 14631395466)) (node (lf 1693419988264484952) (lf 6272559594774731063308) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 16643981323) (lf 828759099465662500) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 286731) (lf 9329000524) (lf 7305703377987562766374) (lf 286731)) (node (lf 26940786647049) (lf 100060658991158) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698586323) (lf 1130496975025029142) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 7231817308207136849932) (lf 2056381) (lf 2056381))) (node (node (lf 221195) (lf 8043645193033766928412) (lf 8781560010671462629438) (lf 221195)) (node (lf 16040583343) (lf 14630469718) (lf 16040583343) (lf 16040583343)) (node (lf 6241820749) (lf 138001058709546) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 101165002129428) (lf 3162407) (lf 3162407))) (node (node (lf 5838921751) (lf 12885426216) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 1035953265466703944) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526599) (lf 6493920521460625080328) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473755) (lf 6272631657866327261206) (lf 3473755) (lf 3473755))) (node (node (lf 4228112407) (lf 11543347244) (lf 4228112407) (lf 4228112407)) (node (lf 116561454579844) (lf 9150621013826612281444) (lf 116561454579844) (lf 116561454579844)) (node (lf 1007699) (lf 7231889363602151653384) (lf 1007699) (lf 1007699)) (node (lf 85771235967004) (lf 101166210138144) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1335435) (lf 126453166194790) (lf 8191264187117543702566) (lf 1335435)) (node (lf 95668988559498) (lf 954863183674900534) (lf 95668988559498) (lf 95668988559498)) (node (lf 119311307530389) (lf 1130500273828397082) (lf 119311307530389) (lf 119311307530389)) (node (lf 1148555360443678910) (lf 7969732107153134878732) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 94568470126730) (lf 1116978477548535836) (lf 94568470126730) (lf 94568470126730)) (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 12913288357382309134366) (lf 1130534360165761072) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440941) (lf 6494001592850987663380) (lf 3440941) (lf 3440941))) (node (node (lf 5972860937) (lf 1026926274868150312) (lf 5972860937) (lf 5972860937)) (node (lf 140200551833775) (lf 125351037157452) (lf 140200551833775) (lf 140200551833775)) (node (lf 57731273269289) (lf 7231799291609604079624) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391851) (lf 999900282413105174) (lf 3391851) (lf 3391851))) (node (node (lf 2617548835) (lf 94563771940908) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 1130500272620437512) (lf 126457193447558) (lf 126457193447558)) (node (lf 2056403) (lf 999900281473581064) (lf 2056403) (lf 2056403)) (node (lf 981879286095626284) (lf 972881979022753824) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 10000343173) (lf 85769020833820) (lf 909820590197129258) (lf 10000343173)) (node (lf 103915728511141) (lf 12885524544) (lf 103915728511141) (lf 103915728511141)) (node (lf 103367511405016791359471638) (lf 134703328296992) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 1071957875780075532) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 981870487788011548) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 8412670166292385923136) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789603) (lf 1103500669115629636) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 972878684514615316) (lf 3277119) (lf 3277119))) (node (node (lf 8043492070650799079562) (lf 136347495530536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557171377) (lf 1035944469373567060) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 747672307484590088) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 972859989864153110) (lf 3506553) (lf 3506553))) (node (node (lf 55528357437477) (lf 8486457131592242069548) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1130484879725854732) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 8191264170624869285896) (lf 8523800631) (lf 8523800631)) (node (lf 704523) (lf 130849266532384) (lf 704523) (lf 704523)))) (node (node (node (lf 1237127) (lf 8412535038512355262492) (lf 972885284000301124) (lf 1237127)) (node (lf 7449485359) (lf 17046683720) (lf 7449485359) (lf 7449485359)) (node (lf 52233044189211) (lf 1130525563267301412) (lf 52233044189211) (lf 52233044189211)) (node (lf 3408153) (lf 6051225691885624573972) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 981879282806915112) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 139646433067080) (lf 100617327796375) (lf 100617327796375)) (node (lf 1099008066820260004) (lf 5682227753418909384712) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375437) (lf 909808495569223700) (lf 3375437) (lf 3375437))) (node (node (lf 103914386137229) (lf 119853881704488) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 1117012562409111638) (lf 13624729795) (lf 13624729795)) (node (lf 13503584176538449985582) (lf 7453223270889304653832) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 774704906874748956) (lf 909828290133966874) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 88859811084653856798556166) (lf 9150620983040286703660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 1130488178797658132) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369)) (node (lf 1035933476740448320) (lf 7969786163542802956324) (lf 1035933476740448320) (lf 1035933476740448320))))) (node (node (node (node (lf 548899) (lf 1035944471588290644) (lf 855785095410728998) (lf 548899)) (node (lf 10920940888539839889416) (lf 1026920777310076982) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698569875) (lf 1103489670912180246) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 747674506507845644) (lf 1810621) (lf 1810621))) (node (node (lf 1269899) (lf 954848888547246108) (lf 972885278631592004) (lf 1269899)) (node (lf 35737416605737) (lf 17046683734) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853205) (lf 1103492970789290026) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 909808493555613716) (lf 3309863) (lf 3309863))) (node (node (lf 86871553228934) (lf 704552) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 126450951569480) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 7969732112650693017622) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (node (lf 125358554259588) (lf 1144050653250650218) (lf 125358554259588) (lf 125358554259588)) (node (lf 679987) (lf 765686710423339016) (lf 679987) (lf 679987)) (node (lf 1105960) (lf 909820588183601184) (lf 1105960) (lf 1105960)))) (node (node (node (lf 1597603) (lf 136348770959466) (lf 7969786166841337839658) (lf 1597603)) (node (lf 59926672416811) (lf 1035927976699150390) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510599237781) (lf 1130512368456482842) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139))) (node (node (lf 253959) (lf 8486457122796149047324) (lf 253959) (lf 253959)) (node (lf 12282388643) (lf 954868679756546112) (lf 12282388643) (lf 12282388643)) (node (lf 139652943790238) (lf 138003608961118) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244337) (lf 8781397857995132813332) (lf 3244337) (lf 3244337))) (node (node (lf 1261056276323024904) (lf 116553870278696) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1144019871287656606) (lf 1026940568519524428) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 66527500509225) (lf 8191029983444245594120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 7305793441184017317910) (lf 3285391) (lf 3285391))) (node (node (lf 6644129827) (lf 94565114118188) (lf 6644129827) (lf 6644129827)) (node (lf 57729259987013) (lf 1130511267736879112) (lf 57729259987013) (lf 57729259987013)) (node (lf 1728691) (lf 855758702970912776) (lf 1728691) (lf 1728691)) (node (lf 12214951990) (lf 999906875724562464) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 11074117765) (lf 774704902915325980) (lf 101166881767472) (lf 11074117765)) (node (lf 103915460010125) (lf 125357211287616) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973401685) (lf 138002265882656) (lf 5973401685) (lf 5973401685)) (node (lf 3260685) (lf 909804097522712588) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 9371972895929856196636) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 8486484164185122619456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 1130525565549002822) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 7305766418486741418004) (lf 3440961) (lf 3440961))) (node (node (lf 1286173) (lf 1026937269984591912) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 8412697198885266473044) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693645) (lf 882780298318970888) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 855768595756744730) (lf 3375485) (lf 3375485))) (node (node (lf 88255274378863047984037892) (lf 1026915279752052780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 1130493675819008012) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114800375) (lf 972852293282758664) (lf 17114800375) (lf 17114800375)) (node (lf 15301640203) (lf 7453232293481722200100) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1140924421) (lf 10469572636) (lf 108864000032838) (lf 1140924421)) (node (lf 4228243495) (lf 15301640268) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1130500274633703462) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 828747003763834900) (lf 3195163) (lf 3195163))) (node (node (lf 5704491029) (lf 1116987273641295912) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 1035944469373550664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 7305604289999667413014) (lf 3490125) (lf 3490125))) (node (node (lf 990895282651873428) (lf 1117018059967332392) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235375299) (lf 1144039658134208598) (lf 15235375299) (lf 15235375299)) (node (lf 17114718383) (lf 6494001586253917896712) (lf 17114718383) (lf 17114718383)) (node (lf 10469212171) (lf 7453376403172240179226) (lf 10469212171) (lf 10469212171))) (node (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124496039062568972) (lf 1130496974890811412) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905573990584) (lf 666609717644263436) (lf 136905573990584) (lf 136905573990584)) (node (lf 9328754760) (lf 909828290805055524) (lf 9328754760) (lf 9328754760))))) (node (node (node (node (lf 1204357) (lf 125353386082390) (lf 972878685722574886) (lf 1204357)) (node (lf 58826892337187) (lf 1144014369366540342) (lf 58826892337187) (lf 58826892337187)) (node (lf 51132995624981) (lf 1130522263792844822) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826975096895) (lf 882782497342226444) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 42334217805837) (lf 85769021095964) (lf 1071965570348154950) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 136354072559706) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803997) (lf 1130534359763107882) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 6125057704176870785044) (lf 3162411) (lf 3162411))) (node (node (lf 2214780949) (lf 868392) (lf 2214780949) (lf 2214780949)) (node (lf 11732696719620923834398) (lf 1144050653250650184) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1108012517094375590) (lf 666607518621007880) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457381) (lf 7453232285785140805654) (lf 3457381) (lf 3457381))) (node (node (lf 14966841503) (lf 139649520484396) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 1130484879457419272) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007267) (lf 7453277314084833198088) (lf 2007267) (lf 2007267)) (node (lf 125351036780555) (lf 96764002959392) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 1409359877) (lf 10469310492) (lf 101166479114282) (lf 1409359877)) (node (lf 59926672416805) (lf 8486484158687564480566) (lf 59926672416805) (lf 59926672416805)) (node (lf 9002984002601856041108) (lf 137999044902938) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 765688909446594572) (lf 3293443) (lf 3293443))) (node (node (lf 1302667) (lf 981870486714236956) (lf 1302667) (lf 1302667)) (node (lf 20669939732) (lf 105560230395968) (lf 20669939732) (lf 20669939732)) (node (lf 14899970264) (lf 1130511271360757822) (lf 14899970264) (lf 14899970264)) (node (lf 3391797) (lf 765693307493105684) (lf 3391797) (lf 3391797))) (node (node (lf 10404098780955983101962) (lf 136347495497768) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581121) (lf 125351439925324) (lf 1581121) (lf 1581121)) (node (lf 59930564976683) (lf 6272586614173472079880) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 7453376400973216923670) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 981879282807177260) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 1103500665089097736) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007253) (lf 8191237149027105013768) (lf 2007253) (lf 2007253)) (node (lf 12886040640) (lf 999907975236206624) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 13221798021) (lf 8412490002516081475612) (lf 909823888732012592) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 622664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426865737) (lf 138004682096672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 6493929535256949604372) (lf 3244303) (lf 3244303))) (node (node (lf 5570256915) (lf 9372062967922403770396) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 1144019866924957760) (lf 101717107957911) (lf 101717107957911)) (node (lf 13134568226422340206660) (lf 138002266128458) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3162439) (lf 7969876226739257507860) (lf 3162439) (lf 3162439))) (node (node (lf 18143888187405) (lf 119852807929896) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 9371927890719907987540) (lf 5033730115) (lf 5033730115)) (node (lf 1941677) (lf 999873890375434248) (lf 1941677) (lf 1941677)) (node (lf 3473789) (lf 972862187813208090) (lf 3473789) (lf 3473789))) (node (node (lf 125355869642914) (lf 8486484153190006341676) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 1130507969470382092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114783927) (lf 5682263784414951669772) (lf 17114783927) (lf 17114783927)) (node (lf 868359) (lf 828755800930730020) (lf 868359) (lf 868359)))) (node (node (node (lf 4899282953) (lf 119857237147676) (lf 1071967774337515594) (lf 4899282953)) (node (lf 11879702695) (lf 17046683724) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029675210) (lf 1130507971215212582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 7453178241490100633620) (lf 3391773) (lf 3391773))) (node (node (lf 117108525670533) (lf 100060658843688) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 125351037157448) (lf 136902151184567) (lf 136902151184567)) (node (lf 65427989127207) (lf 7969624018563054534664) (lf 65427989127207) (lf 65427989127207)) (node (lf 3473749) (lf 792716001010778134) (lf 3473749) (lf 3473749))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1144050653250650198) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958065) (lf 7305658325498614562824) (lf 1958065) (lf 1958065)) (node (lf 954848891969896476) (lf 8781559990880253329434) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1035927981531652230) (lf 119858981978166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 1130512368053829652) (lf 7449731147) (lf 7449731147)) (node (lf 1007707) (lf 6272568601973985820684) (lf 1007707) (lf 1007707)) (node (lf 136348502523976) (lf 7453340379872779288612) (lf 136348502523976) (lf 136348502523976)))))) (node (node (node (node (node (lf 155653) (lf 119856096297036) (lf 7453250308979743342630) (lf 155653)) (node (lf 26940786663433) (lf 139650191573046) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 137998775877654) (lf 5839167571) (lf 5839167571)) (node (lf 208915397443676) (lf 6272586616372495335436) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1122438) (lf 139648446742556) (lf 7969903271426765963326) (lf 1122438)) (node (lf 16040452267) (lf 14227947604) (lf 16040452267) (lf 16040452267)) (node (lf 6241869909) (lf 137999850209318) (lf 6241869909) (lf 6241869909)) (node (lf 3293473) (lf 747678904554356756) (lf 3293473) (lf 3293473))) (node (node (lf 954848892909928580) (lf 1035927976698888232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 1026940568519524424) (lf 136352328261814) (lf 136352328261814)) (node (lf 108203214782563847118798918) (lf 6051198663690790535176) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 972859988789952534) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 819749697295401004) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1117012562409242714) (lf 125908377182403) (lf 125908377182403)) (node (lf 974931) (lf 8781397851398063046664) (lf 974931) (lf 974931)) (node (lf 1035913685262712860) (lf 972867685371379744) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1335431) (lf 1026940571136852058) (lf 855775195645329446) (lf 1335431)) (node (lf 783720904639398026) (lf 8043735279319965663286) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544200348022960848916) (lf 1130493676758532122) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310388959) (lf 6125057699778824273932) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 774704907278172292) (lf 981870486714155036) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460911) (lf 139653278580836) (lf 12953460911) (lf 12953460911)) (node (lf 69825364418639) (lf 1130514568956166192) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326251) (lf 7453223277486374420500) (lf 3326251) (lf 3326251))) (node (node (lf 5972877321) (lf 954868679756480552) (lf 5972877321) (lf 5972877321)) (node (lf 140200686117047) (lf 116555346772044) (lf 140200686117047) (lf 140200686117047)) (node (lf 57731273498665) (lf 6493929528659879837704) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457383) (lf 855785094336987158) (lf 3457383) (lf 3457383))) (node (node (lf 4362346513) (lf 9371810775139363586092) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768226848774) (lf 1130493675550572552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023635) (lf 891813890416492552) (lf 2023635) (lf 2023635)) (node (lf 94563100622859) (lf 122058139484192) (lf 94563100622859) (lf 94563100622859)))) (node (node (node (lf 4630618117) (lf 981870486713860124) (lf 891806191687614506) (lf 4630618117)) (node (lf 130304007577771) (lf 9371981917422762115126) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 138000520839200) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 972878683977744396) (lf 3178761) (lf 3178761))) (node (node (lf 95668115947654) (lf 1144000075715493916) (lf 95668115947654) (lf 95668115947654)) (node (lf 34638307680279) (lf 105560230428736) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181492323) (lf 138001460822078) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 882806691967041556) (lf 3359031) (lf 3359031))) (node (node (lf 120407194837147) (lf 125351037075496) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421881) (lf 1144050653250650188) (lf 106115691421881) (lf 106115691421881)) (node (lf 109412288176133265261609034) (lf 8191047997842755108872) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 8191264178321450680342) (lf 3424633) (lf 3424633))) (node (node (lf 15235113123) (lf 954857684774584364) (lf 15235113123) (lf 15235113123)) (node (lf 12101532535098123534404) (lf 137997836943368) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8121147447) (lf 891787499989942280) (lf 8121147447) (lf 8121147447)) (node (lf 1138764) (lf 1071967769371164704) (lf 1138764) (lf 1138764)))) (node (node (node (lf 319495) (lf 7822239228152575868956) (lf 999903583229689918) (lf 319495)) (node (lf 3288719403) (lf 15435874376) (lf 3288719403) (lf 3288719403)) (node (lf 16644776148) (lf 1130507971080994852) (lf 16644776148) (lf 16644776148)) (node (lf 3277079) (lf 8191029990041315360788) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 94563100622888) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 126450682921032) (lf 135802102669463) (lf 135802102669463)) (node (lf 125909316706469) (lf 138004682096744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 891794097059708948) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 139646433148968) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1026940568519524438) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324303) (lf 828752500516749320) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 7453250302382673575962) (lf 3408255) (lf 3408255))) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 119860392116362) (lf 675621316220600340) (lf 119860392116362) (lf 119860392116362)) (node (lf 206716307161192) (lf 6493920523659648335884) (lf 206716307161192) (lf 206716307161192)) (node (lf 16644137080) (lf 7010555471708161441828) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 548875) (lf 136348770959436) (lf 7453277330577507614758) (lf 548875)) (node (lf 57727649128485) (lf 954863182198407222) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916739) (lf 1130500273559961622) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 7305604284502109274124) (lf 2007277) (lf 2007277))) (node (node (lf 352267) (lf 8412580074508629049372) (lf 7453376426261984362564) (lf 352267)) (node (lf 8781505959783715651750) (lf 15301640278) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6241820701) (lf 1130507971483648042) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 855765297221861396) (lf 3211559) (lf 3211559))) (node (node (lf 84023517546408279781031942) (lf 589864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 125351439925320) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526567) (lf 828743704423596040) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 6493992586751244533782) (lf 3162463) (lf 3162463))) (node (node (lf 6375596055) (lf 116559775957036) (lf 6375596055) (lf 6375596055)) (node (lf 125357547602052) (lf 1117018059967381604) (lf 125357547602052) (lf 125357547602052)) (node (lf 1007667) (lf 7305676339897124077576) (lf 1007667) (lf 1007667)) (node (lf 1116978478823964700) (lf 909818389160312864) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1597579) (lf 1117019160754192486) (lf 909818391173873702) (lf 1597579)) (node (lf 1417261) (lf 9371900852629469298742) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 138001058578458) (lf 121510330785941) (lf 121510330785941)) (node (lf 1148555360443547838) (lf 738667311682322444) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 139271) (lf 1144000075715411996) (lf 139271) (lf 139271)) (node (lf 450611) (lf 16643981418) (lf 450611) (lf 450611)) (node (lf 17114587355) (lf 138001461477438) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325))) (node (node (lf 5972959241) (lf 105560230330408) (lf 5972959241) (lf 5972959241)) (node (lf 140200551833759) (lf 126450683002956) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500738633) (lf 7305586267904576503816) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 101165136936982) (lf 3441003) (lf 3441003))) (node (node (lf 2885984291) (lf 981879282807144492) (lf 2885984291) (lf 2885984291)) (node (lf 15436669062) (lf 138001058430984) (lf 15436669062) (lf 15436669062)) (node (lf 2056371) (lf 101164197412872) (lf 2056371) (lf 2056371)) (node (lf 94567328989228) (lf 104460584468512) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 11074084997) (lf 1144000075715117084) (lf 855785096081817648) (lf 11074084997)) (node (lf 97318390243469) (lf 116561118134336) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 138001863180320) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 7453340366678639755276) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 9150566931048665137180) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161687) (lf 981890277923536960) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 999900282278887444) (lf 3309887) (lf 3309887))) (node (node (lf 981871590655615114) (lf 139646433067048) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 869299194305118384) (lf 116555346788436) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315742821) (lf 792708304429383688) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 747682203089240090) (lf 3539321) (lf 3539321))) (node (node (lf 6778331173) (lf 954857686116761644) (lf 6778331173) (lf 6778331173)) (node (lf 50033081294923) (lf 1130485979237498892) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986798679) (lf 909801898499457032) (lf 7986798679) (lf 7986798679)) (node (lf 1138774) (lf 6494001601647080685604) (lf 1138774) (lf 1138774)))) (node (node (node (lf 1368199) (lf 8486322014807327686684) (lf 999906881764573252) (lf 1368199)) (node (lf 3154468903) (lf 14227767372) (lf 3154468903) (lf 3154468903)) (node (lf 51133398212635) (lf 137999715991588) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490073) (lf 6125012668180596998164) (lf 3490073) (lf 3490073))) (node (node (lf 172051) (lf 1026915279751708712) (lf 172051) (lf 172051)) (node (lf 105015642742935) (lf 116554004594760) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099004218327990436) (lf 630578716770140168) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 8781559987581718446100) (lf 3391821) (lf 3391821))) (node (node (lf 121506572181645) (lf 1117012562409111592) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 1144034160575987798) (lf 14161600707) (lf 14161600707)) (node (lf 13503584176538181550126) (lf 7969732104954111623176) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 774704907143184412) (lf 972878684917268506) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 88859811120685952419553286) (lf 1116987273641803820) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710733) (lf 137998641659924) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905708437720) (lf 7453151215494289850380) (lf 136905708437720) (lf 136905708437720)) (node (lf 105562445267008) (lf 792723701350400036) (lf 105562445267008) (lf 105562445267008))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561544788) (lf 882806693175001126) (lf 77978150488493595035746308)) (node (lf 10920940892388331913224) (lf 1035927976699035702) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 981901281160872082) (lf 1130511268676403222) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1126034063100707004) (lf 765688905285763084) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1400971) (lf 85767678918684) (lf 909835983359918150) (lf 1400971)) (node (lf 26941055115281) (lf 125358956118106) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 972858889278324756) (lf 3326247) (lf 3326247))) (node (node (lf 100065692762246) (lf 14630469672) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956079) (lf 1117019159478976584) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365720846534) (lf 7453151213295266594824) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375461) (lf 738672809240461334) (lf 3375461) (lf 3375461))) (node (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 13651140118577370775602) (lf 828759097586614280) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 1138728) (lf 93465468026912) (lf 1138728) (lf 1138728)))) (node (node (node (lf 7158066364012550996100) (lf 139646433312779) (lf 792726999885283370) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 100062672371766) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1103492969715548186) (lf 119311307415701) (lf 119311307415701)) (node (lf 3219847) (lf 747674510937079820) (lf 3219847) (lf 3219847))) (node (node (lf 385055) (lf 954848890023739420) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 105558888218688) (lf 12282388627) (lf 12282388627)) (node (lf 1827037) (lf 16443179112) (lf 1827037) (lf 1827037)) (node (lf 3260721) (lf 7305676346494193844244) (lf 3260721) (lf 3260721))) (node (node (lf 1261056276323008520) (lf 5771952168) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1144019871287591070) (lf 1035947767908483148) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13282196222757233557544) (lf 675614717875765256) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309935) (lf 7969876227838769135638) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 1116987273641525292) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224480056518695862450) (lf 7305793433487435923464) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 864791188308672523) (lf 107759119400992) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 13221601413) (lf 7822194192156302082076) (lf 7453340386469849055280) (lf 13221601413)) (node (lf 130303739076749) (lf 12885770304) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 138003205521440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 5682272796012252938260) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 9371981903129110954012) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 9150566950839874437184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 55531981545509) (lf 138001997692998) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522881) (lf 7453340371076686266388) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236565) (lf 1035944469373550632) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115490054320) (lf 8486484175180238897236) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693613) (lf 891787497707929608) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 882790193923620890) (lf 3391869) (lf 3391869))) (node (node (lf 125905692565667) (lf 1035922479141011500) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1130494775330652172) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130791) (lf 999873891047030792) (lf 16712130791) (lf 16712130791)) (node (lf 15301959780) (lf 7969741127546529169444) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 4899020805) (lf 10469605404) (lf 1071965575314260038) (lf 4899020805)) (node (lf 7449468967) (lf 15435874380) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 134702523793446) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 7010456383720266088468) (lf 3244315) (lf 3244315))) (node (node (lf 696341) (lf 1144008871808172072) (lf 696341) (lf 696341)) (node (lf 9076626847213796245654) (lf 116555346772040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731273482279) (lf 6493884492663606050824) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375445) (lf 7453178242589612261398) (lf 3375445) (lf 3375445))) (node (node (lf 990895282651873420) (lf 1144039658134208552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 126450951569494) (lf 1613893) (lf 1613893)) (node (lf 139654017630382) (lf 828753600028393480) (lf 139654017630382) (lf 139654017630382)) (node (lf 10470121500) (lf 7969885237237047148570) (lf 10470121500) (lf 10470121500))) (node (node (lf 819750800901554310) (lf 12214403126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285601103884) (lf 1130500273425743892) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2056315) (lf 8781316788803793485836) (lf 2056315) (lf 2056315)) (node (lf 9060401224) (lf 972878685588357156) (lf 9060401224) (lf 9060401224))))) (node (node (node (node (lf 1335429) (lf 126452897726550) (lf 999900283486847014) (lf 1335429)) (node (lf 10994466657705893576714) (lf 954863182198439990) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132995510293) (lf 1130525562327777302) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826438225983) (lf 891789696731185164) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 80999653353768227677749252) (lf 1116978477548503068) (lf 999910174930747466) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 139652607492186) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 138001058758704) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 6493992585651732906004) (lf 3195179) (lf 3195179))) (node (node (lf 1543675913) (lf 16643981352) (lf 1543675913) (lf 1543675913)) (node (lf 96114251527134608588390430) (lf 116554004594764) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1108016365720617126) (lf 5682272789415183171592) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506533) (lf 6494019608349008805910) (lf 3506533) (lf 3506533))) (node (node (lf 999903581552459926) (lf 864785692227010604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687899719) (lf 1103464381204840456) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007251) (lf 7969786148149640167432) (lf 2007251) (lf 2007251)) (node (lf 126450682626059) (lf 104465953177632) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 2483101701) (lf 85766739132444) (lf 7453340383171314171946) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 9150566945342316298294) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002017000365523092) (lf 1130534358689366042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 1026906483659030556) (lf 1433739) (lf 1433739)) (node (lf 169328146415636) (lf 1116998268757803072) (lf 169328146415636) (lf 169328146415636)) (node (lf 1859683) (lf 1130512370872401982) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 7453277320681902964756) (lf 3424565) (lf 3424565))) (node (node (lf 85232590831888008332066826) (lf 139646433034280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1117018059967332428) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076801099) (lf 828747002958528520) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 7969885235038023893014) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 1026915279751970860) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 1130522262853320712) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023543) (lf 882780300735184904) (lf 2023543) (lf 2023543)) (node (lf 1105992) (lf 108858631045152) (lf 1105992) (lf 1105992)))) (node (node (node (lf 7231862348606289805445) (lf 9371720694350722990108) (lf 882809992917844030) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 14227767368) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973385289) (lf 1130494776941264932) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 828744804740546580) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 819749693805658152) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 116553870311496) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134568226422340206628) (lf 1130534361910591562) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211591) (lf 882786897804951572) (lf 3211591) (lf 3211591))) (node (node (lf 51129505521677) (lf 125351037157416) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 74773770272776) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 84669374922778) (lf 3506557) (lf 3506557))) (node (node (lf 1026915284114751620) (lf 981879283881033772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 666609712812425228) (lf 16577781943) (lf 16577781943)) (node (lf 1106026) (lf 7453250307880231714852) (lf 1106026) (lf 1106026)))) (node (node (node (lf 79791760605864921497911300) (lf 125354795368476) (lf 118759604682840) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 14227783764) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675162) (lf 1130512369261789222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 7969687075554907602964) (lf 3178785) (lf 3178785))) (node (node (lf 85771907383428) (lf 954863182198259752) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 126450683002952) (lf 12886417590) (lf 12886417590)) (node (lf 57731273252903) (lf 630578721601978376) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 101165136347158) (lf 3490133) (lf 3490133))) (node (node (lf 2214846491) (lf 819749695013699628) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1026940568922259546) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941681) (lf 7453232278088559411208) (lf 1941681) (lf 1941681)) (node (lf 954848892238331932) (lf 972862188887408666) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 1130514567077117972) (lf 6375989319) (lf 6375989319)) (node (lf 2089211) (lf 6493929530858903093260) (lf 2089211) (lf 2089211)) (node (lf 136348770959432) (lf 882795693897973796) (lf 136348770959432) (lf 136348770959432)))))) (node (node (node (node (node (lf 286725) (lf 125351037075467) (lf 828759099599880230) (lf 286725)) (node (lf 57727649128487) (lf 8043645207327418089526) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 1130493676490096662) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 828747003226963980) (lf 2056429) (lf 2056429))) (node (node (lf 1138699) (lf 864776895194464284) (lf 8191264200311683235902) (lf 1138699)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (node (lf 6241869901) (lf 1130534359494672422) (lf 6241869901) (lf 6241869901)) (node (lf 3178789) (lf 765693303332274196) (lf 3178789) (lf 3178789))) (node (node (lf 116558702747780) (lf 100062672109608) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644571321) (lf 1035947767908483144) (lf 16644571321) (lf 16644571321)) (node (lf 108203214782563847118798886) (lf 6124985639985762959368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 82470351667222) (lf 3359067) (lf 3359067))) (node (node (lf 4228112411) (lf 105564659515436) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1144034160576118874) (lf 125908377182341) (lf 125908377182341)) (node (lf 974899) (lf 6494019600652427411464) (lf 974899) (lf 974899)) (node (lf 1035913685531148316) (lf 90166933094432) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1597575) (lf 119856096428122) (lf 7453376409769309945894) (lf 1597575)) (node (lf 95669055742090) (lf 8412670160794827784246) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544200349672429617172) (lf 1130494776270176282) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140203773386943) (lf 6493992581253686394892) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85771370446980) (lf 1026906483658948636) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953460909) (lf 15435907174) (lf 12953460909) (lf 12953460909)) (node (lf 12913148743045081579550) (lf 1130525564072607792) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375405) (lf 7969732111551181389844) (lf 3375405) (lf 3375405))) (node (node (lf 2214764553) (lf 105558888153128) (lf 2214764553) (lf 2214764553)) (node (lf 140200686117039) (lf 1144030862041055308) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500755017) (lf 828744803935240200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 909828289865531414) (lf 3342697) (lf 3342697))) (node (node (lf 10625612834976808796176) (lf 94563100852268) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 1130494775062216712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023603) (lf 909828288926007304) (lf 2023603) (lf 2023603)) (node (lf 94567328743468) (lf 12348882976) (lf 94567328743468) (lf 94567328743468)))) (node (node (node (lf 4630683653) (lf 1026906483658653724) (lf 7969903260431649685546) (lf 4630683653)) (node (lf 103915460059301) (lf 9372062982216054931510) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151174) (lf 16845832224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 999900281742016524) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 8412697168098940895260) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 1116998268757835840) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779)) (node (lf 3211583) (lf 891813891221798932) (lf 3211583) (lf 3211583))) (node (node (lf 120407060603027) (lf 126450682921000) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 981901273039814740) (lf 106115691421873) (lf 106115691421873)) (node (lf 109412288176133265261609002) (lf 693629116385280008) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 909809595080851478) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 8043735273822407524396) (lf 1351717) (lf 1351717)) (node (lf 99135754527523827993837576) (lf 1130534357481406472) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8523800679) (lf 8781541966586139164680) (lf 8523800679) (lf 8523800679)) (node (lf 14227767307) (lf 118754235842592) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 581639) (lf 819740899860201500) (lf 104465953521726) (lf 581639)) (node (lf 3288719399) (lf 868424) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 1130512369127571492) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 675621314945531924) (lf 3293463) (lf 3293463))) (node (node (lf 12013756563) (lf 954857684640038952) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 7114162248) (lf 105015642841255) (lf 105015642841255)) (node (lf 130307497435301) (lf 5460866824533992112136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 7969903248337021779988) (lf 3162443) (lf 3162443))) (node (node (lf 103914386186389) (lf 1026940568519524392) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 1035947767908483158) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 7231862342004387381256) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441023) (lf 7453277323980437848090) (lf 3441023) (lf 3441023))) (node (node (lf 56628540153895) (lf 9371972904725949218860) (lf 56628540153895) (lf 56628540153895)) (node (lf 119860392116362) (lf 1130485979774369812) (lf 119860392116362) (lf 119860392116362)) (node (lf 206716307161176) (lf 828743704692031500) (lf 206716307161176) (lf 206716307161176)) (node (lf 17046757502) (lf 7305703376888051138596) (lf 17046757502) (lf 17046757502))))) (node (node (node (node (lf 286739) (lf 116557292945492) (lf 7969786164642314584102) (lf 286739)) (node (lf 57727112224777) (lf 100061330079798) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 138001058545686) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 7453178237092054122508) (lf 1941725) (lf 1941725))) (node (node (lf 614411) (lf 864776897476165660) (lf 7969885260326791331908) (lf 614411)) (node (lf 1450033) (lf 868438) (lf 1450033) (lf 1450033)) (node (lf 6241755165) (lf 1130511270018580522) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 882786895388737556) (lf 3227943) (lf 3227943))) (node (node (lf 100615985488019) (lf 622632) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565801250972) (lf 1117018059967332424) (lf 105565801250972) (lf 105565801250972)) (node (lf 135805726941383) (lf 7010429355525432049672) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 828752501456273430) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 11543429164) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276495052932) (lf 1144039658134257764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811091) (lf 7453250292487068925960) (lf 811091) (lf 811091)) (node (lf 94560953106443) (lf 972868784883023904) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1335443) (lf 1144040758250029158) (lf 8781559997477323096102) (lf 1335443)) (node (lf 26941055131685) (lf 981884780365398070) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112149942421) (lf 1130507970409906202) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555359906676926) (lf 6494001588452941152268) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 253969) (lf 8043735265026314502172) (lf 253969) (lf 253969)) (node (lf 417827) (lf 17046683754) (lf 417827) (lf 417827)) (node (lf 14967070879) (lf 138001998348358) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 7453232284685629177876) (lf 3178801) (lf 3178801))) (node (node (lf 1261056276323024916) (lf 1116998268757737512) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 864796144030826654) (lf 7114244172) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500738601) (lf 7453160220494521352200) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457387) (lf 7453340372176197894166) (lf 3457387) (lf 3457387))) (node (node (lf 2886000675) (lf 1026915279751938092) (lf 2886000675) (lf 2886000675)) (node (lf 126457193447558) (lf 1130507969201946632) (lf 126457193447558) (lf 126457193447558)) (node (lf 1859795) (lf 7453340364479616499720) (lf 1859795) (lf 1859795)) (node (lf 1116987273641295879) (lf 891820483057057824) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 13221568645) (lf 6715389547731715719196) (lf 909828291610361904) (lf 13221568645)) (node (lf 103915728511117) (lf 12885606464) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106603593) (lf 138001997414432) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 855760901994168332) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 9371927859933582409756) (lf 3288473609) (lf 3288473609)) (node (lf 65424633159703) (lf 1026926274868330560) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504007331) (lf 134703328591940) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 101165002719252) (lf 3350935) (lf 3350935))) (node (node (lf 981870491076804746) (lf 116554004594728) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115624304824) (lf 1117009263874195540) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315742797) (lf 101164196823048) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 765696601867157530) (lf 3187075) (lf 3187075))) (node (node (lf 6778363941) (lf 9150539918246993887276) (lf 6778363941) (lf 6778363941)) (node (lf 58829174317131) (lf 1130488178260787212) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986798647) (lf 8781559980984648679432) (lf 7986798647) (lf 7986798647)) (node (lf 14630838362) (lf 828753601907441700) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 1630343) (lf 819740901202378780) (lf 107764488405060) (lf 1630343)) (node (lf 4228243499) (lf 704588) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905995) (lf 1130534359360454692) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522841) (lf 6272586620770541846548) (lf 3522841) (lf 3522841))) (node (node (lf 1946329107) (lf 1035922479140667432) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 981901273039798344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003074083391570215076) (lf 6051162634893771505672) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440973) (lf 972858890352525332) (lf 3440973) (lf 3440973))) (node (node (lf 846763051944411276) (lf 1144034160575987752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 1035953265466703958) (lf 15235342531) (lf 15235342531)) (node (lf 17114718439) (lf 738665112659066888) (lf 17114718439) (lf 17114718439)) (node (lf 819740903148535836) (lf 101165405372442) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 88859811120685952352403462) (lf 1144008871808679980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458639373) (lf 1130493676355878932) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905708437688) (lf 7969660049559096819724) (lf 136905708437688) (lf 136905708437688)) (node (lf 1144019866924613639) (lf 882806693040783396) (lf 1144019866924613639) (lf 1144019866924613639))))) (node (node (node (node (lf 1106053) (lf 119855827861590) (lf 891813892429758502) (lf 1106053)) (node (lf 1400875) (lf 100062672257078) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 101164465258508) (lf 2089087) (lf 2089087))) (node (node (lf 1663115) (lf 1026906483658915868) (lf 8781560015069509140550) (lf 1663115)) (node (lf 35737416572945) (lf 126458467762266) (lf 35737416572945) (lf 35737416572945)) (node (lf 1810645) (lf 1130525563669954602) (lf 1810645) (lf 1810645)) (node (lf 3408169) (lf 999880487445200916) (lf 3408169) (lf 3408169))) (node (node (lf 100066162565254) (lf 15301640232) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956063) (lf 1144040757645852744) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720846502) (lf 7969660047360073564168) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391845) (lf 6494001593950499291158) (lf 3391845) (lf 3391845))) (node (node (lf 12819095703) (lf 11543593004) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 1103463281693196296) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023669) (lf 7010555456314998652936) (lf 2023669) (lf 2023669)) (node (lf 4832165895) (lf 909823886718533664) (lf 4832165895) (lf 4832165895)))) (node (node (node (lf 1089541) (lf 774704900767809564) (lf 909828291207708714) (lf 1089541)) (node (lf 59926403964941) (lf 1144014369366655030) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834406084) (lf 1130514567479771162) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 9150539909450900865052) (lf 647215) (lf 647215)) (node (lf 100067571941522) (lf 1026926274868215872) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827033) (lf 16845832296) (lf 1827033) (lf 1827033)) (node (lf 3309873) (lf 7453250299084138692628) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 125351037042728) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 119853881704524) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61030211084363) (lf 8781325793804024987656) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342703) (lf 8191237156723686408214) (lf 3342703) (lf 3342703))) (node (node (lf 11476967587) (lf 1144008871808401452) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 1103492968507588616) (lf 57730333745223) (lf 57730333745223)) (node (lf 2040053) (lf 7453367386077380771848) (lf 2040053) (lf 2040053)) (node (lf 1035927979182309430) (lf 909835981346619424) (lf 1035927979182309430) (lf 1035927979182309430)))) (node (node (node (lf 11074183301) (lf 774704903586414620) (lf 855780693203468336) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 136352327729216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973401673) (lf 138003608223776) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 675621310113693716) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 1116978477548781596) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 9371927879724791709760) (lf 105015777091763) (lf 105015777091763)) (node (lf 57731139018789) (lf 1130534361642156102) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 855765300040679444) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 116555346772008) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 981901274113589332) (lf 1597507) (lf 1597507)) (node (lf 7315497005) (lf 909801896485847048) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 891797393312579610) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 1116987273641639980) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 1130496974353940492) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130743) (lf 1071931485487693832) (lf 16712130743) (lf 16712130743)) (node (lf 15435874315) (lf 747687705076613156) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 2751602697) (lf 116558702215196) (lf 999910180299456586) (lf 2751602697)) (node (lf 7449600047) (lf 868428) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961290) (lf 101166210834470) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277083) (lf 7231817312605183361044) (lf 3277083) (lf 3277083))) (node (node (lf 5704491029) (lf 12214255656) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 1117009263874179144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61029942616135) (lf 7305541231908302716936) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 7969687076654419230742) (lf 3391829) (lf 3391829))) (node (node (lf 8117414155484147122316) (lf 1117019159478976552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55530236715075) (lf 1144040757645852758) (lf 55530236715075) (lf 55530236715075)) (node (lf 1958125) (lf 7010510420318724866056) (lf 1958125) (lf 1958125)) (node (lf 85771235688476) (lf 8191264180520473935898) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 1035923583015338118) (lf 12214435894) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 138001058529300) (lf 5302214727) (lf 5302214727)) (node (lf 1040507) (lf 675616912067182604) (lf 1040507) (lf 1040507)) (node (lf 9328836680) (lf 101166076461092) (lf 9328836680) (lf 9328836680))))) (node (node (node (node (lf 1597573) (lf 126450683002891) (lf 101166210678822) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 981884780365316150) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544200349672429731908) (lf 137998776467478) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093884496544902529118) (lf 909804095509102604) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 81000833945388945089052676) (lf 1144000075715379228) (lf 8781650089261079969866) (lf 81000833945388945089052676)) (node (lf 11215908654132681310224) (lf 126459138850916) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909938767) (lf 1130507971886301232) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 828752501322055700) (lf 3244331) (lf 3244331))) (node (node (lf 5972877333) (lf 17046683688) (lf 5972877333) (lf 5972877333)) (node (lf 11732696719070564040734) (lf 981901273039798348) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9076870067985174806694) (lf 675614713043927048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539301) (lf 7453250300183650320406) (lf 3539301) (lf 3539301))) (node (node (lf 2214846493) (lf 8043645201829859950636) (lf 2214846493) (lf 2214846493)) (node (lf 56630687883331) (lf 1130485978969063432) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007219) (lf 792708308187611144) (lf 2007219) (lf 2007219)) (node (lf 136348770959400) (lf 108863999754272) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 4630585349) (lf 85767007567900) (lf 855777394668585002) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 9371927874227233570870) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834291348) (lf 137999715434528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 1035913683047989276) (lf 1302663) (lf 1302663)) (node (lf 20669825044) (lf 1144019866924679232) (lf 20669825044) (lf 20669825044)) (node (lf 6913040483) (lf 1103492972131467326) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7969786154746709934100) (lf 3473717) (lf 3473717))) (node (node (lf 10404368998033204142090) (lf 116553870311464) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 175926223028272) (lf 1144039658134208588) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076801067) (lf 7305604282303086018568) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 94565114150956) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 1130525561388253192) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523817079) (lf 7453376393276635529224) (lf 8523817079) (lf 8523817079)) (node (lf 589835) (lf 972888576092618784) (lf 589835) (lf 589835)))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 891817192172601406) (lf 1105927)) (node (lf 8707709974640019669132) (lf 704584) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120901717) (lf 1130496975964553252) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 11543085096) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 5771984968) (lf 105015777091735) (lf 105015777091735)) (node (lf 13134550210374361710628) (lf 134704670769240) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227975) (lf 7453376399873705295892) (lf 3227975) (lf 3227975))) (node (node (lf 10477894764999764770828) (lf 126450683002920) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5570617411) (lf 1026937270387376212) (lf 5570617411) (lf 5570617411)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 6493992588950267789338) (lf 3539325) (lf 3539325))) (node (node (lf 125355399856260) (lf 9150566939844758159404) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860392116362) (lf 1130514566540247052) (lf 119860392116362) (lf 119860392116362)) (node (lf 1144050661371723958) (lf 6051198665889813790732) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 868363) (lf 7969759141945038684196) (lf 868363) (lf 868363)))) (node (node (node (lf 9195012228) (lf 126454307012636) (lf 122058139566174) (lf 9195012228)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029609626) (lf 1103492970520854566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 8191048004439824875540) (lf 3211553) (lf 3211553))) (node (node (lf 954848892909928580) (lf 100061329932328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 7114244168) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808365607) (lf 5534689829625983565832) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 882787994900365334) (lf 3539285) (lf 3539285))) (node (node (lf 2214846487) (lf 819749695282135084) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 9150612001129799385178) (lf 55531042054213) (lf 55531042054213)) (node (lf 15973843120) (lf 7969741112153366380552) (lf 15973843120) (lf 15973843120)) (node (lf 85771235803164) (lf 747687700647411744) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 26940786663461) (lf 126456051843126) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 1130525562193559572) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 7453160222693544607756) (lf 2056411) (lf 2056411)) (node (lf 139647037456456) (lf 7969885242734605287460) (lf 139647037456456) (lf 139647037456456)))))) (node (node (node (node (node (lf 548869) (lf 7114162187) (lf 7010555472807673069606) (lf 548869)) (node (lf 57727112241161) (lf 864791191127326774) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 1130494776001740822) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 7010456379322219577356) (lf 2056413) (lf 2056413))) (node (node (lf 106507) (lf 7822284264148849655836) (lf 909831585313407038) (lf 106507)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (node (lf 6241869853) (lf 1130500274902138922) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 792714901499150356) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 1144014369366392872) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1117012562409111624) (lf 12953559213) (lf 12953559213)) (node (lf 108203214755541699262988326) (lf 6272559592575707807752) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440987) (lf 6125057705276382412822) (lf 3440987) (lf 3440987))) (node (node (lf 6375596059) (lf 11543314476) (lf 6375596059) (lf 6375596059)) (node (lf 125358554259650) (lf 9372063002007264231514) (lf 125358554259650) (lf 125358554259650)) (node (lf 1007715) (lf 828755799051681800) (lf 1007715) (lf 1007715)) (node (lf 85769020735495) (lf 792724797103849504) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 1204363) (lf 1117012563684425818) (lf 891803992664358950) (lf 1204363)) (node (lf 94569476931722) (lf 8486457137089800208438) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311307530437) (lf 1130496975293464602) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555360443678942) (lf 7453223273088327909388) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 94567463469188) (lf 85769021128732) (lf 94567463469188) (lf 94567463469188)) (node (lf 105564995961004) (lf 136354877866086) (lf 105564995961004) (lf 105564995961004)) (node (lf 12913288357382577569822) (lf 138000521297968) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391789) (lf 738671709728833556) (lf 3391789) (lf 3391789))) (node (node (lf 5972959253) (lf 981890277923356712) (lf 5972959253) (lf 5972959253)) (node (lf 140200686117023) (lf 119852807929932) (lf 140200686117023) (lf 140200686117023)) (node (lf 66527500754985) (lf 7010438362724686807048) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359083) (lf 972878684648833046) (lf 3359083) (lf 3359083))) (node (node (lf 1335331) (lf 954857684640268332) (lf 1335331) (lf 1335331)) (node (lf 13356253318) (lf 1130496974085505032) (lf 13356253318) (lf 13356253318)) (node (lf 2056419) (lf 972878683709308936) (lf 2056419) (lf 2056419)) (node (lf 94567060389932) (lf 909831583300042784) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 9463472261) (lf 1035913683047612444) (lf 8191264189316566958122) (lf 9463472261)) (node (lf 95119232770189) (lf 12885491776) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151126) (lf 138001460477984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 101164465848332) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 8486484144393913319452) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 954868679890862144) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 1130514570298343492) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 909828289731313684) (lf 3244351) (lf 3244351))) (node (node (lf 711654513434574986) (lf 7114162216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 1026937269984608340) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288167125515646877738) (lf 738665108095631368) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473785) (lf 8781559988681230073878) (lf 3473785) (lf 3473785))) (node (node (lf 3020234789) (lf 8412670155297269645356) (lf 3020234789) (lf 3020234789)) (node (lf 12101532535098123517960) (lf 1103463281961631756) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8523800663) (lf 7969903241739952013320) (lf 8523800663) (lf 8523800663)) (node (lf 14228217940) (lf 122052770775072) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1122439) (lf 8043600157037493141532) (lf 909834889216999492) (lf 1122439)) (node (lf 4228259887) (lf 16643981384) (lf 4228259887) (lf 4228259887)) (node (lf 52233044189259) (lf 1130514568150859812) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326231) (lf 693635708623208468) (lf 3326231) (lf 3326231))) (node (node (lf 14161240211) (lf 94563771711528) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 136347495530568) (lf 105015642841239) (lf 105015642841239)) (node (lf 1099008066820260036) (lf 5534653800828964536328) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195211) (lf 8191264177221939052564) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186381) (lf 1035947767908483112) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 119853881704534) (lf 15235326147) (lf 15235326147)) (node (lf 13503516619794991923246) (lf 7305649318299359805448) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85771235426332) (lf 891813891624452122) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 88858040197222780681601030) (lf 1035922479409578028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 693635714730115092) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307046488) (lf 7010429357724455305228) (lf 206716307046488) (lf 206716307046488)) (node (lf 17046790270) (lf 7453277329477995986980) (lf 17046790270) (lf 17046790270))))) (node (node (node (node (lf 548883) (lf 1026937272601968724) (lf 792724800862027814) (lf 548883)) (node (lf 57727649128457) (lf 981884780365283382) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569923) (lf 1130507970141470742) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 7969687071156861091852) (lf 1941693) (lf 1941693))) (node (node (lf 1155211) (lf 85767007830044) (lf 891820485338775620) (lf 1155211)) (node (lf 35737416622121) (lf 16643981398) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810651) (lf 1130512369530224682) (lf 1810651) (lf 1810651)) (node (lf 3260711) (lf 891794094777696276) (lf 3260711) (lf 3260711))) (node (node (lf 819742003734659206) (lf 14227767336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1144039658134208584) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 7231790284410349322248) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 7231862349700968775702) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 119858310889516) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 9372063008604333998182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 811059) (lf 7969759126551875895304) (lf 811059) (lf 811059)) (node (lf 94567328481320) (lf 91266444738592) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 1597587) (lf 1144040757645852683) (lf 7453277332776530870314) (lf 1597587)) (node (lf 26941055131661) (lf 1026920777310191670) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 1130511268944838682) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 385041) (lf 8412670146501176623132) (lf 385041) (lf 385041)) (node (lf 417811) (lf 139654620758136) (lf 417811) (lf 417811)) (node (lf 17114587295) (lf 138002266783818) (lf 17114587295) (lf 17114587295)) (node (lf 3211569) (lf 747678908983590932) (lf 3211569) (lf 3211569))) (node (node (lf 1261056275651919880) (lf 5100863528) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1144019871287656622) (lf 136347495612492) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 57731139051561) (lf 7969669054559328321544) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211631) (lf 7969849206241004863510) (lf 3211631) (lf 3211631))) (node (node (lf 3422904355) (lf 1035922479140896812) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964805) (lf 1103489669972656136) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859763) (lf 7969849198544423469064) (lf 1859763) (lf 1859763)) (node (lf 1116987274916986924) (lf 909834881834975264) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 10000375941) (lf 774704902646890524) (lf 972878686393663536) (lf 10000375941)) (node (lf 130304007577741) (lf 119859653066816) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 134703730999328) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 7969885229540465754124) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 1026906484061798428) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 8412697187890150195264) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1035953273856082082) (lf 1130514570432561222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 1071957876316946452) (lf 3408193) (lf 3408193))) (node (node (lf 981871590588432522) (lf 981901273039798312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115624304816) (lf 1144030862041071700) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315742765) (lf 855758700152094728) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 101165404782618) (lf 3219847) (lf 3219847))) (node (node (lf 6778298373) (lf 981879282807259180) (lf 6778298373) (lf 6778298373)) (node (lf 50032947060803) (lf 137998104789004) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986667575) (lf 8191327221019652587528) (lf 7986667575) (lf 7986667575)) (node (lf 14630871130) (lf 7305658340891777351716) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1071964475802632260) (lf 1122313)) (node (lf 7449468971) (lf 14630469708) (lf 7449468971) (lf 7449468971)) (node (lf 52232909905947) (lf 1130496976098770982) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 6493947549655459119124) (lf 3162395) (lf 3162395))) (node (node (lf 237589) (lf 94565113888808) (lf 237589) (lf 237589)) (node (lf 9076653869361651925158) (lf 1026937269984591944) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1099008066820014244) (lf 6124949611188743929864) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457357) (lf 999880488116797460) (lf 3457357) (lf 3457357))) (node (node (lf 990878240020267148) (lf 1035953265466703912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 125351439925334) (lf 14161633475) (lf 14161633475)) (node (lf 16040911023) (lf 6272640657369000624136) (lf 16040911023) (lf 16040911023)) (node (lf 819740903416971292) (lf 7453340374375221149722) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 127005875298467) (lf 9372062976718496792620) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285601153092) (lf 1130494775867523092) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1121531563521802424) (lf 8191020978444014092300) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1144019866924613643) (lf 891813892295540772) (lf 1144019866924613643) (lf 1144019866924613643))))) (node (node (node (node (lf 1138821) (lf 119856096297046) (lf 909828290939273254) (lf 1138821)) (node (lf 25841543503907) (lf 1116992771199664182) (lf 25841543503907) (lf 25841543503907)) (node (lf 51132995625029) (lf 1130514567211335702) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975227967) (lf 855760899175350284) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1155085) (lf 1035913683047874588) (lf 972886378143219782) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 14630600794) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1810589) (lf 138000118644778) (lf 1810589) (lf 1810589)) (node (lf 3457321) (lf 81370840039444) (lf 3457321) (lf 3457321))) (node (node (lf 819742003734659206) (lf 15435874344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732417495893667069982) (lf 136347495776328) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1071983720075411622) (lf 8191020976244990836744) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424613) (lf 828753600967917590) (lf 3424613) (lf 3424613))) (node (node (lf 14966579351) (lf 136350985551916) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 666607519896076296) (lf 56629748359235) (lf 56629748359235)) (node (lf 2056437) (lf 7305703361494888349704) (lf 2056437) (lf 2056437)) (node (lf 9060401192) (lf 972874282441244704) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 872488965) (lf 819740897712603164) (lf 972878685991010346) (lf 872488965)) (node (lf 26941055082509) (lf 8412697182392592056374) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 1130525562596212762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3252619) (lf 7969759128750899150860) (lf 3252619) (lf 3252619))) (node (node (lf 81605370723245044590002182) (lf 9371900838335818137628) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669939748) (lf 1035933474257174592) (lf 20669939748) (lf 20669939748)) (node (lf 1810649) (lf 138004682702958) (lf 1810649) (lf 1810649)) (node (lf 3375413) (lf 7969759133148945661972) (lf 3375413) (lf 3375413))) (node (node (lf 50029725442067) (lf 126450682888232) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019320927797406) (lf 1117012562409111628) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61030211084331) (lf 693629111553441800) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 882787997316579350) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 954857684640301100) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1130514566271811592) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007269) (lf 7969876220142187741192) (lf 2007269) (lf 2007269)) (node (lf 12885426187) (lf 972886377069330464) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 13221666949) (lf 8043555121041219354652) (lf 891809490222497840) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 139650862661696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8120901719) (lf 16845176864) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 6124994653782087483412) (lf 3211535) (lf 3211535))) (node (node (lf 3422773267) (lf 1144000075715657756) (lf 3422773267) (lf 3422773267)) (node (lf 101717107957927) (lf 1116998268758081600) (lf 101717107957927) (lf 101717107957927)) (node (lf 59930162274341) (lf 1130525565817438282) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 7305793440084505690132) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 1144030862041055272) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (node (lf 1941733) (lf 972852292208558088) (lf 1941733) (lf 1941733)) (node (lf 3441021) (lf 909811792090497050) (lf 3441021) (lf 3441021))) (node (node (lf 94569074278532) (lf 8412697176895033917484) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 1130500272888872972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114783975) (lf 5534689831825006821388) (lf 17114783975) (lf 17114783975)) (node (lf 15436177510) (lf 6494019616045590200356) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 4899086345) (lf 10469687324) (lf 111063023288394) (lf 4899086345)) (node (lf 11879702699) (lf 16643981388) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 138001058676774) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7305604288900155785236) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670547) (lf 100060390408232) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1144030862041055304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029942616103) (lf 7453115184498247565320) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 738672804677025814) (lf 3424597) (lf 3424597))) (node (node (lf 990895282651824268) (lf 1144040757645852712) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 55530505150531) (lf 136347495776342) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040960177) (lf 7231871349203642138632) (lf 16040960177) (lf 16040960177)) (node (lf 85771235721244) (lf 909811794104107034) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 1035927981061849222) (lf 12214517814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 1130507970007253012) (lf 6375989323) (lf 6375989323)) (node (lf 1007723) (lf 6051207673089068548108) (lf 1007723) (lf 1007723)) (node (lf 119856096297032) (lf 1071957877390688292) (lf 119856096297032) (lf 119856096297032))))) (node (node (node (node (lf 1138823) (lf 136348502523990) (lf 1071957877524906022) (lf 1138823)) (node (lf 10994736874783114616842) (lf 1026920777310109750) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12544200349672429731860) (lf 1130534358420930582) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14093884496544902529086) (lf 972854491231813644) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81000834017446539126980612) (lf 954848888547278876) (lf 1071967769371410506) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 15301689444) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364451415) (lf 1130512369932877872) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 7231862348601457147924) (lf 3260715) (lf 3260715))) (node (node (lf 2214780937) (lf 105557948629032) (lf 2214780937) (lf 2214780937)) (node (lf 106115691372719) (lf 1026937269984591948) (lf 106115691372719) (lf 106115691372719)) (node (lf 66527500755045) (lf 6051207670890045292552) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 7453277321781414592534) (lf 3359079) (lf 3359079))) (node (node (lf 2214830097) (lf 8412580083304722071596) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 1130488177992351752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056439) (lf 855785093397463048) (lf 2056439) (lf 2056439)) (node (lf 11543085067) (lf 111063023042592) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1409392645) (lf 954848888546983964) (lf 7453367404769078444074) (lf 1409392645)) (node (lf 97318390292645) (lf 1026920777712959542) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 137999849668640) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 792710507210866700) (lf 3514795) (lf 3514795))) (node (node (lf 1433735) (lf 85769021210652) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 954868679756578880) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 1130514569895690302) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 792714905257377812) (lf 3506485) (lf 3506485))) (node (node (lf 10404368998033136959498) (lf 5771984936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 136347495776332) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 7453178234893030866952) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 891795196571336726) (lf 3375481) (lf 3375481))) (node (node (lf 15235080355) (lf 1116987273641558060) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 134699302060040) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495)) (node (lf 1138760) (lf 999910174259494944) (lf 1138760) (lf 1138760)))) (node (node (node (lf 73735) (lf 819740898920677404) (lf 909831590682116158) (lf 73735)) (node (lf 8707709976289488437388) (lf 14630469704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120901705) (lf 1130500274499485732) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 7453160227091591118868) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 864785690750451752) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 119852807848008) (lf 101717107859607) (lf 101717107859607)) (node (lf 13134568224772871192612) (lf 138003608305758) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293511) (lf 7969885233938512265236) (lf 3293511) (lf 3293511))) (node (node (lf 10478164982626875818004) (lf 7114244136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6644359235) (lf 9371981933915436531796) (lf 6644359235) (lf 6644359235)) (node (lf 69826438324327) (lf 6272631650169745866760) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 828753601236353050) (lf 3359103) (lf 3359103))) (node (node (lf 1026915284114751620) (lf 8486529189186280128556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624688778) (lf 1130525561656688652) (lf 13624688778) (lf 13624688778)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929)) (node (lf 1138794) (lf 765702103586127908) (lf 1138794) (lf 1138794)))) (node (node (node (lf 9195012228) (lf 10469851164) (lf 130854232637544) (lf 9195012228)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (node (lf 9224362949183415074970) (lf 1130514568285077542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 693635713455046676) (lf 3244321) (lf 3244321))) (node (node (lf 116558702747794) (lf 981884780365135912) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 136347495612488) (lf 136352328261814) (lf 136352328261814)) (node (lf 65428391780391) (lf 5682263782215928414216) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359063) (lf 891795194289324054) (lf 3359063) (lf 3359063))) (node (node (lf 4228128799) (lf 819749695953223724) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 1035947768177016922) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007735) (lf 8191102041038283653128) (lf 1007735) (lf 1007735)) (node (lf 981870490002604060) (lf 882795691481792544) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 22542605918217) (lf 12214681654) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 1130534358286712852) (lf 7449862223) (lf 7449862223)) (node (lf 1007709) (lf 7969669056758351577100) (lf 1007709) (lf 1007709)) (node (lf 116557561364556) (lf 891802893152731172) (lf 116557561364556) (lf 116557561364556)))))))
set_option maxRecDepth 524288 in
private def p33005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb48b480310bfa06640ca83e5181630146008c17183608b429f847113b546263048605050a023c8c282570036461e04780a6a2a717ec48e855f122d32de2fd88ef11e6157c47647a984de022c6518c6718a2335c11680cf07fe4532198c6090c0a1ea48a9808f066207841428cb704ae46160dd8228996f078465b916b8bf60d1c8a4c2db065d07861988c6d22a632140f081ff22d507860f09148a3070afc19c9182a2cb435c14b5149990a454c04785fb229232a413d918522ca0ccc1a3915f018545963d4915304823264135808b00c617ec0cc8ce1228602dc32c86370d1a44ec15f9164a30b454c62c80cb22d72f148b3c047217945968b2832ea2930cc46368c850352454c04787a904561824302828d04ae0a04114802d22d230ec0449149223a033c62c51498502454c04782290046450c061819919c1447613280630bf602dc8a68659067218dc197868d057e079a198d1530f5208ac2fd82470496014464c8ca90116098c19880bd02f206640ca8ce1183e31648a18061019e02dc32c86370d1a44746429149229a44ec19c82bf065d45261019148a25b023c052511d80d60a140d9911d03e50cc662c912d017e0cc48b58bc4866344b405f9167023e0cc28b5d16b22a5460e14b90d703cd45be3a68688a25b454c3d4824b00a218242fd833306a645bc8965153a2a602e48c151538f523164304860522a609748c18195183e047c08c9184a3071ea48bf827b0bf6460a8c2cbff178a015485e5183a2ca0cca8c0c74f0ce1454e5f087a922fe3164063915304f6021c11585fd0bf608fc1148c6d005a00c402091691876055404d864b0c5e19bc8c08333033206541f28ce1183e336c06a8471027546063d4916522ff1824302917d84b6097c049828122f145ee12f9179836a08a236cc74d0db145de33891758e9e195a3d4c7a9196d45ce3048607011e02440b98772829702440a55147a28e05540478be0a2e318242fd832f066e09ec1a9515f8b56167c034806b05e644fa3d4c7a900ce02fc5e2916f18b11ea68af87a919520d1c15347a9a2aa32643d4822d18da08bc5f0915f18b245ac5e2916fa2de06548b6516f8bf60cdc16e916d823e307a8b5c05100f945a60c89122a2bf1ea48aa8c99018209ec654822d045e31b45f0805122be31648a49167824a047c5ff8c1f01b6043a8afd15519321ea413d8ca9045a31b41178be105ba307c0288c59023e452603e8bc4a25f1cc434747a9a2be32dc1a38ca90f52237489785fb03b231b40fe8c8522920b6c19b515f8f5217ec8a483328f53457c3d4514991ba44bc142827b190a32a40fe81d918d91ea62fe87a9033206540c88ce1183e452466d90df19aa110c4e75165868e32da8aac09322a9458e04a83e4a2c318ec348515f8bfa02e40cc819119c230ec8adc47122b54576023807c8e531d8c3aa8728a2b70f8466d515985ba043a8abc691016e18ec32e514f8bfa453a8aac281044907868a98c5883b3076400d81e0a2a705e42fe817b02fa30ec60f91518122453a058c0b3016244ee0d681e686630cc460f512fa25e44fc89d514f81be053a8a6c297229702dc356874d0ca9452661d8c59228e182430385fd08e2215c0b98171009e029a8a3c15102a605545ff8be1228b013c05151438bfa0fec1fb914199aa437c66d513f8bf602f405f8336a277181489d827b0af944ee89785fb065e0cdc0cc8ce122762f1489f8cb7068e32a41018209190a44dc636513f8bfa17ec89ec8f311d2127c473513ba26201f289cc285226f06cc0f9513588660402899c353066544c630285a70b2e012c02684eca25f18142fe85a70b2e13a4273912f07ba26ac4d88cdb07a22692897c059225a338c2d3859f07723354860911d0a2944b685e8bc4a2570074894c03103ad449e02690bca24b127c4ea46418ebe19043a8c7510c05448e2fe91218122053a88fc1990961447616d8cb686630b7465b432f86620304197511b8bf644661448572837f15b431441bd837a06fc2d95117883e445637d85e50c7f18fc3a451138b7a440a888c2b9221f1d0435cc7550d7144363a085e4a21717542da82f90bd944262ea85b505f217ba883c1b9006544162e486208d871d8436151038bea1882866c75f0ec21ada35dc2b90c06433435d510182120b4237bc7450ded43fe2fd85d10c5143f635f81330cd718fc33550fb80f2115469747058ec21c1287cc60f069d17ae2da85eaa1ef111437986ff8ec21bfa87ac7450d7543ce15180c2a1e3042422350ef8612184a876c27f044543ae2d0859908c217aa874c5c906220b3a226c44d21cf100c20e50e58032438e0178388a1c3015c1c850df812a0da41f250dd81b603ea86dc0fb005a0772000c005000209940f490d98532435e34490d58e9a1ab2869c5fb21a30c1c30950cf8c061c5c866c7450ead06e60db81b90b65432e03683a68e171d3438545f18b6a17c2864c5b50ba217ba863c5fb155943162598612a1872edc2388bbc87bb02541b183dca18301b41b083a8a17f019c1d450bd80ce01fa85dc603067a1d4c3aa86cea17312142fc83d10a9a11d43018705216f1d843a850b585060892859c5e309b642c63a087158eaa1c52857c6030d561cdc3ac50ad8e7e42ae3b0875ea153170422b85e4a14f039c0a450a58b861792851c40b081a00ca850c585056d) (ReplayFast.packedGroup 6 0x5c490e806b05b60cdc0f980b90332006c051878d10b6215c42688550212127c60d521d980e30fc08c8beea43717ec0ca82dd066d482e1468787051217ec0c89169066e00b400c82db217a2e940eb820918b5476606e9168a28b082c1078ba5174606cc0eb4bed817245123c6c78d17da2f240a98bcc97db05640aa8be88f1b2fac6108157179d03c60678bce816302c490b828d0c12181c2cb85a9217a0064023804900960134905916922b205cc21d80cf0f1a07f4078478d97da046460240f1a2aa1e3441a88e501e22fc2058d21722aa47d4058801922b247643c68203241a2e845ce8055243304645cc40b1816248648acc069032a456290cd155242e47d48ec921b0f1947665d391659882317608f8c088f1b0a2413280630bf615cc27890d9238102c690b828923ea02c413281e300c645542fe85fb005a009c017878d033215cc1f284f122ca0644051919b03ae483462e85fd11d223bc8a583d323b14596013802f0bfa0f94016826503c6018c0a0919b03ae483447488ef22960f4c8b2478d805e009c0169217051247d4058826503c6018c8aa85fd0bf60ccc19c81d7241a23a4477878d229a0f4c2b983e509e245968ec8c928163485c144826522aa17ec0bc80ad24320cdc19982bf05ba0ce48f79123005a008400c81d700fa48348b280b0a437080c1028bc2a3df47bc600817b180548660bc8c4102f605f4613914f1811485e14691eaa42b018c32d868f016e15940f65213816e45d434d520180ce020a31bc5fd1926437c647462f80c609a405b86590c6e1a3432a862f0d5a480288ec09305020894114822b034e4472900c5fb240244ea908c1ad0a0207b2907c73d0d1932de28a8cb6a41b07f41018ba2a41718243038019008e012c024916922fe2f3c0b98c3d17d630840ab823703fa20d2904c19505ba4812903c73d0c8d48160348114a36b17f45db90df17651e1e1988269015617ec8fd91b5240a01a40ca82dd065e0cdc19c80bb050231bc087914f184a30fc0bd91ff0c12181c2fe802f01b60f945f7817118fe054c29f8787016e1954317867b034946d60428089011630946378191236947ee0668ba500ce47ea902c0ab180e30fc08f8119174a2fbc901c0672265480615f832f06720a728ffc5fd07f20ff48fecc7f21be31ea8d7c061016e46bc08551fb819a03245d2915d17a5334e27b850119a547e62fe91f7812a0f828fac0cf019a2e828f9c2b723e3443c2f151ef82fa060c61051ed8d36462c14c51eb8c0a15f28f4cc7f0a02333a326c74f0c99452e8a58298a3cf0afc89d51e58bfa309461a850121be30c285bc5930c0642dc39c46218c8218828f1c6412225478602880a28c6702348f08063032a46dc64a85fb030e18cc05b914d0cb20ce431b832f0d1a0afc0f551e180d203340648ba723a745745ea4633832a46dc64a8471030e0234031914f045618cc05b80cd01922e9c5ea91d123a518ce115808d00c617ec32b86590c6618dc33886e70d1a07ac0f482bf001a004419b813b07ae02ec0a8809901522f528efc68b23bb1d3c34d51ada35a1a328edc0632381476663f8bb72382033486c51d782f6055405b809d23ab19543a6864aa3a7023c02380a2a3a301a403f91cf8c12181c023804902e947361fc83fd199d18f637080b70c7a197a8e5c659016d472605b86550cb218bc31b86430dba001e003807aa38f1cf436e51c580c6019463d51c3834e08a28e0c1ad03d146fe04791bd8bfa0f828ddc6090bf616ac2cf82f306a60cba8dcc35b08860e928dbc5fd0bf612c28dad123050200b411451b38bfa0fe41fe91ab9946437c64f51a98a7e0d6c23883daa29f02448a75197a1be33423d4c0d101aa45a461340ab866202ac3d4806b0c1217ec1a9832f05d6303462291a9023201f40248bf4a32330c486f8c34a31f026c14b864d23171d3c3575133809201f25e8c09501851ea68bf9155050a01ac30486070bfa17ec16d832f066e07cc19c80b902f206640c8801b0062069c0d9817307ca44cc3d48c4318522f5c62f8c87194a328c0aa84710466215a3d4c06118ba1ea48c7822d045e2f423d4c06118ce46443d44c5d8c12181c0b985fd17aa31746138c411926325411b815508e2215a899c195017245548c58c0881570a1403580ab0366465c0559133032a46aa330c73d0cc146ae8d58051236301ac03e51af8cc246b639e8658a35730348d4cbab023e31128d3d1a7175544ce14286090bf644ca8d3c20f1969469605b865d053618ee31d86b4a347468c61b818b1801468e0c181871835001e00383a0a34314fc60b519b8112022c61351958366463602881d681570a1430485fb01560ccc19b918985b60d4a055d189050a01ac0ca9195015607cc16d915d231946560358c05187a046408f8bed1746013c03e40ab850a023c8c281950c12181412b80ab1886302c08f8ba9008e029a055c331050a023c8c29189232a06ac0c88195033205e4304860504ae01ac11691972336023c2fe80ab019e463c8cfc3e118a14676221810aa33709bc045919b0d5a18bc32a8c0d196201841ff80b6a33709bc14c5199850a01ac8cbc2db03e54656142806b03e60b6c64451938e6219d28c8c209045a463c03e8bb6a31f09bc04585fd07f214fc4ed821d0d3618cc32b80b7019e30842388c54a31b326c1048baaa317)) (q (ReplayFast.packedGroup 6 0x470c62052a983264aa4958c11f18a94abe1ff9142a5534aa495587b7218606442d5859f03c60bdc2fd811f255e241a8d6d1ad03d54abe30d92ad8af23162955c19125194aa6103811f18ad4a9e2fe89f8a54b314486f8c4ca547196c950c7310d914a7e620823f18794a3e0658c568f6f4a3c3db5297840e330a3dbc1912186017c3048c03181e032c1389297069e4a2c101833b0f6e4a768618c030322303c19d819318364a440bc929b816e19543a686ad05394a5e861819318364a440c88c0f04e2300c06581350d0605e406080b900be17f494a80b70caa1d343259297179600dc8988be501ba05340a8809b04560f848928c172533302429f9234a52f430c6018cb7024a2f9294ac08b010e3024949d27917954a462fe83f707f6305c86f8c14a51f0644163928d823e311a945cc9d058e302a944c5fb04f644f2943d1fb14a545d600980b722ea18c28bcc70f0d412fd62d5859f024a047c5fa8c0d01b601a40888113032a0bba62fcc5f190e024c8bc528585ba48c2941c0db24fd08fe0da823ea50301a4089527f80d2065c088527d87ca328a93bc185011249da93dc1b504b5197e06d91588747197c1d186e18d9a1b8293cc08f0482089293bc31702721b2c93ac70f0ced47568ea80b6a4e7014412381b503ad49c632b80b6a2ef02dc8bb8138a4df0244068814ca29317ec8a4526d81264952935d253068108fe049823f044d44c608d9130a4d30a1c2be519983664662629d23b18a5499e2ef8300a4cb032c0628c43187a49645e75263860a0bc2920c5fb248148ae035922aa483064413d8332a46f022c10d518585220d025f4c0910c12181c2fe801900aa0144920483384ee08a2341c1752186024405882bf123217f42d5859f0bf62fa419c9263018205e40c8819305ee461403a923710664994092811f17ca489460480dd04da053418d81510d961c3c34181a4a4cb017c0488c4718aa3104136831b0d9648fe387865d016e0fdc8de8c50a46f06440c9923f218606440c9811f246e489291fcc47247e3152931d22102e94986398869ea443448c06e90c313ba2f94898c12518052fa60ba80b1123201bc86180910c12165c2d585a70b3e181491d8c5317d24984092811f17ca48848988c0aa4c3430c037923b18a6024430485970b56169c2cf86051886300c08d8beb23b244c665b80dd05ee09e48c282a704ba06cc02a81dd020210cc2734be9841e315c08f8c1c82eb05d45f4920322622e7a91cc2a503ad44c648c9239226202c416f8c2aa47348e4600525f80da0d841d3525d8d421c3c329525b84960a9a92cc08f04964782929c7430da144c66128207187105d69298b9f01d2246407781751846072c8985257841630e2898c0670c12181c0b8807d2262233a0bad25302ea2e7a92ac1bb04fe08a20bac1752179494e0928c2082eb03a430486070b2e16a402c8051087605d4928c0ef01e622ca91bcc1b0c3648dc60f524f8d42004c926c70f0c71492e13c81f2a493178c923c6030e821d543a946978e6e1a5a922cc0b041e3072921c019008e49060bb814ca47f186c91b8c58a47b1cc432d523ba476300c0958b9ca477048c0908ba098a73064629811f177548e608f8c20a45f02f4899517180d21f6e06d8112816345c40588c01245e30dc0cb87db022948be2fe8a97245e431a91bc609243f15e41a740b1a18645c486380b123f6294c1878609243e0374891834f0326306c30d92358af2307a90fd1710c0e165c2d49235086e1184180921ea46b2a0c861917101e62f92919c40508ba120c88b463f8c7e1bea915c279226d45c64ff8109151902c60589225185a45c45fb8119188d45c62fe8a97218e03748918193245e3302058d1710bf60cbc48c87df0fb602c491586090c0e2fa40b8913981de21fa058c6090c0a47646159231185244e461181c703fa02c46128257050a461289cd1d9246230a489c8055184a080c03e8b9ea46317ec1a3832ea45f127c546522d8b7a178a8b8d171032230aa3c3c78718e148ae2fd834703220cdc14491eaa45315742be47438e8a1d0a913c65d016d489661690c3181d488e22584b8a44330048ec8be4a43f303490ed0c318551bd63aa86f4a41708a464551fba3f6431a86ac69921aa0a5a8fec347185547ee18889fea377088434e869b0e7a1d3c34686af233b44ec188829ca29f32fc1fc8cc4a24b0244892513d83220cda892c227044a00b40609122a2270efc01e807aa187063c8a74cb7812217f406e81630299277608f811b17d51d7e3b0875f22250a3e14685a70b3e0a3c19880ab13ba32da656cc270a7e30d24eec28d051e02ac0588c77040a32d24d1c04b217926768618b9e851f0a242fd828f066602c4304828d06a50a5689289dc851f0a240589155051a18242fe85fb02f206440ca81990ae6466c1a991bb0a220cbc15f899d195a32c489e83fb051e0a546068c2b088603548d7499d8bfa17ec4d1899d1336127c658485b84c6099463747a980c2325464787a90316467242bc11f174d02c614680b10f0e2374905885710b60b6c9018ba5227f083c641485b81620a343c388dd24160a2490d91ef22aa466c2fe85fb227e0cbc19b83390332216c6038c6f23f632040308263234a45161fd83f723f9216e0f9801b036642f48a28bc3041231aa42bc2892436182430385fd0bf6) (ReplayFast.packedGroup 6 0x2f6295cc179094d4a8e30d8471094d4a4e2fe85fb1916324c30d84711701323606080b900be17f41e483e500620d541b18229191a31bc9498636a46b0ffc948817900be022405b865b0e621b243318195017217f41f09234a52714043db523582f217f49499235197d4a4e2fe85f30bf6186c54d831d155a11c423784690a7a14dc63f82c985920b0485b52158bfa4852948c56103c603042fe80cb019a03146108c5518b2310c5e79279237e310490ad23518a1198e2b0807103c605e406080b900be30046038c1b011248549488663181208a401881b5180a07fc9518c1f04e64ae48ab80cd018a4a4c60552b9817a13c428083ad18294a8e03881e31802158460d80b90182198c6048229180e06d460281ff25224854044817900be17ec2b984f125b2455c13292b8a2af455c0f4466380e2158460d9291180e48540f18c01011205e4060805f0bf609ac9518c1f0ae613c433181e90d221c3c32e80b725b3033495cc57918154a8e03885611836078c60085fd0f66305c91ac471238714fc54b456180e2065c60385610cc7081c60e456180e2065c6038199181e300c2d5859f05ee15848fd92a7242a078c600808904e2032c0bc805f0cc61a44387865d016e0f4c8fc8c168cc709c42fd81e7062224722b0c071032e301c90a81e3180202240cc8c0f04e2300c06581790182017c2fe85fb0cc607a427885610ae6302c60f8501182a437c60b83f9016e195432b874d0e9e192c34d91c3181214fc1104561a42a078c60080891806032c0bc805f0c120a341a78a5321ae307c2b09264a42b030405c81a7035a08a4604466380be01c40cb8199181e301c60180cb0cc609c4344874d0d5a485414e928aa42b065c0388c030196078c6008089180e0664607827102f2017c348870f0cba02dc346873d0d8e1a7432991c3181206b418c82210ac648d28e1c1e3032e30040448c030196030405c822524f208ac9548bca8cc709c40bc92a3238501c62d5859f020e047c95c866300e20c3c17b8179058e09c490a805f256a4a8e346873d0d8e0c5a947c5fd07f20ff4952528da54602da0f5c0c10bf615cc278873b03d548560f182071872081c0ff8203058e09c40bc80c100be17ec0448c43251e4a7c0d68a03062e1b1c364873d0e621a3490a81ed25823162038c07125194b5629f8c8aa4cb09cc02f80cd2535435e13280c10bf615cc27881e90e77435c14e4071823e44bc62a86632572078c610873b00e24994132826b18863104959c2a522a949960f18c21011205e406080b900be17ec6228347188603349328c590ae613c414e86b10e7a1a340f491c125654ab61148c40a4cb310c1ff911d0c5e3102331c11f03c64b548978663184144be0cc8c468cc74ae408f86630e77081c62b4663823e4b5462a833900e2311a31cc7550e76164a038d2b9023e17ec19782bf00e2099413992ad188501c602f80d50cc6314423883f7011205e405e806f256a1a44387865d0c72199433b80b7021604ec8fa807108860544626926503520e9c1aa80128cc705e406080b90bfa437c1f28c4d0062110c114810b1882198c135912f22754b5695c81070b56167c18782c705ee4b5496c88f5040e337a96cc10700de12d462952d78456086a96ac30f020e078c24d819aa54f17f42fd92a706222a6a969c5fd149d4b4624f8a4ca59f080c966c207194d4b2e02a80faa5930a941a752c7a40e1ac2905c0c10172069c0d6920aa587054c0aa8bf717b2013c05252a9806e4aa2960c4f10ae54aa60aa809aa37b326411f8c6c97d315cc65447b3817246f20f1c1e30f664ae406080b90bfa17ec93692c1248a4adc5f452458116021c046913197aa2fae8df8c9297d349b43d992450f66064486181790172017c2fe92a92262047c62392c317d609b401b80dd016e053432a81510e9a192c04d822b04662fa461e52a980de032c8fa80c52552310a962c26d04c63272961cbcf196e2faa954c1350d06032c5e791bf255231425f4c1b317d2075a960c7b303264ac295fc0c10bf60fd41fc8cd119c24af62888572a57714fc66b52b9823e30fa8a2c5fd22894ade1fb83ff07f6450c2b9851107c2333a955c27519314aa629f92aca53b0cec14e5295823e3142922c11f188144de06080bd226d31ae104820f18d51ede1d983a08f67430c0c98c1b2522064460781e3180e49b4604826d1806032c0bc805f011602dc32e870f0e66196439e86dd0caa1d3432181350d06030405e80b90bfa1ecc0038c1f0a7e305c1f280310f6e48fe27881f4800f030402f85fb0ae614442788c15183a0ee400347b3a1864914861819318364a440c88c0f03c6301c9368c0904da300c065817900be022c05b865d0e1e1ccc06080bd0f6630140d981f509e248d43dbc61b0ad51ece861820d1839078e0c98191218605e4060805f0b56167c2fd81e305ee1edc91f8c03181e306c065827125221ecc94a80b70cb21cf434691c303fe301411f8c09035a07b42788573183e186c50151c3818202e489d81e7238630223d9d0c3032248fc60782711806032c3db85ab0b3e078c17b805f0c120d3c605820306761ecc94e523f80de4aa491f80cb23ea310a91fd2a9247e080c08f8c42a47f1edc0c990c302f202e402f92ab04e244c408f8beb18aa32dc5e78087256a48fc34852b5818202e489d81e72567))) (q (q (ReplayFast.packedGroup 6 0xe8c1d0835506b649f21d1c0c10bf613c427a8be88597083c1dc8856800f0e8c13385fb01820b2c03885730a2213c400381e324da466c0bc80b90bfa315c626820f0772215c1fa919e90af017c8e443a3859601c406085fb0ae61444278800703c649b48cd817900be44bc6208c4718ae313462a8263032a0ee41fd8c03016e110c1d142cb859601c493680ab0cc6001c0f1919b02f2017c30485fb18b24a3c05b865918820d3c39e8a5714a61b7429f8c4a8597001c62c805f03c601c400380ab24da198c623919b02f2215c620853f251e02dc32c873d0dba0b2c625d28f0172017c2fe855f18a2437c1f28c4d06aa0d8c1d083b318950b2e00381e300e249b48cd817900be02dc32d87310d920c7415f926d0c1217ec3029137187a095c116899885870b2c16190b690af466c620817910ae1a6c3a78657251e02da655d0df19ad215e10f8291123108c611890b6800f1814003857c8f6f473466a83f519b5044e6608197181d001e00381130456215c116822f0f6d323632a80b68f6f01c4646819718d21edc6584c8d823e2f2c8ca8c0490af01c4003926d00de32540cb88571811044e3028071018217ec2b98511000e078c936919b02f2017c3048c8d04b646fc0898c95192e323c6498199041e0fd4331914a82271814038860924da323412d91bf000e098c08981991955044e03880c10bf615cc28881e324da466c0bc805f0226334466b83f5229532ae131860500e218249368c8d04b646fc06085fb0ae6144400381e3233605e402f85fd069e31ac19d91a50536293c52986b10d5e0f4c39e874f19b2333c323869b041e0ee410d800500f532360038609051e0d3c62f8c6b9982065c08f8c0e98bf0cec4c2400780e2030405c85fd0bf64adc302857d0936078c038926d233605e402f8113000e066c33180b70ac219543a686ad253a32ac3dbc2df226d198e96282671915158605b914b0caa1d34356929d191608b46314007893601c408981e324da466c0bc805f000e452419c856104c64a6a2b0c071032a49b462e400780e2126c0ca811324da001c1318c88800f078c038926d233605e402f80b70caa19643a6873d0c861b7408f8006822701c40f1806f18d6469c89b82df05b6066a038c1e302f2017c2b08663032a1edc0388c25187e31e464091450112032c05b86550e9a1ab40898c71227e4a72089c579022501c606081130ac202e402f8071191a31540658c5f0af2329419d90d7034e06b41148c94991b1edc06085fb022615cc27881e302f202e402f85fd18be323461080cb228646441148031034e0f948ab808d186946468cd8c27035a455a8a1c5fd07ee0fec8c84c8d98be1edc06085fb022615cc278817900be17f40448c8d2286456c8ab83f707f64a928adc0cd0af2310a8a1c0c10172069c0d692ac991b022462f80710f6e03042fd81130ae613c40bc80b900be17f42d3859f019614641c990df191a069c00681ad045218dc1fb8471016e195c3a78671027d32368ab81e907ee1a243a685790d5a4a746514c5f8226080c1038579194d01c63db80c10bf6044c2b984f10cc606542b0807102f2017c9128c472416330404480cb18be4a5c8ab4c5f8bfa0fdc1fd8cbf21be32ea3dbc1130cc606543db827104ca15e464e47b78226198c0ca8c7904ce15e463841138cc6065408986858d0a09cc13a8c788d0b32141388cc482274a442b081e302f2030405c805f0226321461d8c5919c2450c04480b70caa1d3432186850f6e32641148225034e06d41158c6d03fe00ec8ab807b03a2148467147b783c630ec044817900be450c05b86570e9e1a6c33880b90bfa06b410d822b228e456c09e4113a52215842fe811319021edc1fc83fd0fdf465c66b47b78fde32540d681e3186e02240bc80b900be17f405b86570cb21d3c39e869b0dba088429f8cd721be0f94668835506c614043db8cca8fdf078c61b808902f2030405e80b900be17f41148031034e06d41f28c6919ae07fc1fc915709e214041d48cd082274a44331819502f2017c30485fd0bf60ffc089834f246a1fbc04480b70cb21cf436e8c8d18be30fc63c8c7f18e2499630d929e98bf03049549265040607fc62f52a98c1206541a780c1017217f42fd81a70352482c1148c5f0c363104649929f867611c456a526587fe05e402f8089016e196439e868d0c1206541a7915703ce140415f92a90c364a7c9328c5108e24a9a954c4f1018202f405c8cbb191608a401883aca53f186c932833b253e4a9a932c08907fe17f42fd8ad524ca4a7e2388ca28fdf18243318195069e0ffc0f181790bf630946168c211852186c101833b0fde499291ac663032a044c1ff81e302f2022c91a8c25185a3084614820306764992089c3ff2522078c0bc80b900be17f40898683184a4a7c8cd8c27195a02dc29f90df07ca19648f28c3106aa0d8c39e8c2f0dba1eda94fc1e302f2030405e80b900be08a493c823f0062069c5e68c23010e07fc8ab84f10a020ea4618411387fe4a443318179018202f405c805f011202dc32c873d0d1a48d49548c3f18824a7c11481ff005a4ad415f8112a5530ffc948817900be022405b86590e7a1b7491a8c8d0cb61cc438686550e9a192c3318195018202e496c861b257211c4649822524f208ac9548bdca5b3022406080b91916089493c822b2552) (ReplayFast.packedGroup 6 0x452242bc093050608a401885fd07c91ece2d3859f0bf6024c92a828303c714642b940718cb2481c03d400783c6001c06680c500e230a45e691bf0af244fa30bc5110af2327a1edcce10886307a18ccc9517aa11c45f540af8af2321a038c007019603145e791bf18a201c49368c410632316429f85fd015e2a5c1e78a74815f001c06580c5179e46fc628807124da310418c8c590a7e033462180af03c6466c90a8c55032e300c06a83db187a06cc125918c87b7017c01d81ab249e088218cc0070196456a003c07103c603042fe87b3000e30c486f8511227d001e18c87b303c601c4936919b02f2030402f85fd0bf6185c0cc819718ae215c0038c6b21be04f4338874f0cae02dc8a08a9b152e047c2b18c58800f215c18c87b30bfa17ec0038a9b152e158c62583cd879a29ba003cc0d10ae030403887b30c2e066462b81970632001c0f1926d233605e402f85fd016e195c3a786710d361b9c8a38bdb21be0f6c06a813e87b7303c60b83d507b5303662e861690af030403886170a2231aa30bc07124da185c42b80c10f66315c198826f000e45ac644461790ae01c400387b3233e0c640f1926d233605e402f80b70c2e45ac0ca8c0c8c2f196c398870d0cae1d3c34d8671233605e409e81790172054430b9147232e4b0c62351978bfa17ec5ed8a9b152e437c8b6c61b2575451e62c9147045604fc006821a8c2f322c64a8c9907b3186c25341af890e17cc2fd853f08e60f54556821f04420f6430b81aea293306c2388c1697db33842388c4a86331ecc03880c10bfa0c640cc819718ae2fb463590df0a22450408f916ca283307c1fc8c1698d7065c8a44c5798ae09b41378cbb0a22331262bd26d1916323c2888c5697db2fb418c81970f66078c038926d233605e4060805f0bfa02dc32b874f0ce21a6c63590df0a22317409c800d01aa08848d08c1e98bb01c49368c5d188131ae60a80d502712fb618c819717da4504635916da51e3162635c7b318d60fe48fc91a698d7312c1e983cb14e9319639e863497db0c640cb819900e249b48a08bed189b315c6354bed8632065c8a081510f66001c0f1807124da466c0bc80b900be17f405b86570e9e19c434d86e723522f6c86f8bed18b244bc62883d50a7e0f6410f8099045602a45e74bed82a2065c00381e300e249b48cd815302aa047c5f28bcb24b2465a5edc151189a054c0aa8bf917b649645f6916d18c946a6038926d22c945063d98071018214448a04319863246a49588c1aa3530c642fe84712292437c62891a7823e305a8a4c7b32283313408f8c14863301c400387b3233e49b45f481e3233605e402f85fd032a304c13680b72282195c3a786710d36215c09c800d04360884115831919a2338486f92ba8633078c038926d233605e402f80b70cb61cc436487b3000e03042388c4b0c36452418c519f8bfa15e49578cd1257e32aa8a0c15100e249b43d98be9032a304c13681e3233605e402f85fd016e195c32d874f0e621a6c3648857228233446708c5521be054c0aa8cd717fa2f7c29f8bed0456087a8a0cc1304da17f42388c4b0c360c640d08c4d21be4852625c5fd2281304e2fe8cbb1982437c2388cbe97d318dc2388c948f67078c038926d233605e402f885717d21ecc61d8c27233e09bc05b47b38f66215c038926d0bfa304c54b8c4b0332322c66291a70a7e32fa625c5fd18262a5c2fd8a9b2352215c1c981e30b4e167c0cd83310abe144c54a4c13a3521ecc5f4885703c601c4936919b02f2017c60980b718960664635cc8b04de3312625c07124da078c0cd833104de4592609c7b31826126c0cc8c6b225d304e8d4800700e2078c0cd916b188a047c8d48be900e2030405e80b90bfa306c2388c1707ca312c1b18c12a3531ecc5f4885703c601c4936919b02f2017c08381950226322c662826f016e195c3a786e7234e46a465f51a783c601c4936919b17d205e402f87b310ae3314645826f016e030405e80b90bfa0f94625836319713036622811f1819467e5f4885700e2078c06080bd017217f489f83e518960d8c617519798122f2c6028bed22db06ac96b47b383c601c4936919b17d205e402f885718ae02dc32d87310e1a1ecc89f916d1932324c6208c5d232b4a8c64a516d90ae078c038926d23362fa40bc805f18ae02dc32b874f0d36465410d822b22d9465642b80710726030405e81a70b4e167c28981f4a2db215c0f1807124da466c5f4817900be315c05b865b0e621b241c98007018202f42d3859f0a2607e415382bf06720c5a8a4c339054d44fe038926d03c644de3418cad995a30ea1edc53f07b5029605c80a498bb01c4936819718b923362fe85fb0c3611c44664c5784da4aaa625c6590e7a1b741aa803100be0ecc91f83a097d3215c1fe83fb19c2065c8b68c5890af15e400343a3a25e31520d8d16b1961001e00381b1193a0654621811f181506c60388007018202e42fe81b1236632a42888c9f07ea0f8465141b180e249b40038c8704da078c614919b02f2030402f85fd0be617ec05b86570e9e19c434d86e70746327c86f8ca307aa1444654853f155a2a5c110821f07b2185c2358473035f06c40d78555216d14462fd92bc87ab09b40078011027e0f5411043a383c601c4936919b000e321c136817900be02dc32c873d0dba02e42fe8ca70772)) (q (ReplayFast.packedGroup 6 0x334464a8ce121be470c66b4c45854a029a5fac185030e33021eac0070bf60f5413d8333068e2fd46224825a35a02da30cc26b22750f561ea80af000e17f42bc84f90c3232ec03690df197e209406182772386322a412c5fd01264b54412461989f231e41ecc5fd0b4e167c1c983d887ab02bc00385fd0bf60f542588618989717f48fb87b68c3317f42bc92af19c20ff41fc8cab199d0f5608a83d487b3147430c43d5815e17f42fd857907aa32046658c8487ab0614044805f0af21a1405b865b0e621c3405785fd0bf6337c1c990df07aa0f6454b916d15350f66036800707b2315c64a43d9830a02bc1ec44ff82aa23321eac1850112017c05b86570e9e1b9c34d8671015e17f427f8c4b035a0f541eb87cf027a086c04c8151045602a45f04cdf8d0a02bc2fe85a70b3e147466786190cae1d3c34d8671030a02bc04484ff228e04f230cc501152903661ea8a97153604f409f83d70a72150430c848d01b2035c85b4c5784ee315a667c5fd0bf6334466a8ccb8c362a6a663cc6f026e2f4a662cc8509f6338a657cbd9026e322a1f1c02f07c531ae27c85fb0512001c199806f0c1212d41a9921b18a502be08a80ae98d3169c2cf85fb04c2078a29bc27b0a6d319e2fe9162981b157c5394bdb858e1f9629f89fe8f0f01ac13c80c28d33169c2cf85fb0d3106be338869b0dce06ba39dc2870a211b1e02f84f1259e455a0d7c26d030a02240d7469984fa078a27fc6590e7a1a3464c809324aa32141878685000e017c8de827703fe06a411481e7004600b415f82c7021e307a27ec39307ea1ecc64944f384ce09c463843cf850644fa08ac5fd0bf6001c25840afa3f2045405780cb18a908e627a8aa48463320467085a70b3e334428e81b18a022a9209bc27724f102be057811519c2335c1fc8137198208e464a853f046232040d880aa846304541188ca504062462118c0070bf609ec118833284730224003805f0bf6024c92a8281190208a419b8273034e06d415f8c6903fe079c348870f0cba13cc05b4137815e045467083f90112017c0c28275016e195c3a786710d361b9c09b926d192a06be29f81af0442003409c4137815e045467083f90112061402f8275016e195c3a7869b190204dc64a853f035a088209bc115190202bc67083f90112061402f8275016e11ac2398137194a080c0498275016e196439e868d0be6452c1158227034e06d48ab81e718d213fc27e82c1047242da09bc0930cae1d3c31886550e9a192c08a808900be09dc93c822504522f7c11581a7006e11bc04d83cf026e004a317c4f5190514f63c38c768a6f02542fe8c0d07c913e61988cc4822b47e408a446f806e027a234c22900620f8a08ac471015e4abc0c3808919b613e434c8c93022a32fc142827b17b618ba08ac4710d32324c27c8261017e02bc66d846908de4abc0c38089000e017c2f985fb0c362ab429b853d0d8e09e465180cd016e196c39886c9063a0afc16181148d8f02bc2388cdb0c361a6464984f904c202fc95781870112001c02f8c7f035a0b2405b86c7057e0b1c08ac11522911b1e02f831d0d8e1cf4346807503cd0b262388c7f0bf6186c556853d0a6e11a423781870be6196c39886c905920c7234cc0af255e02240c384f904c2017c23882771946033405d925518fe336c1408cbf0c3615ac27b8cd88ad702dc32e870f0e6615aa27cc0af08e2336c234846f255e061c044800700be17ec34c8c9304de1f9465f833717b602dc32b86590cb61d3c39e87310d361a34364873b09f11f962fd861b0fce1f940614bdb819631423c8ccdb0b4e167c2fd87908d3302bc2388cdb255e061c0448699019a0314651927917b918be63f8ca3040618ba3c8c51d23d22aa239dc2eb17b513e613780070bf631fc39d8cbf066e0ccc15f84f88e7731fc0d6826f030e02242f9861b0436088418e854f0a7a0b2234cc05f012649541148c7f004600c40d381b504e6319c0ff915709e20ea48f444f980be44ec1018caf068e328a057c5fd23ee02bc044805f19ae13e4130827d050e0a241418ca51902330464a80cd035a080c0c2869919a21cec1e991bb218d1cee02f80b722ae1954278874d2182190c665911319bd1a661fa915709f6337a27cc0af19ae02240038579194a44fc66f8c9509e6098c10780cd0bf615cc278805f059633442888c81035a47048ab868d07a61cf434e8220859703341fa82ca89e705ec62a43e184061cec89d4231868e32c2057c089030e02bc130827d050e0a241188c13193a31e435a8cc2846302bc05d846908de11c40c380890bfa0f84141828704fa098402f85f31926328c63f80cd035a080c2b78cd90d6a333c8608cc7007a0efc03d86430e9a1a2434c91c103ce086c27c84f3058208c235ac0cd07f613ec165407180e202da358c20322ad02be23881870112001c02f85fb015e15cc2bc84f1227e47e465f8c931946336419980cd04c6083c19c829d0d621ad439e870f0d1a19748e080b718fe0fec2888cce815f11c400385fb0ae613c489f80af23f20c660038579227e328c66c820f06321e440614319994618243028c6a815f11c40c380890c6e0c640578c9707f6031413382caa27f024c64fc2290046315a635c08f17ba096c11787a098bf2f7412d8c5d845e317a62bc0930185303601280c297d708b41474bdba52a) (q (ReplayFast.packedGroup 6 0xf842b1482d815e001c35ac5fd0bf619c6258829c8c6f032c0668c4287c30d6c1fa808d09e617f40488007029e0374861805f016e195c32c874f0e7a18c434683e10c6e198e603811b17dd18de2fe8091000e053c06e80d12186017c0d6801300722fcc5f28203058e44ea165c3db015e17ec6148c3504ce023431b82870ae613c461c82cb02fe308231bc3db015e30a400385fd0bf612c40578c25011a099c14e8c370d6a30e20f1c3930b4e167c2fd81e28c2f185c60a43e5a58a198c64343db815e001c2fe83db185a4894048867087b715e400385fd07b649b413c863723ee326a1edc0af000e17f41ed882d012a437c1f28c31005e053a416c3db0af2001c2fe85ab0b3e17ec41690c30c6e0bdc2588277218617ec4178bcd0a7a31fc60b861b058e280a5e6c5fd0122001c0a780dd218602bc341853f0fdd20be2fe8091000e053c06e90c317f920b605780071862326c0368c5687b7001c2fe85fb0962167c2bc85a70726147434280af000e017c2fe85fb053a0f6c1e4809507ca00bc1aa8363224630bc61d8c3723ca0ecc1fe861b074220bc36e873d0cb202dc06291bf17990f6e2cf85790b4e0e4c28e8685015e1a0c00385ab0bf61edc41690c30c6e0bdc13b8bf101160f6c29f91e919ae305c30d8c4a87b717f40488007029e034486180af053a307c1ed8c85058e46bc0658c58905b167c2d383930a3a02bc00385fb1876309461b8c9b0c3614040498277105a030a31bc5fd0c6d326e05791369897110c5ba4bf18b3e169c1c9851d192a2fdc5f84c1b815e1a0c3f78bfd0a7e158a5ffc53f18112ff660f8bfb82362ffa2b1c563182d2fe660d811b17f92fde64c850118dd2fc62fd8c9918de302430d82c714851fbe1ea8c088f9b09c463746e789f630e236cd225185a17f404880070ce3053c06e811b17ed18de048814f0042030a30bc11b17f1158e08d8bfa87c3430c60485fd0122001c0a780dd07ab046c5f843198db2190a14ec189031a306c8618c3681b331e427c85fd0b4e167c28e8cbb0a022dfa05ad1810db502be05785fd122601d405783d501b20a7405a833101560bac8ff82030c2d02d614e80d907aa001c30485fb0aba0a24199833706720afc18c91f923120c3c05a8c6b0ac60f848a28c808ac7328c1fb8ca4863315741878007079e47e464983f718d6325214ec0d907aa02bc30485fd0bf60a741758319152e2a6c2b1834f18b20f3619d8a4e8633036414e85fd229e437c625429d853a036431b828723f202bc2fe8319079a2a5a31bc007236e19c42fe80af0c6e45ac640467181b218dc8a28203015e185a31bc3d501b2001c31b915b07ee451a333d2a725a518de06c83d507ea47e4651429d81b20f540578007053a4abc17584fd07fa0fe48db853c8c670cec969453d8bfa1fba27ec6090bfa13e464c809324aa32141a78c5904060cec49342eba36632a214ec0d9000e0f3c14e863707ee045464a429da3f213f206cc3d5015e036414e82eb015614f430bc5fd12250bae14e83d5000e18242fd828906660cdc8c485fb053a0a241ea800701b20bac131861706660ce42ae830f0112017c6358c831902083c0c3929a8c2f03641758263000e17ec14e851185120cdc15f833306720f8602f83e085d7001c2fd829d05120cdc15f805f23f21b9c64b86170a220bac8db8c8f0772199a30bc0d9000e0f5414e82890dce325c10785fb0ae613c48fc8c93066e0afc2ae830f011204d402f8c6f18d6216c412863323450a7630b829d050e333a14ec29d0c2f0f548f543d9834e089c115914a853b0f6406c83d50112017c14e87cd258a02dc32a874d0c86185c65d8c79040606b436390c11972444c66146178112017c05b86570e9e1a6c33880d9015e17f42fd8a9b0f9e04fc09e800d02a2086c115822f045a185c634c05f016e196439e868d0caa1d34356820323391f3600387cd079e322a3e6c3d901b2022402f8267016e19543a686ad19a231bc101929d18810f660c2817b188d0a761ec83d5258a0364057808900be17f405b86570e9e19c434d829d0f9e04fc09e800d02a2086c115822f045a185e5e991e118b50a7632c873d0d1a19543a686ad00be080c89d91c1057e13ec14e92a719850f661c980d90f6631a46458185218e0ee464b40d987aa02bc00385fd01b2185c65480ab18e20f648ad86e7190e14fc96689688dcf0a0489f43d9815631c41ec8ca88c2f036418783d50112001c02f85fb0aba0a24653913f066e15cc64382bf09e21b9c30b8c7118d6081c1358ca5030e2092373c007051217ec2b983370b4e167c1c9851905b6326a06cc3d523d60f5464e818501b249b43e640d987aa32740c280af0112001c02f85fd0be617ec27980b70cae1d3c338869b0dce45b48ad83cf022a321c06c8ca4a2db0f5464e818507261ecc3e6c7cd190d45ae1018912a2b717f48d5453d840614f28a3d1b7194945061128c8a8e4318e43904cd1800e0f3a5c0c61b0a022e023e6c08900be0f5496280b70cae1d3c33880af000e17f43e6813f01a2035466850c78112017c05b86570e9e19c432a874d0c8602bc637820300f6000c09f47a9994a110c6054667872632546498c0906b61ea422186670dc20e7a66fc85b04d631c2668c1111815332e2fe85fb19950f561ea8279199f01ac05780070bfa1f3c0614cab8bfa) (ReplayFast.packedGroup 6 0x305a0a7c7e5029d08c60038331174d078e0578699018202e40cb854104620f8c0f18c9487c70f8c11445418b3e169c28e80070bfa17ec5d28bc5176626745c08bbc815f02bc0498277193d14f6632864e87c7008c1edc01b00f90b268ea809e815f02bc16486b518590b268db8bf4815f17f42fd80af0af211a416483db07c632fc27c853f096213f60038bad072601b42fe8c130102012402391cf0f1a23221f1c5ab0b3e0bdc2fe85fb07c631fc60b8cdb058e13f450143e38b56167c17b85fd07c614f454b82c10a7e0b1c642453d87c617f42fd84b108e245241638c8087c717f42fd89f913fe11c429f84b119c10f6e16485790b3e169c28e83e30b3e15e42d3851d0b5602bc17b83db18fe305c66d91e90a230b1c4fe43db859215e41ed846883630b1c60a8c1f058206c2198c007174a2e745ed8bc4859315e423485ab0b3e02bc17b85fd0bf6322c6378c0919320b1c0a78393096217f42fd8c9517d2186c51e414f8b4e167c647851d17ee27f2057c14f0af211a428891b707260cc405785fd059232fc6238c1309f214fc8e882cb119205545ec42c9a36e0e4c234919b0a82158c63f8c510a7a018c9578ccb059202dc16580c717b9158e8db85fd07f214fc3ec8a9708e206bc62a874f0cae02dc06382cb17bd15068db83930bfa31645f691d1059621e429bc15517c114462cf85a70a3a14441f1c3e3197d14462fe85fb07b6336c3c884fd8c360f521edc5fd0bf612c4118c5fb07b614fc556861b04610f6e2cf85a70a3a3354670847107b511a6656817487c731e465d84f90a0214fc55243e18c361e421edc5fd1996331454a4331800e17f45db8bc50a7e2a5c8db899c83c732642d3859f191e14745fb9292829f324c0a78c9907f231bc0318007174e309c03480af233631040f180b7018e474a165c04700d202020f1c5fd0bf612c432d87310e1a32641fc91951915053e034827d022b030c0138110815f02bc136826b18f102be3e68c8a815b11c4658400787c6045427e80070bfa078c04a82cb03c6025408a80af0bfa02b4613828108d102b61ed80af1852309410185fd03c6437c08a86830b4e167c05683310a3a454a056c14f015a02cc08a80070bf614420f1c3e307b6053c05680b3022a02bc003805f0bf63094614820303c6024c8aa8281045208ac1998337034e460a0f1c0af029e02b40598115000e17ec64d8511184d053e1f18007029e045429b83e103c514de08a80070a6e18da0f1c3e3029e0f6c2fe90df022a02bc02f85a70b3e30946188c29040609940f183310a3a0ff428091910f3644720a7c3e3022a053c27ec00707c317ec142833705b602bc615414f822a16ac2cf814f07c2430c31b846da4824a241a382f287c3032c0578c20829f045400385fd0b56167c2fd83e104c20ccc19b846d0122430c0a782f3005a0d1c1148cdf22c911b608a80070bf6098419980af184a09948fe8c2887c30f841f1c00724410f861ed8115061e02bc6148c35184a0f841fb83f918d630da1f0c203015e30d40468115000e017c2fd80b7223a196464d8c270e7a0a2434691e7066d0f6e08a80af000e16ac2cf85fb04f60ccc19b8347243a0bca08ac0af022a1b621ecc3f50e7632ea08ad1f902290b2e1f1814e83c717f486f80af000e017c42b8c67005e0d8c8918c2f185230c46128c27007a0ecc066820300f6190c3a686890dce470208ac1e3022a49b464d85fd0122001c0a780dd21860b2c2b143d58962335a165c1e3022a49b464d85fd0122001c0a780dd218602bc341926d07a9045605780070bfa17ec33883db03c6045434283d90bfa0244003814f01ba430c2b181e30d0a0f6c08a83d9015e1a0c236821505960bac1fc83d309f90b2e89285fd0122001c0a780dd0c6e430c1f08663011a0b2a1f0cc0b02362fca1ecc0af000e30ec64d8c29186a30c4612808d07f21ad410180cd012602bc02f80b70caa19643a6873d0d5a1a341f08c01058e0f640f343e18406033404983e1005a089c115829887c3001c0368110822b078c08a926d07c111b6057868321860b042fe8091000e053c06e89dc87c3326c2fe8091000e053c06e90c318350f5616083d50a7e2fea160cbff183d0a766518c870a7e32a208ac82d0bfa001c2fd84b103c60f6c08a8091218617f4003814f01ba198c0f183db0d0a045486183e10bfa0244003814f01a216ac2cf82f70c6e0e4c3db829d05824494165c22b05950f862cf83930b4e14740468cdb182e335c8f4844310390b2e101805f22950b06651928b18161ea404691ae853b0454861863707261edc02f83e117e220bc651808b035a47a435841158726167c2d3851d015e30ec6128501015e30a410185fb022a30dc30d897683c702bc00381e3053a01ac143873b18620244061429d905a001c2fe85fb09620f6c14e80912186001c2fe814f01ba198c1ed81e3053a024486180070c6e17f40a7802101ba0b04141802f09e61fbc30b83ad0ac606b404586c707ee2fe2160c00701850a7627980af000e17f42fd8c35184a12c40578007079e309c0d686830a7215040468c290406033402f85fd0be617ec14e8c372286455c05b8c690cb21cf4346913b0b9a0b0454d846d08ce42da0f1c0070bfa0b2c048814f0042078c14380c283c70b2c861882d07b618dc2fe8091000e053c06e81e30506))))) (q (q (q (ReplayFast.packedGroup 6 0xf4443941af800e17f45d482391741020e03f806b000e06bc0418bac835f01fc0358007035e020c5db41af8af201fc035808324da313413c806b000e165c2fe85a70c0a2f145d383f90a7e2a5c0d7874f0e5e078c5d98567178613c40fa90c103662ec42738ba309aa2a7a0f1c3f9000e159c27a8bc281e301ac8ae40afa426088203fc07f186a02bc61684f3185218241a78c21185a30940ba80f107a618ca078c08d019e05fc03180f08227024c85a40f1816e19543a686ad253a081461c407f81e202bc65f91eb193a311c0678c7904ca018c0038bad0bf601fc08989a318c606a48db80b9018215cc27881e90d121d343568299045608b48a0414f850615ca089c007175a019c0fe80810096318a03fcc4702f6001c5d68067011233041fb807f01260a0c1ed822880ff001c5d68c9d019e018c1328067198608142b0804b00fd03c607880af0c1216ac2cf834f0462044c63f8ca318a20cec1e68cd7032e0bdc0f18c16822708c406080b90c1202bc1a780f10b56167c089849b032e0bdc0a78225074e091c10d8c3f1886300c61e82c703fa23d210dc22b0b56167c17b866708d611cc2798185011217cc10d833b019e294c1e9829d0a7614d41608c07058627c2160c06323490a766428c6d00c607f48a6421b8b56167c17b866708e631c494589f123f642e44fa414f8b56167c17b8609069e13cc0a7821b187e310462c8bdb1805086e333818501120cec0678a5307a60b0403080b70cb61cc4364821b0a7e078c637421b830a32141638316829f0a7494341138c1202bc1a780f1029e044c6388c4305d632a46528063043508c630480af069e03c42fe85fb0462328c628833b07aa0f3666d85fb0c36295a118c0af01e208c41e691b702271824057834f01e2044c8b380070bfa17ec5e28ba1133a2ef419d861b15a9044e304834f0c0e17ec0b983a7017e044c19d83e307c2018c3f6861b1901044e304860702e6044c62c8c55119a13e6899878c87c70cec1f083f904362f7c0aa886e87c317f46708be108e205544444113800e2f145d0811317790f36304834f18e2310c1758ca900c6086c8a343a781261824302917b0449086e2798185011217f42fd84710c362b540d181eb894e02dc91e870c81e303c40498283045217ec2b980310046169c2cf83a70a3103c605783cd01e231fc64981ad00c6328c628833b019e435c1028cd881e30f3405e80af0c1216ac2cf834f029e065c17b80f122ba001c5d28ba917422e7419d81e3858e27c2078c609015e0d3c2d5859f079a17ec0608573029e065c17b866709e213cc0c280890c0e181412d817303d6078c0788c3f18ba2f4a078c063035a03c48e081ed040a0b1c60e40f1835a018c348868d0e1e1cf432e869d0442086c1e9822f01e202da0f1c5ab0b3e0bdc6388c432516078c5eb41eb89e6321c6378c411812325c031833b019e0b1c10281ea879b02bc1188ca30c1217f42fd834f18a20cec25885fd149e17ec52b92d119ad0cc66498ca30c12181462f42398676294c52783d1149108c62fe85fb0962053a0d8c65b016d053e30480af069e053c8b386090c0e181412d8173036208c411c847118aa31745ef42398bfa293c4c7833b045e2f3a118c5fd18862f5c652815508e221e20d8c5fd190e2f546208c9502aa0cec2388888829f001c2fe8ba9174226741e640d9931e0f444c440af815e02e406080d90af211a4114801b000e42f45cf40d9815e030405c80070b4e167c06c814f175a15e41188c8b045200c40d84231829e15e48a784f90d0a02bc63c920b197e001c5d680d902f202f429f8231033644bc8ae8063000e2eb40448bd9018e02dc32b874f0d36020410e804b0466318a118c19709f9053e0a7800724022eda0a7c5790d0a036405780c10172182430385ab0b4e167c0a782f7046208fc09b822902e600c40d88089000e17f45d28b9d178a2e845d18b9300c60b1c1fc804102aa031c43691d707a2219a118c0af0b56167c0a782f70af202f4118915d0b56167c17b82310c12181c0b98331047214fc43f83a3a45e1e3211ccc8518b22f8411c8c1e866331bc5ea8c09188208e616381e382aa21720d8c515217d053e2bc80d9072602bc06080b9032e053c8e881e30036011c11481b083c702f404041b18bfa06c40f18cab199621e429b8c5883c711c45f68c5517be14fc0aa887e836332645ea8c4109fe32520a7c007178a26746658bbc822713fc5c940d9811202bc0bc91c50d321edc342814f197e31e427c8cbb24160d6c28080d9181e0354089853f191632bc11f8c630082004c318874f0cae1b6c05b91b9018e0e8a089c59f18f21a6427c8cbb0a02169c28e8aa481b331e434c84f9197614042cf85a70a3a182430385fd020e044c623847101b214fc6458caf026e05540b988c6829f167c05786990b4e14742d5814f18fe336c8f483310d32336c0cb83e119ad053e05786990d0a167c2d3851d0f6e47140448179018202e42d581e305ee0f8c0a78215047e04dc11282290456069c0d8823918f6301c61f8cc718b60d6c06a81550082031c009853d013508e61638c15180630145e58501018e30741009156836327f40d8862f18f506c666989fc829f167c2d3851d029e06c463d8c6f190614fc11c43e38b3e169c28e8c85183e33541638ce309f627f2198c2f70a22) (ReplayFast.packedGroup 6 0x35ec7c581250fb63ab2087c30704ad01f6056806900fa3d94805902f0112061413881ad04421a843878677059638ec0b78f9502aa06bc069810f1d7505be04480d101b604e40ab8eba80fb02b4133838f00fa3d8c0448f91019e0cec1658e3502aa012e02590bc82db05bc308816c809700d40258fdb03fa08dc8c7410fa45e043a03ec267011606b4165807d1c1a3d5c117821d0d361d3c35783a3074f08147bb407d84ce06b41e98069074e07f4087922f00fa0f3402581af01a63a8a1e9c0d101b606bc1e6c3cd02aa054c6f543cd9c3a055c74843a784ce022c0d682210d361d3c35783a7045e3874067929c874f099c04582210d361d3c35783a31c3a03241d68157074e012474843ad81160884350870f0ca606bc001809a8747099c1d143a782a238740ab90dd1d210e8e067833b052d06be0458185035e04e21c7c26720063d8404581851f16033c1658e31045e055410f86a10e1e194c33b838e8593462c34d40ad815a0b2481090531ede40ec1328089035a3e9c06791671c9608bc0aa821d0d421c3c329809b066300d485e42c985923d94805902f1e3e02240c280d504e206b416382210d361a843a7870f0d8a19dc18b813903423e52164c26722ce0b241988f1d1c6a0b1c1d189a31fb50e8e0648063035207f411b90d903cd0cc6133808b035a0cc47798dfd030a032411782210d421c3c32986771e0205541c7c09b000604e2198c2c7031206b4045826704421a6c3a786c5062e0ce419d831b85f63e7a164c26720063d8478c8e310116061406a822f043e1a843878677059204e2056c0ad1b5a0b0e796811f1f4d029e047822b014d078e04481e2815b02b416142eb853a46bc08584a10cca05d418e429d893e1274946831c815b09c405682c71de63c7c6968f1d0112080c06681ad04421a6c3a786af253a3c02056c0ad1a7e3bcc08f8f56815b09c40318089030a0a740d682210d3a1a6c39e874f0d1a1b1489d8317015a0ce417d42c982aa3e2a161cd7b1e32047c7c542c180da0eb214ecf1d03c236320f1c13f035f06bc11041e1823e3e420d7d2610ce905d638786ca826f49d434840ada09a080c6d24083a02e0b1c792408180fe16ac2cf8081218611b2040c07f0bf6020419792b30102020c03f9231026e08c2041c08302ea01fc13d85fb01020cdc0cc92310c12181c2fe8173035e02b41d188c8815b01fc2fd8337033202b20d7c007133a0a7209bc04700fe09ec2fd8337017231141974083810201fc9188c890a7e15e40f0408180fe09ec2d5859f0bf60204179819506664acc0d78081010601fc8af915c810701fc2cf85ab01020bcc0ca91b701061824303807f02e606bc040915f0bfa078c09b82c118a904de304860702e617f409b82c188e213e43bf4137826e2f7a0f1c07f0b3e16ac04082f3032a457c13d80c2835f0204118413782aa45ca040c07f04f602342fd8347250a0ccc8f780b9017a0664040813700fe09ec2fd8347066602f40d7915d00fe09ec1a381e3054d06be0d7807f04f617ec1a383330332001c5d2899d053a001c2fe896924b62e8c1008bc2853b001c5d081750c12181c2fe81731726055446441af810201fc13d85fb068e0ccc0cc80bd01724a148f7808d035e04de11f813722aa20cc115801b00fa001c5cf8ba1133a2e8c5c980d500820554063809b0276192c10dc74d0cdd06be03f827b0bf60d1c19981af054e02f48ae81e38c1218144d1825c835f001c14e408180fe09ec2fd83470666066494285fd180245240409299152d020603f928504f617ec1a38333033230048a48c03051a0c3c30486070bfa17cc09b81731796055444488a307d60fa485d407f80fe02040f18230816f021c06482370082026a058c013249a1a42040c07f000e086c04080b124da18241a7807f03c6430c0038ba9173a2e8419d9219000e2e9c5d486090c0a32dc5c9825b045e2612058c07f218616ac2cf82f70c1202041a782fa8103020403f80b1000e2eb40d791b0816301fc040806b016e492c09a80b107b602049368007176e0a765d385790a7e2f1205bc08100d601fc05b81af00f908e6017838e816f020413c926d00d601fc86180070bf62edc5d08b9d174e02340bf806104da15e45e283f90a7e0a745de861b04722b642b487330e1e19740d180b684730fe4136800721862e740308ba102fe023411c80b70232031c5cc8cb717250a760488193018508e632d87310d9209b40038ba102fe0afc19c831b0c362ef40c991b68463001c5d5408180fe0204003821b83c62eb2040c07f218616ac2cf82f70102078e85e81af8092024430486070bfa490a078c06100c6301a040c1350162430c04880070bfa17ec5d28bb717422e740318271011a05fc1638579178a0fe429f8ba7224a08fc09b8277045208ac5d18b93005a031c02082c922460f440c98a3d0c362ef203fc07f010203c46168c2118520cec304834f000e2e7c4d18c2924da309c30486051846095c116925711bd03c6040807f24da020e2bc8468810301fc936919b0106020465f91eb193a311c067817b000e2eb493683e50bf60a1c39d83d9197601941ad80b70cb21cf436e857309e2330c1d083b1224e32e2040c60901060d3c03f926d000e02045db8c5101e20cc2040c07f010618241a781af00d602042fe8049008e473c3c6887910fe)) (q (ReplayFast.packedGroup 6 0x8bc064831a8e2f0a242a04711857e0bea387d1671aa91c36023912c863708741e9869d0672483c0f382bf06351c0e117807c84b30a24061425584b2183c12a46fb814e01f2378d0cf09bd1bbe0d6807d84c601f2375c19524091b9e028912c8db33e2c02586d91af6405c0928ead0cbe047c78c46e5809e028a36ccf8b22ce38c40aa82631f16033c718822f0daa268c7e846d5808206ac1b3c09b24ba087218bc6030cea0cfa11ac36706ca16ca10fc6c30d6d01f68f6821c809701f415f821f00c60c5c02590531eca40bc6508e3b04da061404481ad04421a7434f91dd22f2483c8c992a10ca607b418e85c51f2a0554063813d035e0eb493884a1000608d42b2861d013a1d8c242862a8da7055c17a404b862e087c03f807d0db240ec81a8e351f220cec7b181550dca3f6c0648c9104ca012c6c68203006e047c09286d31e3a3ad4095822b00d20b8c16c80db00aa411407d8101093210a40b981b90b660c2436a81de809738d47c8833b1ec60554064808904ca012a372c26503fa1b8e0648041046e1b4a36cc21f04ca0c5c0d6822123ba1abc36c8f6f1eae383419d80c70dbb08bc14d46d9843e01f415f81ad04ca088434e920f03ce081434f92a1210e185c19d8fc08daf036c08846d5898e1fac019468f81b64b2a18bc21f00fa0afc8b3831720a640bc6cc826d035a088434e920f03ce081c82c4317a2ce087c03e83171ec640ec6c68089030a3e440928eb5057e047c78e80db009e40ec19d80cd04063244132808f00c601fc0959045206a49fc823868f03ce069c0d48fdb0dae41041fd914d04561a6a347c33b0d1e45bc31886ad074608ac36a81a4862f087c132916700c601f415f808b035a0c5c6d68f6f1f4e080c066811f02f604942f68f2d1da61a2c8b091dd244e08741168ff901b6013c65e808f00fe04ac841927f210a0fec840905f0daf036c03482e305b2040421485b303720db40194317835a099415f83170406355469f833b0c2e08848ee86c4862f06b413282bf0bda1a2c8ee822085eb034c0d742ed85da169417a421f80fa0afc7b090212006402c13683171c6208bc10f869f2542185c19d8f8a862f3d848108185200609b4805807d057e459c6bd8f8b06760c5c09286c51d5a47740278221043e003411592770dab054405142eb831a0baa1e9c26307a50eb613683ac8da7021c8c746cd80c6455a365c06321ad1b2603188248c4317d431041af84da06ba363c26725391b0603292108d6b0fdc8dc46b18bea478a355c05521b51a9e03680c288df021c23746a1800e267234dc05503ad1a662fa910480f7017c03d45478bee151a2a2c5f70a89150e2fb854288eb17e423a4139811204e20f3c06303cd027e043809e843b022c10e413b811204ea09fc089027d0e8603283a08137021c04d439f80ca0e7a1d2c065074904f6044813c83db018c0f641e980c607a2085c06102150f5e04683d6813b021c04e42218116088230ec5f50c39187e2fa861e843f022c10f46918e8a1c0a346c7450e2d18ae3aa862a8d131d5437546878eaa1a9a33cc7550cf1004e39e80128d0b1cf434346838e9a3232340c74d0dc919d636a86d28ce31b54360466d8daa19b2337c7110df5199e38886f08ccb1cdc39646638e6e1c8a32ec7370ddd196e39b86e28cb31cdc38c45938ec2164a32bc7610e4d19563b0871e8c8f1b3439a46378d9a1c9231ac70f0e6518ce398870c8c631cc434046198e9e1862317c74f0dad180e3ae86028c5b1d6c301462b8ea6180a314c7590c05189e3ab86028b271ce42c940138c6a004a30cc6310025185e0c2826d062d17be14082288bdb018c30c416f82f605ba2e6c0530149165e035924a837f17ec0df4569812643b2274c5b709d107ce03581f287bf02541ef41fb80d607ea0fbc06b03ed07d603581f483f301ac0fc4229812608a2111c093044508960498224844f024c11345638bf618b22b0c5fb0c5115062fd86268a7b17ec31544378b7210da23dc5fd08f511f62fe847c88ff17f423f44798bfa11e208bc069022d028e04780a28153023c054411180d20442273c5b709cd13be2db84ee89d716dc27544ed8b6e13b221ec5b9087910e62dc8438886b16e421a443b8b7210ea29dc5b50bd914de2da85ee8a6b02448534149812205220a3c091028d0536048814c875701b41d5408187920202288c007236913fe2e985ea89fb0da486544f9800e2f12279c007177912760038bba88e7001c5db446d800e2eca235c007176111a60038ba887d7001c5d343e5800e2e921f1c00717450f860038ba087b7001c5ce43d9800e2e621eac00717250b2e0038b9e815b001c5e1407d815a01f481090531ede40ec1328089035a3e9c06782cb1c9608bc0aa821d0d421c3c329809b006a00dc85e8dac85973e9c1658dad024a45c476943d3a1aa087203ec0ad00fa3d94805902f0112061413881ad04421a8438786771f2a05bc8b88eba82df02240698153027101f603e80ad02de36347c8812522e23ad21d4d135207d0e3e39b86aa82df01f4056806902de0e3c69f8f57024a1f6c73c438f80d20ea43ed838e8753099c04581ad04421a7439e868d0c8e18d403180d3035e054c6aa80cd040600e48e0801300f613c41aa839707523ed21c7c267011606b4110869b0e9e1abc6898e91019a080c94e416f80d2) (ReplayFast.packedGroup 6 0x42f402387a883c3449c4d18067011645741e6876102da42f43c680d3006a09ec1a382a7045615ec10e84ef0d3a233c453888d00260ddc0d18fae833715dc30940af8d4e09ac031808b00860bac00380af18663d5c092811f1ed239e477980db0cbe49fc7b78f7502fe1fb47b883fb244e45843c8826b0d8215e47bc40af85d61a9c0218367015e066c0f081e28587065408841e384d606b4045873903c6047c7a18f45040e1a3c36684f70ac9078e39c826b035a022c7df8fc1040e15e47e183ff09ee1b320cdd2830da502be02186a705d60d9c003826b00c6022c39785cd03c6066c06d80af20be4214161922722c21d3c3cd42c3997a0ffc1fd908921024a041d590cb05c60b6428487e4815f0d9c0f1819b01b602bc3c882c2815f1cbc0d680631f4e3efc05783ff0af23f0a0f1c6d703c50b0e13581ad04421a7c9508617034212820f1c72f035a018c16180af03c6047c39b41e384d606b4031808b1e02078c7df45cd80861a9c17583670eba065c2e6811f032e06b413582210d3a483c7a2820723b613c427d83ab1e711d7636b86d38b9a04ac08f84b51e8117367808123096a3ef2286c62506650eb6284850d0b650d9e39e881d24121cf413581ad00c61d74110869d240e0d9c0608197075a034c09280390da606bc7e08e1d02a2081c2e6807a875b06b413582210d3a483c03183ad1dd2081c8ed882589e20eaa1b3c72f0eba02bc39e806906ce049409486d31f7a387425a808f1f7e030c1ff827d1f850d9e39e8e9102563b9425a83670759207676381251f3d1d7676981251f4d1cf639e8f01024a397a39ec11b023e3a4239bcf430d1f0ffc2b2c5791e8d12862bc826b035a018c0c280af04421a7434f920f23264a840f6813d063a12842b2909c875b3b4c7738edd030a0fec05742eb8d4e06b402192011a7e355417a8da51a7e09ac0d682eb1b5a09ec1a38dcb054e0bec2bc822b057e373410e84f70d3a483c0f643a7849a184a175c26b05d605ec5da8473035a018c057873d044234b434e869f01b6483c950875d0e6e33dc0aa83a7075a35a4115868f054e04041a4857b0fdf12643094737835a09ac06d875d00d2023c06181971b920ffc39b475d818209f408b8dcd057e07b42b2831c85d7013c02a8cf705d635a239ec1ad04d6088434f92a101aa0b1c0d781a10c2d0bd66aa8d130eba046439e82f485d705541d341e381aa0b1c17581e28e9b17642a046a7808631f47b08c7f0d4e35ec02f8f8b0196049408f90171d5a3c6406d865f24fe4084814874d07f640943f6d28121960b6417187eb86da1f961b585b28e9b3e2c0bd80af001a06ac39a8fd102a249643a64735811609b48bb46a7a4061a9a057c08b04da02ba353c9a31fa206ac7b08ead01a63e2c08c8153202e3c640d787352041020e041905e8b9b023c1df83b91f5e3ed42e686a68fb708d41c447d99a7e459c70680c71ead1f36080849902e51ede12791868f5339040638f9e8f3717b43c8c2bf25011e363b080d3035e392c0638fa68ec33a440638dea85eb36b417a8d128ebb344c0a98d548eb7081c824475980d2065406147578d361d5601680fa8ea70d24309474f840e421a3a6c3cd0e9a37f40aa8f008e9b05443478e2702aa3e023a2c04f230d1cf66968da50e77065413d834705ba0cb239cc17b03063c0239bc5791b991cbe0c2817b1f4d1cb62bd86128e4f013c89646d980a21b6238cc30b0ab20972388c27b0332030a36cc24b230d1b560cc8258814f0d5c1cf4043814e010c82643d380b20e221b3c111005e432a021c0a7008640d2198c4890c05012e13284f70acd010e0538f690db206b4132804b045e029c38c81550e5a0d9c0218da5224e419a025c0a71ed2029c7208719014e012c8b38da5024a047c7638f2503c3065436b40a78096029c198902f1f2a0f4c0f08d9887a738ec805826b1eca3e540aa80c7074e268c7f343a784661b521b3c037018a0d9a198c0a700961b64393833104ca3d8c70681ad045e087434e920f0116033c1d3871107a50cc6198872f024a047c75a865f1e391cbe13281ad0e5e00dc396472f824a37ac32f811f1bf90cc61988d8d0e5e3c7439ad1590e63006485e472f8232480c75a43318e6200d419890bd0e5d0cc63988035023204841988cf71a26371c0218db50e6710cc87181008e2317b419c87108e6306b4132872d19ee1cc49048dfc8e6309940d6872d0232480c6f5472f99ee34b401f865f1a251cb60678155045e0d9a393cf570e323e4236ccf610db2400a053c04b22ce029c6cc81e11f291bee15b86b90d9e0cf20f0c125023e3aec32f8f1e814f459c02580a71b1a1bec75a865f03c23c72391c1690c251bee0928f90814f459c39186fb014d094e12982510c2505ae0b5912c8df7080c1028dca8ddf0d841c4431b80620e2a053c723035a459c18d80cf014e34fc0928e79009e1bea053c31b0e46012c05386ef0032013c8ac8125023e397a392c5b50c250c6e18d8f568e471b647b040a780961b6438c8723019e013c0534723a2ce344c08c92091a591c5e38b832c8e331b6418d82051f811c0e01181d686371b640d6831b019a1c643818e1c8e3f123418b471980961b6418d87191d22013c377c0cd014f029c377471982363c049048f9e837306e40ef470f8b261ada18dc6d9035a098c045870f1c3a))) (q (q (ReplayFast.packedGroup 6 0x3c1a641cfcf04124022387c70f056d32060fe81ff1b3531fe5ef82b685334b1c14c4c7d861e0bda63dcda702423492638cc6f18e2342c034806718f304646924c7180d231bc0338d4c98df31bc08f81251cb531be744811b1df531b60108015020131ae08f8fa298d301a40338d311ab2046468b4c6583fa3672631c6b90571317e27d8d0498bb184c24c838898b708146b04c599a9208146a54c57840e083c7c34c558926184a628cebf1a12081c7544c4f840607fc7f04c4d80da01ac2b6851a989701b40358c47898a1462622c2650d99310e0c781109883124c0bb4c3f84e607a261ec499086930e600e8025005600c48518438986f3e641018f8e848706ec121856893bb034c0ab813a827317642b04005837a07ca001c22f000a04e4001800d13b9001633b919322f2194491b8005013530ce238813e93bb098c4ee4bd986e216ca149c08d0a7e06b414981e917b21a4a149c2930d4708743518bd98c8e159a149c29317b2159a617c165020930b61b883de985718a433285428e1319943844c298cae1ada611c11105ed308607780f3115d1de607780f30ef104560348114983f01ac0fa8029018530763a0871509b1306e2e885ea982f15b42eb8540982b16fc2f04c0b8aa2302a3d4c37d0f5210842c6859109be2f7c15c47a98df21bf432c86710f51304e25f84d8977b160c2c28bbc981f1764191853c98170dec29584d8981316f42f047458e8a05c2603c4c509cd301629084bd0aa213641f786670e351d7627484e700b21d7232ec555013218a432e83f28473006411c4c0380a6028a600cd7320260ecc80a4bff975a1dba5e9d0f5056d1dbe3b787e30f262f4c3d0808f0f621dcc3e180991c8e14c43df41bf8bae06fa5fec1c909c12fee04a8091092611f25fcc5d10a752fde2e9853a97eb00a40f94bf3891a1ffa5f8c489075120262aa880897df3a2473881551bc92f2e2478bca8f5703cc5f647a58f561e925f6c2b90ce21d2c2f247ab8a9a1eaa401c48d090e200a5f4c08f002e024c01481dd04b92f96047809304b609542ad8ba297c3136c5efc6590d792eb6183808f01260a945d64bdd855603bc15c4bdb85560ae25ecc635244d2f5e74081551bb92f5625f84da97a71dbc1804bcb812a0244255847c9753024c5d48bcb02aa055c7424bcb9752023c0498de102a6384a404c54f10111dbe3b787b186121f323bec3d108e91dbe5d88bcb0f6203bc00b90bd0ede1d9c230877d021243ec3ba4bb5812a02442488bb497972f3c3d8cbcb0f612f3e07780f30ef52f36244877697971dcc013801701f62ec40478091179604243e54bcb9ca6375c0aa8e54978b173c8804bc38806114420f4bbd883e2eee15c8bb78ce21bf23e6c08f004e005c04887cd02d92ed6204847e9767005c01481d6976302e40138116975b156412d4bab8c52196426c4ba9811e024c0488e031e9a05647364ba3802e00a40ee4ba197462e8474581571c2d2e8e5d18f50974f18fc20f4ba58e7a10725d1ce7302b2381a5d0c15302aa379a5cfc1571c3d2e7631e839e84ff09fc0dd81f49733254449e837b126107060e081c30b652e4e8c3830b22592e0604683f70d052b6606480cf19d52b560278241230d2a961ee84b708f5295e13b82228ebf1d7c39f4a3da162178a4ffc4bf09bd14de17d853687af11c41eb49dd845e27724fec0550201277604d925d246d267613d82a6930b024c14080c2919f0a140f948cd8ab2461a464c6190c89223626582c98bb616ca14bc263052e0b2491b4889831e037c08b486f84f60cda433c71106a520ce25e84da8cab1954389482f892a184a416c495086920762ea853a820b03740a340ff820a006407f47e5881210d23ecc4610e751ede346872a8f530aec2c784de8f37155c30947918b6a1e3618583918ab2184a1c3c387003a0e423b0c0530ebb0d8c1c4475b8bd61684274474f855619c415b473d8cde18b239dc491081210da39cc54b08ed1cde204843a8e5f071415b472385560c4416845478c5219942a343658b5a13a4273805906ca0e22352c6570d491c862c882b88dd3113c88b46df8cae1ba2369c37308691a9e2de85e48d3b1a7415c469f8992131c019469d8b0a1792347c40908f1190e15080c28c2f15c406145cda4a60cfa2bbc44f07511596301857f0bc914d692385e0894319743844477811a022c1d343a9a48e17921d3c4bf0a8d0dde140913c8013018c36f91c722c2472c00481e886cf00640eb43198e42141217ac05322590bae107835b07720e8418c807a85c7056404d41e3892e05da0f0c1e11aaa031470e41e18196031c67b41af831e037c0a340e788ee14d2057c1470296039c23c4043808602bc80192011b1a3e44092812b023e40d475a90451e3a1d6c06d927f208e197c81d827101963d8c0bd808900c6324c64881af1c6a00dc3f6904107f61a0c321807b077241220d7c0db24fe411c32f903b04e2032c7b1817b0112018c6498c910fda41041fd86830c8606bc03d803b0db23f6a0d7c04f07660ea20b5c053230d02be02186a7015e078406580c51c3a3e7c0d681af009e05ac3db8c4f000e1c8c89641af9eae1cf474881af0e763e9a0d7c0d301de06ba0f0c0af0fb202bc353804303c2480c6aa80c719ee013c3db816b24062ed423987230f6e0e9c05141e184d606b403182f503c2) (ReplayFast.packedGroup 6 0xfec2c98d1f040206a462286cd1a4609cc2bc8d3483a3326c40c41038c9e1a140e8401580ba046c00a805d059a046408140258906101420e40158f4e1e5c166805d01d201ac0338c710236326400a8d4909f612d440d844318d1005664d811b102211842178c9f197202f40358067004a008400a86130716312c2eb85db066a0bfc1848d491a9e44b40a382c719221db2408c025002a0e344088c4b0bd2118a64fc06707c1204603580671932204427d8d48902303cc4084c9980ce356a638c11900b931b630e90ad0bc931160d48c44985f12dc3094bc183ae13b205fc089010e022c05f80bd00ce00840118bbf19d233c4111830b028d2efe00a8b92903f1bd420e47a780ba046c3d3480182b2054c70747a780ba0474033805d0232355a3cbc05d01d231c21c8c2310c250b3602e82cd072203a464f470383fe3f922c9c0150e050e46166812500b90d7e04581ad0c310b36033806d00ba01a4162cd2b0232354a149c5eb0b4610da128c5ad087501762c9879700da019c02e8d530207019c6a880670762356a02ec5930f2e01b4033805d06be368a02ecce30b26040c166806d00ce200425b82511a22370c033806d08da060402e87a70c25017605f806d00ce0174011857b0ab215d464c8d97044637146de82651b160ffc27b829284a3040c3cb8593096e0b34671806d00d6207c128881909f6110c40d85750a2d0946081859310021e5c25b82cd101a0e44128818100d2019c6998cfb018e0b125cac265185d207e3cb859302062004166880d04a2184a406c49b017a01a40338025004217f41ed8c672246110c35088149003019c01080150b7204045ca42c5810e040c3cb8593059a110c40083fb19c6112c033805d177e34645e080ad1942184c40f82c50aea3752400c06708c236ec4068379100130be1358d84903301a40338d29076234ca128c06900ce20641288d329033019c1d88d0f0f4f32c46548c6c84a3110c05f806700461e9c1288d1919f632ec6628d9d044630ba128c015004609440eb47a78886183c0338d191ada13bc66287a7039a2062671c5930f2e01b403580671af235dc1d88d809963008400a80fa995311846544ca180420054218849701f9164e2c983bf194232c2670c237013d164e0368797194201a42c94cdf8aae301a66dc7470bcd32861dc83b30f2e01a479b811f1f651e5e08182cd00d2009400a8ca1071210cc3cb83b91cca047c74b479780ce009400a8389086601a467e8d190886118440f85310f2d062e03480670302062c68e4cd98cea0cf2650c103194201b4033806919a3344472e811f1d1d0ebe33882bc820733440128021002a125c24a8389075e040c66c43af80420054081806d00ce0ebc68883bd1dad0ebe1db83af1a1d336603680671a2a3b7c1d98ed899af44442f143bb876a0eec6d94cd59a2a0ed468c4cd387720edc7764cd1859a333e24d84b89997332c84683c1211d332e1de83bf212d32de1d983b9076e42421d2c1ad0d990b361d282cd196e0edc1dc80691f8a331e08f8f48998b008400a830b01f5330e2a981cd057a33065ef84e0996f0e94166806d00d232dc79d811f1f6d32fe13591da9977092434d4cb7859a0f04658c06d00d23eec08f8f3e87331d7c91642cd874a01a403382cd1a4a369c0908d4c859b0b341d28cb700da01a4033839919620ed469581211aa532c61cc806900ce34cc0908d5a985f364411787a68f07370c1d78dba873301b40338dbf073236dc1d88dd08733019c65f84b317720e4467c8025002a0e2c6e88cbf0966330430780671aae01ac6be8bb900da36fc05e84fb073243441858c2f1a8205543c18c4b09fe176c17e439980ce32fc2598cc10c1e355c5dc80bf073232c41538cba873301ac0338d7d00da36fc063808700d234bc0be80bf004609941028399045e088c6c7439980ba0e648a54cc180ce2ee40368dbf0c26374464d83b11b6d0e4600a8b930722461a622c1fd188932ee0368067197532fe05e91b6997b17f42584cb180da019c65890c5069232ee6ce8d97076a366a658c067196211a265cc025002a16e42db838c996f019c0368dc11b9e0ed46e943a5859a01b403383a5096a37046e983b1194236e25f5cbeb07d532c60358067004a319c040c08108e50e661cc87a6874b0e941d9806d00d212d479e811f1f710e961d282cc994310cc63643a58042005489a80690749164e6508f30874b12d479a811f1f610d7e6d583b11b410d762c282b8859b0b34033806d1a223b8477183c1096a3b7a166c2cd07720edc77684b51ddd0b360338d1700ce01a467e8d01024212d468a42c58a0209cc8e591c7074a003c1af835d235e0b3416285e10b261cfa31fc63f0bc132be35e8697042132b625f854b09b532ae26284e898cb31946c04ca986120c12653c4bd09b1146e35c82bc8a2f146c2d08516994b32947aa81571c3532960ac81531c15328e2c885850889328608f8fac8f3716dc3cd4c9f80da01a477f811b1d1d32762de861c9937009400a8557071531362eb8c4c993300941ef4335817e02f41a18334992f1d0464ac6b9056d324e6488d0119ca055467f4c91992233ac0ab8d36992305640a98ce8991f07342a984e0991b155c2734bfd8aa62ff2645c307054a0d4a638c06900ce31c2644c55b0c25321e07984248df70aac37d4c85887e)) (q (ReplayFast.packedGroup 6 0xea45c2c58317490b262db84c505912d062fb8b848acb15943388b41056d3fe67fc85250a4e24c240cc66f103118fe2c885850c7d3fe6578853112a53f6e2e185bf144d0b3e15585c3059d3f3e8658516948716f42e185bf14853f0e08882ec8acb1d2c2b24b418b1616141d449ed93da15342a789c093db27b42aa8b409f833f042a6854f137d3f064f58555167d391683a906b07ce39127dec44b08793e8e20085911f453ee62ab87249f6f168c21385ea9f63071c15b4bbf893e2efa7d7c525245a326c39f90ab1e87119c7a14fa7a19614627d1cd9d08753e660e291f29b9b101c6e64ce799ce1aa25c2c5f50bf22e127a0c1c717b1279e2fc8f4080d301a44f34f958d721c02383c4450d231a443834c9f993e15fc2c58bec9f2348b464ad0b30e82163c64a4f8b8b0a31fa671cce30bcd3e1e0778dce9ef3154c7bc4f8184f215f27bcc1cd0e9d3dde2ed84cd0b653dd60e681cb11e13dc6295891e96d716f45b54f6f839a23a25b5c5c116d53da685885e09ecb015c1c547a38a4a1e8c59c4bc18aae2f0264fc3a90c4e161464f4f019e0227fa7b1cbe1057931160678c448b27176c2c94f6180b2015421d46fb86221bea51ec54b147a304a394cb390e523d0a7acc65913b93d5e2a9862a91bf07340e588de9eab120c2448b309ea3433c6094f4d8ce242827a3c68d0da13d162df83a89e87157c2e2861c9e8310145d24f3f855618e48864f3d839242ca79bc54b18753cd60798d369e5b071c4a84bbb9776109278fc2ab04e60ada78ec1cb11e53c661cd852508a617943a386630a053316261855f19893c1e0e588e49e032f7c15e4ef38bb60bca767c1cd192f325c8524ecb97763072760c2bd057216442c2842309aa178a75fc5d10a8130ae2ae8c2a97832f041ef4ebb8a8215742a14e278b7e389a75ac05101453a8e0e68bd985560ada1b7c36f17b10ebe1d786029d17073415e4e858a963a125e0c031003a2f0259cc4c30abe150a3a7c74f0c0527864f085530aa226f24f0c9e10aaa2ce2742c54f0a9a26ea634c22304ee31a25e0c37106c62f02739c0f51a6d1cbe155872e9cbf0a342be4e4b97be0aea69bcbbd1a6d2cee2a6854b1675390688785e09ab335641ef4e3b86c60f7a718c1cb1065389e28f85e29c3b1afc338866f0c0616242114e178bb214f2390c7210845384e1bf85511749383e0e585f7097e152c705d0cf09b5325e1558c969c0f17dc25f854b185537f6298852512dd373e67185e49b9b127c23a46218b8e127c3104dc9834236e26e3c3070e491b4e22586d28ff300543fc4db9862217326d9c19106653686017801d0201367607482b89b330aac15d4d8f81e60ae26c6d26b0bc936060799232874f152c1d34d778b920c4430f4d698cde1c6a6acc37106c6139a0e1c1c3036a13a2650cca10ec9353e227845915f905260c780df029134de2f28d0f8e82310e35c86f51885326e2fa8c9a8f4716f43d1872a86bb18ac313874121ea0d742f14ce9898a33a239ec73d084533a62e9851299cf43d415e4ce38a361d02374c4030dd1338600e81dc99971654309475f8ebe1792662c39b0a051ba607a86e899770e6c76f463f8c7e1072374c5c10dd132e633882b8996f19c45ed45cd8b9a4292658c1d509d932a67608ecf0c363b2a650c7432459327e87a82b8993718ac3a0922c993317d431587411811320e2128c71976e0af2634c2830af9315e2e8853c8a8f17dc2a5854698871c8420f4547897e151a61dc5f50b7a0ea261bd2470bcd30d62e083a88007099c001465d891a1972175c3f505d51cd60c2873480d3147c0344c3398ae30da602c37b180930c6136831c9003152c4004c27808233821afc06306bd309665b8cca830f061c6194ad984da48da363c0cf0d8d1b0613786c08d6b019435a49ff8a9627fa42bc0df188520360668ad88d330c4434c446f818a11ba403c0890bfa023461a90df1862022c613926d184a215c61d85a70b3e201a05ec5fd029a00bc0a59163032201fa033c0bd00ce01b423685fd0bf6203425884f281cf064c0734c4ba3ee0f7c2048363087530fe01883de900f140428e87d4900b073411d47a38e86178a352c1b303e511de2ab88050ab21524043808b0f460734403823b0d4a11da60ec0f3178530562e085e0977f171c30e4b9f8b4617aa5cdc40910592e3e191813893bb148c0e485531065228e13c81f8908b00b400c81dc903706cc0fb48198e9230523d3c4830f4d204683b907f0a7e40e2400c37f13fd1e9e245848911451e5e4008b9f1eb11e3624a84368ef3172c2e085c7171d1db62ed84c50a251d361bf837d125d079e0d4827103cd1c0e247840908f51a160c981048b2716cc11a8569899a00ca0ddc1bb0ad10cd664182030e050b8e199874d06590b3606f915884e709cc0e381cb10b109ce41a81cd108907462ac82a68317125c3c640bf8aa21362034c5bf097a30742f1405d8a0230fa00ac06900ba005416680bf076e0ee47a440bf80d2019c69783b51a65017600a82cd00ba02fc1dc8069024a3c1205fc06900ce00541ed82cd173607446178bbf017e339c0348067002a0f6c5cd82cd03a230bc25a8d310316347402e80bd004200fc0638d33076234a4139822b06160b8c3bc81470c96109c68d821b154a277417fc4711a5909ce033801500d201ac69082cd09f6) (q (ReplayFast.packedGroup 6 0x44ee2db83090c26169c033913b09d945b60da8226a2770c240b9817722361a6a833c5af036e419a882c19122410d9e01683669e072da48828b7686c70164273406780ce05cc0bb8091223603748ec805700fe0d8c0194a95952e157c54a4d57a2c6131c1b184ec8f671ecc7498d15023e3982697c2a504bd1ece0f68d2f024a3c0a0f6c1190236355a055c30119150116055830922ce155c2db80450932184c2d385fd03da32ac276805323ee01fc8b683e306120d1c234826304ae485c86087b283db02ac022913b22de459c05585b70aae0c2424c861307c249cc1f585a70b3e16a419c8151068e466423483e510b647d40d6918302c6197c18091ef057e0c7c90b81a50cfe483c96081eca307155c21d83831f4e45ee88c857ca2df01448b6cc8b230d44ee2db8557061212643098beb8bfa1d868fb807e808b155c022902900a61abe1c484c709d10d7e12b85ef069d098e8aa8bea808b02ac18491670aae16dc02884971ec6098c1188cdf008a0c044fe802d03ae0a94234834f242e0c7c2b942638ec205aa022d27300a20c2419c85570b6e184c2fe846b04620fac1ec80452276075c11582a523ee11a403f847304c646641ac83e502e247d48b4829b01a20d7c357513b861205c488dc031005a45a4633cc6700fd0b0e17982c305dd431e2d486129f53461c02884ee8c3b1d4485591450c3936be89d8ba4998f09b48634c5d850a07d2055c0ab18ba155c8b7805103ae132427347239f8a331c6e846c18b921c8a27ccdaf1f52047c797421d9696153c64d40ab98ba337c8b385570b6e08ac185916d092e3d8c2d385fd09da458c123824b223611cc03f83eb08d213e419780ab04c60b0429f82bf07ca11b40d686c123be08728bbc3b11b7d45ce182907aa2df31748144145892610440a28ff0843f2f6410f8722a2db155c2638c5d09cd45ae0a1847aa2cb23c4470515f8a4e26ba62ec053011e155c2db8c5d1956125c0b5830b03a6092c12987610afa019c1c1856f0066030c07b81408ec31d842db830b04a6439403f916921092e462d18fa6970f176c81185b2948b44a452a4083948a2e445a18b8707a2020a8aec5310a4e298a58acb150a4e24ea8a9c0d30e69364e8a988f4989f364c6b18c4f1f99456e204910ea29b0bcc4f4c0e30b6525b64ab802512d923c6478853113d1317662e816a93d3149447648f193d214a44785143a28631b2811c2b12045446e88d8612a287264c2af89949b27450c6c94c5d9c763172811c2b30065317662e824b0616155c2db914c9b6341546d882032045455e4b089330a4a25728a9c3111211453e14381f4a29b3d8c2be911ba23601fa82cc5bd20b1452e06085728c3b18742e28aa698db16f463651499ec6451e182823098bb014c62e4141828205c2606cc0d14e94516555855f154d450e10481fd1ae5317618585570b6e13a42d384c718b945066d590510406407289fcfa51b56047c795513d8932428c01980f7086d44ee5428a7706f2299a89bc5b105dd27de18889f6a26b35dc5004d93a00a313c6c95133856a08d2897c057020144a61888a00a23b293c2428a48a22f125c392511385660bba7fbcff7200a081c6c9510f892611e2501cbd91405339e6738d768bbb17742d94621890a1882871c5c112c53f0e1828fc296eb16fc5ba4ff7840a083c6b94bf1889e2fc27b1c4970c2532866508c9c9357273c22a89aa9a9f103c1ef4aff839a3d8a57acaf508b6114457f4b4d88ae117c4d444df8b86137a4e1c9c308b2113c4d449c39386114c4d34b4b9a9e2bcc2298b4a958f2ac42298ac695eb2d3422a8af48d23173c20383d1090a127c871869108e9302e25f8c0a9f2307347c84ff187be11fa7eccfd91fee14fc7f8510d897e150a882c3d1165d438e24f90e2a203120c2448b34a1f7122461d50f1890a0ea25b0c5f50bee2d82876c3110679438e20390f0a19b03a486650db85f614ea783c1cd1e0d2ff61bd852f17f9435e30b8540a1ab126421b50cd812e05da725c1cd1c9627fa863c0d324ed3e2e87983529e7b3e2c26d4569899615a266dc4bf0a963cf23afc5bd0ebd1b4e66d84da89bf07342a9870f080207342e182ab056e1af433886590e96137c36985e498ff31fc4ff50a78d1a43d415e82b701d2163c853843a8943152c2504f3d8a5a3cf285fc2850a2d42de2a9854b13d542c62b68c170e2215f2340c6810c95336e32c8cda9e7f170c79f4bd58aa6152c4e544a18bc242c45ea43ef89420fba7cac2b91f2a111a387c2ab0e1d37361e88dcca16b0a9c2be4d8f8556363a78ec1cd1e393dbe0e58f6ea14f0dcc26f50a18d32339e8668bd88a8b12fc2a2423b839a339c11d4f518bee3d425e9c59117a518e67d18638a13b073484bcc7f17a942462fc85f716f51c26384854290671484419508f97be137a846c3d107dd422608489d093c33a144f050878fd60b02842c171210705cc840c04f020141d61438004a0cf139c02c81d6a0b31794856861ea0a7157424d8ebe9f5f038c94047a39f5e1e8a826c5f90bee2cd2824c5911f61411e02c9045a2520e22765c0f31d9541062fa85f7172111361bc844c9d77126c75d503f850e07ca79ac45d1e6915de2e08576a077155c6555035838a13aa817c3732053155c2775021a04215542a689caa0432c8c2a789b6a017006c0188388a007) (ReplayFast.packedGroup 6 0x251404c88ec9ca7394c08f8cfe9c07022c0448e02852f06ac1168296a2cb00bc1c55133806200bc899515d971e1dba8adc55b09cd1b360fc80c124090046024810080170da4160400980120e8400580110d99455e1068d04821f15640875149891e12ac23d4c6381e6318a79ec15902aa3b243428f6a992b32542c08f3c992b32542f1514781ea122c69b4299819a0a6403d51438ada144a0efc05903bd44d6262903b19be44ac894c0591f4e07bc0eb511d894606c2886c32106a143ee2468c9aa1e30c1c9644ff1891a30da2e4c44f1fe21a9a10fc5c9043d437e28084f720e12cfe5c58551167d01c602f8070987f0a0c61f82288f1f024c04782550f1d034e069817b02753966092811f1cb1434e08f8f109e5315648694da9839631fa635cf2918d636a2837c0f517b5419e24c90eea0c7122c2125047823604646ad48c9919201ea5d3cba70bc140c62ac82a50af93fc63a086f521cd094612884ec9fbb070411440b1835202c40f34c31830a30c271bc54b221915162a585449b5f17ec3cd4c138a96304a613c0c9184d074e2ad81d298f317d48ca4c6fa1be01fa606c4850c4d03f602b90e501f92f4e2e885410512315a5bad0e5225d2b1e25c8495092e03fa561c557216206fa226c48908992afe02b8388957303bc5f64ab7864e0c940614ab39d92369c08d8f269553097c12e829f04512a56029805702d92a066128db722ee37421c1c4c70706139a501c0c900051abe35784ee93cf120c4f349cd956e157c55c4999824a0464691492d8b5e168417847f588ae117c3fa450f8a1e16ca478c30903c51de60cc83328c7f176c28c43ed8812103489043eba2c601fa0e9c4c903a613a21c8d26d008a14520e1c1c3045101162b7822880470fac1828023061601142ab85b7092e0fb40ea90bd0721106e0bb817301ba27f2159c2b322410fb62ab808307ab132489d42a18ef22dd2041c25d04be0a84114402387da337c31f83830aae32ac02c81c5098a008c225849707d616dc1b381d7036638ec1ea8fa70b46176c3c682fd065e03a40b29203250211fc25c849b09623f3c8aa855d227e3fdc4788083083624b2478c51b0ec6327430e463fa2de0fb62db855707d6125c011844b13320f541f68bc1155e265c478863e93330fb457a802291e3102439d816508fd1f962428ae887db008c1f6861d88be29a21f6c0230896125c1f585570b6e18741ea83ed08121cec3f2816507063fc21f6c4970046112c1f6915d0972126c6508c0d231e326c2428a9487ab3d8c1ea85a910591ca62938ab68c3b008c22584971696270c2a78729199e1872394cff9089e11648ab86878a4e2bea30ecc9b1942157c60684891501164e563844f08b22aca20dc32f2252367c0958f9a87ab449c8a340238aae0f546558cdf00b213142db849707d601145e0904703ae0e0c0d9841b1f4e168c2ed82fd004611fc0b28889217a119e6378d4d18f2342a011c3eb07aa131466f85571956411c1c1805903ae06cc2db836720ce008c0148045092e106c3048fa70bb616ec5e0916d038a3f3c2ae857908ce2abc2f287410d72280a233d12716820bf419785931f82265c52a8fdd153244d489484b50ec6417c83184670c55164e82c8c6d093612e421384330b260c140b68889227e3fdc6c9441b80ce3d8a1eac3d5155e26648c883d513da4654557841b178223c424b8686878b01e41e2441b94f22aa454d85bf21e10f565e088f107aa125c022841b1f82265c31f840922b611fc24d83ab02ca10ec89385f50c3a2aac53b8aa714ce246c547872900f20e6c1f48cf48c7f2a6453b84852061106e1f58bc111e20f5424b841b0c7e1a1e204915b08fe059425a873a8c7f18fc353874b0cea1d1c34b85bd22ca45741489185038e36bc6e7463f9586447461d441ba286126c8ad83ed932a263c4c48993130e15343d143d587d618fc1f683d513990fb655f8bd30d4e1d0434385bd231e30ec8c681c70522373c11e841b07da29aa5e9cac3232e30ea31fc63f132e0f562fa8bd2851f11a414783d4957f262c4c48379130d23c62db8557092e0fac55f89a3229118fe2ab83eb178218fc7fc88f106ca4574887849b18da463c87d8c0c8c7f18fc2de85f5132a262c4c4898d0a9a2fc255fc5570b6e3d8c2d38e3709d918fe55f863f231a071c8cd4e37a0de38dc7b1519194f22a1c48e8555091246424e6c9cd137e0de44d9519ba45a1d2c33a87470d2e16f46e7918d20d70a448c28daf824a084a5e9ca8514ee246c2aa8489038e189c5e98dae8c7f32642aa86a70e821ae4535906b0c7e0ada55fcabf232f292c2448a48957f1a9c3a086b91932155455f89210c7e3ec28cac5f7155946460e38564a31f15542a78a74a06317d45558a7715320f44818515da2ba459648c89171216244c2a787a2a0df267403f8612958715542a78ac2a0d7071c48650319556153c3a8865716722a9a7eed037209e08bc7214e3da0b641ac30d906e9c6f449c13148f191e2457c8b24e299c5240c471e82331fd138a6714822d046e38da714ce29045e3f72131c46900fe098c1f1518d921a1224487518b81760a9a8c4c3df098e1d724bbc5310a4a25da8c1c277044945be2ab8cdf208e32aa8aac0c1054d44ee2ab84e887d701142ab85b70612125c7b1817302ee44ec8ec92c8851f4554147822f07d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8e03080651a551b767c28f13023e35b2359c5bd0aa63e42342c5b90bfa1244309467f9d7e1c4487f467d8c1a184412d467b808e461a329c051230d19464c881cb11b9193602b843482b3439c20190f68277101c3be410582b2041409d4633846e032486c4631893210ea0acc159027512a60ac81531c01129e82e84fb202112962d19136881b031403d43e9850608a21dbcab70a7902fe1bd80be85ff11842f542e1853640ac8498501213d0a6e14d902509ea40b214dc4fb09ee425210bc21702ae054c70c42179c1205647a941a5834a37a20b7c16f1bbd077e6f68e7b02aa3a4a0d2ce8f02aa39da0b7ce6b02aa3a0a09dce1502a63812082c1571e9d040e0ac81571eb5039e0e581c7130102f602082370206309a05bcbf5018502ce1018e32807f0ce424a85b9018e449c05e803f0866039c629815b020a0c24309813b02de077c1a38217016e08dc32886530c6218ec0d280b30535077e893803f0866039c24a810518a616e4184815b17ce0d3a09dc0570ab2139418d81de820b449c01f843301ce314c24a80bd067216e409d822b21a2156c08286ab02dd090e0d286310d65041606380410136194431881a502f205ec0828b968277449c01f843301ce090c09d816e82b7056c63d42438486039c24a803f086612e405e91270b720ce402082e10466314c02b8be701f600b452b815b1b0d0b8606387690ed6026c38886510c6206940bf817d1a4e04ac797424381ce00fc21980bd224e0ce410b82e1027605bc1218209041634ca09dc13b007d0b860639127007e10cc0738057017a0ce40be81a50cfa193405b875702dd085e10b812b023e3c8210bc2171a4505be0b7812b21a5090e06380b70dc6194405986310349085e0908d9a82df35ac0908d1e82b704ac08f8f268277015c3ab40eb83f207d417081bc81cf125401f8433250612e2069c30902e500fe893849501ce049c01f83b7097100fe25a842701ce031c89380bd012e23c419c81190276021c24a85b924be00fc69883db1a56119c0c0806507f6069433e867b23021a0c0698d1b1c7603ac693826717ce2662075c191015d034e698813501a62a9417f403fa4be109c07380c7017a0ce442b8aa5007e05ec0d2867d230205ba01fc0c7224e215c073813b007e02f404383391a8634f469f818100ca0d6c0d2867f0cfa19ec3268b810136098411580eb0026069c10b82231a7104ee09280e7817a025c4788871018e449c04b88f1017a0ce41b9813b10ae039c2258461096a056c31981a5048619fc33d8cfd1a2e471c38583fb088612a446084a50b7a11942f283dd0e8e344c32d86b50a4a0f1a121c15b0772215c736415b90ae497c36e413ba4be031c893809711e202f419c849502b605ec0d2867d0cf61934385813b1a2200dc04e809b0aaa0fa425c87031dc2112c23083dd1dba0fdc12143e9896a04ac76f43b7876e1eca09dc339018e02f4893815b02f6069433e9181081a04ea1dac12119f904ee1da80d5027611941ee83e9096a334c66a43b5876a33f2206c339018e02f4893815b02f6069433e9181076e1c0c1ee813d07d30fa41dc8d1708e2344a1f4ceef08e23ba21dbc495096a065c21b840d0221090e23883e9119630ec253415ba4be39ba05ec24302b602f492f815502b20edc5d04633830205f473143b782b2215c92f811f1cba0ed61dc8e64848702f4893824302a205540ac849519fe039c25a8151032238ec05740e7892a039a05ec49502b6449c0a88155048610cc25c8685017a0d0c92f8d3b02aa394c1db8f66817b125421984b902a21a142dc912702aa02f412183b506a6197c5cb43b5868a1cb2121c15b224e12541218633086612e40a886850866055492f83b51ecd39be67f8ba19cee0ee473f40e78972039c21b46338486449c0aa81591ce1090e893815102aa02f424a85b917ce125477884b90b72449c0ad843324be090c42b815102b20ce41a78307174218cc36ed1771a2118ce0bf80c7010e01947378cfd1a2e34241fd82670d0618cc35681bb0dba341a737c3b91cdb047c7324ba19a1a3b441dc8ed48c6701940bf81b10c66047c68b8d0508860b1c25291af08ca49ba121c15102aa02f40ac80c7012e021c73e8cff174239dc0c083fb00be01e412186830d5a2f9c3638e6e8487099c138826d1cde39ac73682430ea53bc60ad815902aa05448938495096a3bc421b925f01ce39dc67f83b71cf53bc60a8868502a216e424a815b224e055405e8be7069e015c183860f096a3bd407d836709d23bc426290c09de3036c7784ef580ae35061c5802f01f50ed66a083b7076a35126a0cd4107723dea778cef1023e04846a04ef19a363bd41db8ef097cf0d2439640bd817a0b2a0adc49502b610cc25c805702a2449c342815502a203ec06d8b9797ce2e5a729c1511e792f9e09581211a352e5e6a0811f1de9056e0ac9127092a16e41ec815b21a2296404c898682b746443c684b50896449c729854902b2056c0aa8b970ab230ec5f38c0f232f0ea48cac5c30b8228328c8d12702b205540a88495084e12e40738cff025639ea729c15902aa054489384952322118488484b9086e39640738e52a32315644d9809915cd45de08f8e5c97cf26d404c8ae897c700648b24b97972e2f9c08f885717c539c623388571ce139660cb9204933339644cc8d08a2db) (ReplayFast.packedGroup 6 0x4ac72a47a58f4a08cc1168dfa8f4b37dc1178f0a8f4303bc07988528f2f124c8b54793880e08623c4c5f9152d1e162278af88f031e047fa901d03fe36aa3c0c781040e08046b147819f9a08346b9477f81e622c2059c0b30efe33cc1028cee8eff081c1078e2c816738fc0598cfa8ef73fdc8a04777986631646ad476ba402061a3b3c7671efa081c6a34767841a08046a4411798a2045c68c82031d5d03960728146822f045c1028d04830f1dac3b381870f691dd618889f28ee70bec2f847678ed6082c10682011ae11c662a88adc8e1f15444d247098aa218aa31ec30901fd0e3600d8031071918de245848d164107ee262856d0bae07ec289462d897e170c38745658b822fc229cc5ad0b46450a20fc403089e107a0efc79703bd0f36401877f090a1dda12ec25d09162fca12ecbcd0ef5000e1e68003011e02442b2862d0fee09740b685390ee918b624287f08acb0f3400185310aca09743e184850f9d1596047809102da1d9c29cc08f012205b42ef8803176a2f3c3fa846303bd0f3600b8027079a054407d853901de42f400180b90222119c64f80030bbe0a6c5d683048a731fd400143cd80061fd41e68bb50006023c04885390c5a05b43bf87890eee17e42a685651e8a071481d87848c5b000c013801701d203ec648862c8a73023c048853902da324407480030c5b0a6c64f453980061e042968766879b000c0478027002e0244080816d179e0f343bd845d1a6d0f3600b8027020218f4047809102da2f3c0018ba9079a1c2431b87190bee14e4315862d0c4e1d0433790f51d821f1a384c091011e005c013810102da2f3c0ef80030bbe118a31ec63d0006005c0138101011e02440b68bcf0e321c2422e877a8e3311744094709879a2ea42ab85f70a7218b435d86270cde164487a82bd038a13bc1b984230f8d0f3604a808f01220f3473c463d811e024400b8027020205b45e780030c7a204c3ff854d193d18f669b80028c6f1174407442f892e34e21adc08f01261c6214dc8090f4909765da8027002e040210cc3d10a9a1c2423a41fba4be337a0e8c02b004e104a08bc207041e3aa2001c0030056432a05bc5a50b5e144a05ac0370a661034042c6370c91007e7cd811f1e45000e00180070176023c00b809300521f8c0fd801f0baa1e4c10680b7010a2f940e8872504ba17ac0ee80b5188e317a05ac7cd0896120405d802903ea337c1b9842f179e320c3e340858f26007c0fd80bb054e0834107805f012a023c0428017012600a404881d7016a3f847f38f5d1fca38947eb81f505be0b6c1fa835b077203142788f0b1fc60e840c1826d0c7902de3c9801f0baa07ec05b853a81ab03bc5eb8e68816f08341078027002e02dc18587b901f61dcc0d080ef1d0e092474040b7841a083c02f80bb012a023c0428017012600a404882a703ae02d47ae8fe51c4a3f5c7f382df05b60fd41ad80c5006e3c2c7f187df030603543d0826d043245d200fc01f03f60bea05ac0bb002e00a415381d7030d007e00f80b9017602dc04a802701222fe45fb853b1052045c25885730f26081c80d8f17202e3d7c80a901f09ea02d20fdd10b17fd061e103820f041a3f2a001c18703f6000c3f18557004e005c88585d50fa617ac14d808f004e005c014809102da324434d8101086613ba3b7c4fb1b890a6e07d876f0f0a1fa4077829a8edf005c01380fb005202ec0fa8c5b0edd324618587cc98bf1f5c3c985290f7d316e04780911922317c0d24bb382ae3842001c18703f61db4262863f000603262bc876c80071f4c2ed80bb0172023c01380930122155c66f903b0ada2ecc5d6825b0666182418587e30a764b2c16b80c905923edc5e78d0d1a1233946838d01000633fa0fdc18703f602ec05c801f016e311c2e987e28537068468041fb97fe061c3e980bb0fc6436c2e8829b0ae607ec6a141a5994a06925d8ccf1176233b41168cf2976308bc1198d608c47155c2be41fb817615cc01481fb1b0e13ec311476f8ece1e142948774865b02ec05c876f065920a604a80910b462036247847e8fa7005c85e47b598b63572311c0bb0ae602ec01481fb012a35ec04987b51b0613d4414429b817600a40fd80b9004e0a6c2e8882b022e208427d84f51a42360c22186231afd0a6e05d80b9066e1f7c5d880bb005207ec049857305361ed427d87d68f6b35bc29f8d82853702ec01481fb012a36b46968d7b05360b1c3da46b587a2202a05ac0d50169061e3e987930a5e1efa001c18502aa000a05ac6b5016a061a064c08f0192203467940c98192031c6a54cf199e2357c11b8d849b0f371427b8d789a87024c6c580951b7a371429f883119d220a2657ccaf057534fe2ac8724997317dc2a6848d0c5528f66098a3d0e3a161465c4d3d9ed2304a69dc601154b14b45524d398bf6184a658c55b070a32c2076c2af01da0ae2698c551192934ae2a88b1a9a4f170c8f88bd89a37137466ac58f056d334e2a98b9698f7152c7a848b581e622d2632c56f0af9309e2ab867f0af91fbe2dc830b0fdd2fd6195811097430bbc1798195229a04425cbc1cd192905661c981588637006c18d4b81809e00cc07b80a2954b072c64a4a57838a42ca3bec55b09d11dae3b58c651ad91dae3b5820303fe3faa3b5cfd50412403a371c05f0dc51da615682b88e171824302825704c5)) (q (ReplayFast.packedGroup 6 0x3cc07788b6903715443e146cf8d9e14b42988ab48d9f3dc4494428b90360a2a34ec33f0d9e1b4435c87430d3922d607788b4989b3a5c680820f1d0d30ce74b90471e0930b62d7804a97eb451c4394bf381de03cc43a427184e209b48004bb7985a11e215dcbb705751f1e3e38aa2946b16942ce85ab0b623f721c8c5af0b4a16ac2d881c107211a0e341847e8e0f170c2de8a348277101c24f8707090a04ea5c8c5ad17212f265e481be940706145014887892a221a5b5c59916d50a3e8bf828e821f0a94087440d806e1032150c5df05412f1e2ac8bc68d1f12443474bf1810e380a5f7c18f22a12f962fe8c6e95530c1c5544bd78a96425a5e7c5c11e312e462078b9080cf18240334bcd8a9e4272402c553100908ee2a9823a9793313485842eb819a0baa0f6c11d03d90a862de82a0978f0c1c6974af58fe62bd25d6c2b11eed2ea62958dfc86d70d841b5843a974f01548834b9981f603fc02b8b9a8ad70d14309418d831a186c2b54b6b8b4216bc2d3908696cf03e407b856883f30a140fc480f897a147c227880e8fdf15643f74ab3861e2f12522c57d2456497c28b49e98ada2e3a4e0c559054a143469749858ba633a46238cab050e1a92407c80f21cd22c64ee8f472309221e230843690cf0c244338260905f125c25c48298b6e322240bd21f0ac520562ac90d09027148425e8551219e02fa407cd6909b11ba624586e8901316e4417480381ea418a00fc01f1b3d18ce0fe86328fff026424690af04791ff62ec82ef17ea0bca266c4cd04510ad607082b48ff30fa412a47f388be1fc622b845d15d51e9621990e0846f08dc3d28df88fdb079408482d28e67015c39947eb8baa0bfa025c2f105e60a1402547e99f123c5c08f8d728fbf11842f842118d2a08423e1c1cb026318a430186590ce204c23bfc553039a1c5435c813199aa136a030c06100be04c238fd0f300d914360ec81dd0ab249ea199c3330e3e14323a6c4030b822e9a38fc62503320a2438f910b066d1c7e312830f093600543fc87fd0ebe115c3f9450d851206642864717823e048467c43338c4a066414486d50f620cca364c0ef01e6221a349c51f0b7e47ca341c147029a064c23c463b8c761a0c4a14237812e1e9478482371e351a2e3f590ca8d072e6431d8379126918ee3a68b988bdb03bc3bf450f8e2e14f21ebc3f707ad142e0b9804f02e112b6313858709b1038e18380e2882738841f38fb287fb24ec2968b0e87df12b43cb433b83960cec15e437186e2458a1d6c5510a962cd21d2c37f1b510a9e5b585c10b7e20545b28817054e2b0c5b142a78b820a9c552854b16cd0e8e0d0871e86772f7c26e42a78b822562141c02f003a03ea13ec0f301de22b202ec05d1c7e38ac1168e3884ef2acc13b8e5b0252349213bc123023a342a130c309069909661848146846b12142a683d107de04ea0adc15b0f85088620485bd0e7610ec22583731a7907a61558ab8837b156c27641ada30e05b209bc2ab18c61d0485440e38ab21a1206fc5af0b420bba03ad0ef054d01b6184834e80bb017481982331fd5017611b822f1fbd00868c3801d07bd0026010800902221a4a025c1bd03e9008600c841300da00bc02e86830042012c6f982871bbe01d41418de1003209f46f180df0bda0afc28540df8406104a03ac021009637cc1438ddf00c6037c6ec827d1bc61f7c1d1808904c20344017868b241e46043f691ca80bb00840258df3050e377c1418de1035a09f46f187df0512379c06f8dd901c603841308bc9178e13c41d68de91be208141d2813703d1012e010804b1bc609dc13c8de11bbe0884345805d09e232fc19d825919c90176110868b0042012c6f182791bbe018c06f8dd904ee37840d683a3011209842879271046a37a402e833b00ea339211ac02f0581088606f8dd90042012c6f182771bc209e46ef81ad07460984068802f23ba4604110813f0a7e1b22025c04b1bbe379416f850a80971fc4017804b07fa08d2025c0630fbe0e8c01080df1bb2022413092270c7645843f482811bc206b402e804b1bd10e8e06f83a31bb1012e004804b1be10e960c2826101a200bc1d287ed827e0fd4364c46522c637aa341c2c11bd1143e1fe83f90d05142e004920484c30984010c021004e002406142c78a16143a12cc2071be10026004920119c908d68658de8801337c400480cb1bb5002612c82351bbe081c0bc82c71bd213ec1dc800904e21ffc6f342c7846a377c103825902f22f245e384fd1bd602343ff8de7058e375c865802f0fda3792163c271058e209436447ff832a01b212cc7ff1bde0fec1fb82588fff065c036c06d1bad08d634980c1046a3792349cdd7240201b46724647892a10ea11ac2df046909663ff8de880db047c6ed404b80da000c061898504c20a1413d8de11bbe378c0d6825903d21a4c323804b0a7e1ffe27e8dea882742f4672423583e600b4940406b80d60ba42d9823501c6428c2094259800613dc12c8df28fef03844f446839bd6002c6f4417f82fe099c34146a3811609b48e5426f84de1a8a1d2c08b07491fc61028df08fd3379c3638dda8fbf033c6ed43a382f6376a19dcdf10402268c6ee424387460cec0bf82428f1317dc3c447d38aa615444e047cf820a2fba3e3ca51062227ea3e1cfa11a9a048c77d47b9948a2aba3dac1230252) (ReplayFast.packedGroup 6 0x283c2fe84090d1e1a1439683ef09fa2f4485f90f893532bf4579823714c226a418790f1130e242c29686b29353296c584889913512c2624b83090d4e1d0434486f514b215441bf848907e643342124afd93e62bec5238561214a1cfc3618a5d02121b0257dc23714d12be64c38cdb12152bce11b8b0f15ee2bcc2a88ae895e72c04119856515d12bae07a8cd690cf1ec4433882e9353112c53483999afe0e623bacdd911211c3e3ba8a4688eb33a41ef41c18382089a11bc475046e1a4e2e882fe846f08dc533462d8ab22022232c32321e108de23a85b9046e12547948a61130e07342328a5f0956305c6078a6313e60aac349446588ea1efc2dc8237092a3ca453084650c5a303c5c784af0c2d18b61198a5d130e297c53289f3080e0734316451f8b72419a26fcaeb15e62b8218bc527161108de11b8317091a296218bca6714c208dc5238aeb0466068431583170e820c3c8548e27037e2bea11bc23709be226c6fc889489bf299c28f8a6108ea16e42fd818b090208cc387845713522bf425f84de8e1f147c15f8a6108ea16e42fd818b1bbd147e53089f314ce11d42dc85fb0316261c28f856188ae297228fc4750c021efc52e8b97039a166c2e0851f1b9e12ac53180e91792183c6ee42378466158415f8237113622544499195161908de23a85b90bf6062c11b8bb10e1e2be25d8c5b90bf6062c5d8845714cd2ec61198f791351158611985611136225444985c1161b115c1d48551111d158623a85b90bf6062c11b870f0ac1285e50b8457141915862b08a17141a115c58645618bb230d429e8561095e15c45d84c3586520cac5d8caf901861fd43fd423788ea16e42fd818b1bce26b411b855515c12c361199197142d2be61198a67186a297211bc233161a30d457c4123846e048c5d84df99a7620ea6fbc37301d23ef26f9c4951b1537c6438848714bd0cb6191832d156d37be88291211bdb12bc29e4deba242034a6eec4af1bb90c962578325018537a61b98c309bcf2c3422b8af89bcb0dcc7d18f3e9bc7115c56e4de1839a23826b7c5cf1add377e4f98ecf130d14762d685b10a39377624c8ddd07da05c26eec4990876078c0b8805322ca44826edc4af174a0d3a6ecc89b089e224a6ebc82f095e030a6e2c5c12491103e2918e30802b00542074ba7802a2e9a5b3c01516cd219e00a88668ad300542b4471f802a1c7a5e8c01517a12e1e00a8b868d3f005434f43b7802a0eda561c015158519fe00a867e984f00546134b81802a2e0255bc015156d353e00a913c9a73005486b4c89802a408a615c0151f15190e00a86428c2f005430b46d5802a1b52388c0150e212e9600a90f2818700540614033802a00ca585c01521452c0e2ac8bc895e715345854aed98e230721a0c1a1068111f625591491a9e11f22cac0150612124c5e585951a7215ec55b90f895d715442a58ae495bf122c244888e8b3700542ec853d0656435a2cac015179612ac2cd859507de435a407c0af08f911d623a8a6114b2296c119855106fe122460d844b174a100c52e447588ea298452c8a5b09120dfc2a88a670956305c40748998a5a242a387c5530e1d1fc644c8e73162d19962278a0c88eb2964332847515da2bbc5798aeb19120f4424287f11d7d11d63328adf14be11d45324adf9606101456f8c17093642e45854adf960610142448b091616130c56f8c891d7d2b7e1e8854d046630aa332c66515b62b7c2418ae115ce2b942a58dd71b8a14b44974aeb880e2baa4f3c52d0a3e24da3f8c55d1c0d19965308a6714be296c1bf85510fe2279a23ac3d1090a0dfc2028c1b0896009437c86f30cca1c1471b905308e9375e2e08adc9b8b08cc6e28534901f298c4078a5c9b8b113c56e4dad86ca11e26d4c44f1601366e25585409b1712ac25c42338bee2992020c041046606ac04d925d15b11fde3fb81109b0f15445c447bb86120d4a00ac0150f75361618388289aff126c4174d7b88ba39ca6b8c4951a7135be08482ab1f2935a62f790f08e6f124439b4d6183fe3c526afc2ff08c2168c3c647678ece3e146ad81ff1f1d17360d085cc9abb0aac7654d4d82e22e4c0b64c0d8a9a49225c4c5f918192c4e219912e92eb08246be45ab8b5625d45c4852f162525d62948523161916ae49c89710a4225d228cc5af0b4a16ac2d8851920ea02da51ac2811469350e52c852b14e1068e0d18d8d019a04ca39ece1d0572162c2c8873c9a7b16b421a4ce78aba339a641c601190530c624c843c940713240d984e88f6f1edc71b48d982aa280a15dc80301ea0aea460c087011a3832450c8d91196127c46047078b821c1a362c08b010e023471a4411892a10f20c2c18518621b148c0813c881f1044207803282af055c39a4577913e22a445087a70aed14067e48fbb0a023e3a206c05103b90a6621980fe807301ec2068039001103960c880e4800309940668001053134de85290ad1aed34be93f82f699f31234244889099e741fc86f901c988306541a6915497df05b46208bee818b032c0628e1a99e316942d78514971742dc4f1854f171533a61418c4a99cb12ac60b4cbf8616220264fc521097a02fa648c5d9095614f2644c49b21711476345851c98df0c1474447758eea29a262fc8970a4e20ea62dc0ef10e11fe617a87f898b3023c12a427f83ea09fc13c825498a3))) (q (q (ReplayFast.packedGroup 6 0x10943a085e50d4e16144f686ba8e33215c38c47a58b7a373a212c6f50c561094810479383ea453c7c04779899207d406f42bb8ef216442028403057622e23bcd11508391d7e3538c3b0e82207c8104729909e155444743d38aae32341e984e88dc7036c07d80550a59186e373825a8b331ca448f4565861e0d1c9149058862b16bc18a452d800613bc27483850d3d132e6d38ec9024a3e82222c9a3224e13ba206c36702210c562d082f385e60c54178439d84f203aa19fc97716290c565018c5c862717dc2b241a38bb20cac6f6407188ae2a2a01dc1a121521d2c33a833f062a0c4c3a4866b0e7e1bfc3a086b908ae16fc0778ab901da04cc0d18dcf0ed2164401d88c900e20e7425184448637121425f8792862f123c3094035806a01d20edc031003a076a0bcc48d163d02de8b18031044501d65d489e717520c5c49a4035816e00d44f485db02f20c6c1fe9203070e186c06083210b7a03fc0368309092e368437185790af6319c29680750c7616645d78c490a2a047c2068c1082f3176c01a89e918f202dc00185b9092a0ff430d831b064205e41848b6700da15e43968be50a2505e64f085bd092a0a0c26583df08961aac57c84b90936432c289855d193a05e43b1431b8006030c5d2831b063e43e2371cda101fe124c0a281432105132e4f0828309961ac61ef86ab8812124431fc68301ba11fa18dc003174a319406140b7863600d44f480b707f914b62968531110a2bba30dc003206215bc061832121e102de2ef800308c61e1431a89e1016e0c2424b882f02e2126c0c9861b0ebd02de61d86410a6202da31ad0310aba21bc82c461b861e1c7a2b3c4851159103616f8c4086370c6c39b803513d20ff42de85f50b72176c24a843b087a16a42d685b10816112c3458fa70a2607bc2ba840d0a3e278426544cd860e270218dc03513d20ff42de85f50bb60c6c266849b096a103439d8af924be05ac28988f113c215742658c9d0ec618ac6f885310a56114c4ad44cd863600d44f483fd0b7a17d424a8e3b0d1e10340b589e111e2488c265440d854a40c41838559008a1032265c3a91be20bae2988ade851f020414742e98b722c2c5c342698652030a12ac60f0af907c6088846682f318ac22f8df0820b115c22f8a5c816f190429589430912254201aca150d9e177c24a86b108960c1401a856d07fa16f405b85b1055216bc5f680e90876449c92f863f05d2119a05bc56d07fa112c2ae9059061e176c17782f10ada0ff4225855d20b20c3c42b8c6d09361c0c35387410e2a1d0c2dc91f71a8601fc1638429016e062c08280ef03423a22082c877093e21e205bc9e11712263c4898a5f17fa2a4a01ac6b1096a2854358844b092a305c1fe86a70e821ae401a82a9016e432c6ce836a806b1ac42258c1707fa176c57081f10bbe285418285b900062af40bc920104621a2c28984cb099a0f7c01a830f0eb236cc37184670ebe41641ff86a70e9619d42ef83050d9e13c40018b670d561c9c19f833d17e20a340678269244e095431a85671fb2068413940358bb628542dc85df0d620c1424a8ae103e2305c55e920104621a2c28984cb07be112c1fe86a70e9619d400182f110ae04342b480350f4a014c54a8ca9020a20e4296887a806b00d42d686cf09e210ec71e804f05d6186c7228d4285d7367c82e905f05d60cf230dc61b1a8641e41f38e488d63285457c8afb0d6215b41fe46b1942a2be457d856f0aba177c358849b092a185464e87630d721de42d882a91b3a10da3bcc77915f216e42ed830505e2065c65e87f695f7176c28990cb08160d844164af9892a16b4265864d071620b2206c257081a096a3c2ca1315e614b43c24af39266113c4984ae18a2e33c428a85a70b321a2a50ac5df15ea118c50a4adf8a5624521fec3fd0a6214ac4b94adba40608c255ec0030185285e65c8b89115928561c385df060a41a431d852d0a622b845078aee8c9b193421b4a138a6214ac22c8950941f122479a49a9974e10ea44cc48f17221a0a44ac48b09062312083c10724c522166c08a9290cf17d42fb8b8c8e33036c0ef46658642030a320cadf19f22b6a2e6c2ab1f31098618082608ac3219c2e686410cca158438c8a6090df0c3c87847198e32038c6ef47199be23cdc53246658c82219c332877514c2296c2458a590aa2226464d466590ce27cc32088710d4e1d0435c906f14b519064f988670cc9173643385cd13e619944f985c3046e1c3c437844b0c811ac624a84b88c8312541198a6110e212e424d8a592206154424686408ccb08dc587889d0b8608cc5748551091a26a492445cd90ce17343328a0f046e1c3c44287850b26112c119871915b6154467c86b08e33112c119844f09161c6435847858f0a2bba442c44b0466224444a8885111e2b7c2a886b18c5642ec3588763051a126c6bb84b90aba18342be4a0f8b9a08dc6d48af68ccb17343328a0a8b9b219c4f982370e1e1734437ca471b9221c22e6c89d0b9a2af2130c309092e1eec1308c8b10de06443a2c74501a526a6296893a90cf2bf44d48afb1426283c225830110cd284e2e1830f21e2298457c8a64941f1a9c39f86c314ba0aac5e249a995fa26a411b8a19142228542de8a13061e285c5074a13a1e225ec66d88f6941f0c2424b85b9142a1d7c82c849b0aba157c5098a0d093e) (ReplayFast.packedGroup 6 0xffe2458489114906361ff818c8a4f2f544e3854f16b904360868a1b091a218a086c48b09122182064c10d091603220acc869091a287a000c1590002298c293890a8653123c19445198c36095a19fc48b01ea2eea175cdaf0045056600085310a4a245a000c5710ac2177c01a852d05fa13143be815903a6000c6588b0b0ab60e0c2dc89a3046200042eb85b321961462000c5710ac213143be81590ab6074c4d185df006a14b417e82eb0e1e0cbc6cf8231045613c4404833f049240443bd8001209514b629685708157177c05545718bbe000c2b08ac300460bac0ac85932076071466f8373006a2f042b88599089616246f885c98d561cea2ccc2eb0ac2000c561815919be40ec2ef80231782164c1c281d706ce06cc44c8df1187629a22b8c5df004615c22c9c593134a15344d845938a9e1554572458984661d3a2b8c23312f6217c32e8a088ac30bac01a8560884b22742468ae881cb12ac072853c85d714c40ac80350bbe000c2b8840d0ab212541758cdf2076074c14681c5161611141808c8b148a08c42ae8809084a10cc22f832f20c2364c2cc44258c2210dc22584248ae30bac66f83730bbe000c56180230a6231e42b8845311ce210432e893e8ae340ec0e28035192e23d2287c8c5090a229223ac48716610ff6204847508fd050e6f781430956143a1e9c0ff00110b3e0b588f082b3056401a8003158640ec0e282cf0b2615c41e98ab115ee282c49883fd0556182c37d43d38a620f4a2b8c0350b1215c435385310e821ae41fe459382b20b3c81d81c519be000c5618557006a172422c844f148a164c5068ce71601182e10286b70d8643a22e4c035059e056481d81c519be0dcc2ef80031586008c2ab8a450aba182c29882330c821fc4801854d15ba1724574460b806a109638385e50e7e42ac2128599992e241a2c4cc97145515c664b88fa8a73162420e44259b26187a167c52d059d0ff65ec8a0a87a7114c4a64361891e1a0a19fd22b18ca07ca167d16f02b30b3c0018bc90c1608dc509852b0a6200d41b089510b8606fc60b85d70ada2b84142849b0bf6256c31d8943000a12240ac8538859f1e1401a8707067e156421282cf161e284431a8ab50bca1d2c33a83d2859f0ff419f84250ae213c41b08531059d15c631a83fc8ac3177c2b0452d991600d4933433f806a109419f8a11135a24d40e38c96859f0b3c367433f806a1c1c19f4425806a177c2958560881b000c58143d39a6e157472f90ec8623170c15580f308ba2fb2167c6a70e7e42ac34c8d3707fe0c443a586750d861d0435c879917b21b041678db9067a05f46224361806a24042988a10867f14c42958a13067e254415587aa867f00d447b852b12010ace42b82b305ed0ca62d684ab176d0c56244848513890146028805502ed0c4e06087f685e7131462383611f4d0b2609c81a3018500d601a81a3157a04e6194857102710aee24b90ee821b24f4246883e8193122441e404b925624844918313124901162d085af0b4e16b42db804b01b6044406081950ef100ee1a18612806b00d4022810d0aae125414685df004644b416485b707060aec00181d316160cfc3c990bd054200cc1828231101203242be877b04ee0714122914b01860a241ef82ed0d8a036c3c6844b05e6149462f89330f2a00ec2cc42f39f0e211a064c5570006190c12480c909d10b262ab8495051a000c0e98b0b070632241648c6722fe15e4865876c85770a94868917f18cd0a3600c8385051a14b2086c5df006a008c2ab8045092a043419f85f505760dcc814836705190aee2068c5f057619748af88e0857724bc2938ae2851b0e0c2db800309ce16b42d385a1135104362ab83830bb6337c81d84c5225101ae16c87da808b0bcc2ef80350046011419f8ff900d6155c0e9879306ca04342be8277038a0754373828d06e6439471d833f0b7a18dc7fc814f0cfa1a0c1e982ba851b155c00184e70b421a7c88c8305222509de0e987f909dd043617985df006a008c022833f1ff201ac2ab81d30f2616dc001828d0c8609dc0ea89a3049246240408c2f07560f4c08680fd060a132a086c0350006139c2d785a10d3e043463e831487a73fe43d28af3089e1a1a18ad0590d4e2a043a58cd9139909de00182f30c86177c01a8023008a0cfc7fc806b0aae074c3c984e9060a032606f8195062901ae01a8557191611742b290f0808b00d42ab836503a616dc2ef80030bb6337c81d84c521ca03f402c83d30eba0d84623876d008a268c06482f50cfa096c341860900d60b2416b846304ed032601a8cdf06c20322179c0350aae1abc179440d8a62149447688470cba2512179c0350aae177c011916f07a613243c982f30e5215f42b980c10c6e0cfc206837309c6449c21281870f4a2bca206c035081a40a2394c28d006a177c011916f07a6155c26487930c6e0cfc2fa872906e60e2455f804d084a1e943ff877515e6149c106820115e203d468246378c8214c42928637108d10962fa82a107521d7c2129021080603d442a854f117d1ca614680350bbe008c8b782c1067e17d481481c513461ffc23187288fff177c5a587a50eea2bcc29389af15c6153c3ff47a58a621494229895c8e532a043208c3b0f4a408407a872885e7155c26487930b4216bc17982f722f60d1c4ce46af806200740eb86ae884b)) (q (ReplayFast.packedGroup 6 0x14f20f3c1e903cd1fde0048ceb023637d23f8c1a50772324a0a5c14b0322064c29e47a793323a1c6a5811b1df118de29a85e10bfe1e9c3a087430c6d1fb60d186168fa7123440947b78fa61eda10dc21b027d1f1e2a886028f6f2cf42aa89e48f572c5c57383d1160d1e962448e128ef3118c86583ba8e1f1c3c3bc8d1888f7460c12a401597f6005423d4655a0f63e940908f2a89b712f4281865509b51e662fe8c548f2b2a444fb8a4c8f1b17d42fc8b588f0b40f482a822f1c990c5e2fe8316859704ac7d2417d80f225020bdc17b02fa0b2c86183da8c833bb43208dd084f309e400240d581aa324a3c1c15500811c3e61981251cd90eee5408c2507761c3a10bc1a519260ecc10b80090f06055473a47839d1a0ecc74747179bfe1c5c70f4779a08e34ca3b7d20d07c91db655b881681ab03540ff816e8ebf2cbc5a1849f166d0a5614a89ee8ebb125486844f78eba13dc27d90728ebb405427a901e8e5f1cbc6bc84f51b051d3e2cb88cf069d1cee39d8c811ad6080c7f4473ba01a25d47e9472f89ee1dba394c7b7195914fe6e58d910a7e3752387cc250f051bee3bb803f01651b4e84c90930a7e410a367c03f1f491b2603c812e8d2b23ec084894c88fb123c23e42138d2a084a34bc5fd092620a231bc6970c6e227a362c6c5091a121443c46c594de121c43946c194e21abe246887a8d57068c24784ab101e0f7c23e8147805e051a2b4c88d0ad22e1a0a1cbc108fa443c2d181428d4f28942448a1e8a0f152c28344ad8bc61d043a18715095916362478d8a8847163421146978a9a285a343c55917d11a0e1558aea86b70d6c06145678c02159a319c54d14e10c562a6898884a31844307825081cb03942d942d3862a26da025c1050002012c1698905140e18cc31c89828c67000402582d3120a281c2f3874b0cea1d2433587410d7218cc1a0886c8c67012c16986331452283c51042d385a6012c00085c30bc21d0435c913917b50b4e16980010b8617843a086b9009624647a089948607251c5c4896885a700042ef82d30002170c2f087410d72363c02585df060614c45ae858912a9197635c858983962f621a0c1a106820b46077865d0579012e168804b0b1118e62f3874b0cea1d1c34b8291230a071c109812519c5162600089f111ea179c3a586750e8e1a5c2c48ce320d625e22c4c1c712f10b46025863905a217dc47a858913ea00047f8885c8b1300042f3874b0cea1d24335858901de06841a08ce30cbb08240994639809627c2168c2d10002177c169c3030c710b46025800105a618cc1688a25141e287a283c54d143d0b4e2f387410e2a240447c8c0b11ed0b4625f854b03961b4a09bd167240605da025c137009600042e185e10e7e1b0c3a086b917b2071481d82d10d720aac2e18bdd05a6042443b42d385a6079443e42d18d722f7441c41378b8600042f087410d721cbc02585df00020c0c31c85c30bc21d1c33187410d7240ec168865d0d06118c2838ff3026e0a4480c88a3209d1a0e6c7890e8cbb177c0258001060618e481d865c85a3177c0258001060618e481d85c30bc21d1c33187410d720b447a085079326130c0f28507130e0e6c4c642d18096177c00083030c7240ec48b84c3092e00042e185e10e821ae42fb8bdb05a203a41c29127035a119a32ec0010b86178439f86c30e821ae448482ab1e82266c3f689a08c7316dc65a818a875303e407b869e826f07fc9008da68097000409b804b0b8617843a086b917ba21ea025c001009604dc31c85c30bee3a141ff83a88c73177c1818cb51966062a025c137009600042e185e10e7e1b0c3a086b9055618cc31c8fb113a242245e286c105a60c3c4f281e5037e277a31cc137122918ce2ef83030a630c2c2ac85311012449c1184137800204dc2e185e10e821c54656854b0bee0ea40e5918c8a63126418585590d05012e00085c30bc21d0435c804b0c6600042e185e10e821ae402581370d922f6a168c6b9055618e209bc001026e120432e41378002152c2fb8c36809700042e185e10e821c5435c804b026e14c4494413791be32b2025c0010b86178439f86c30bbe0c0c0258acd026e042415584d90f8e0b42025c4970ab20c2c00085e10e821c542a58cad18260dcc34181cb00951a0e40485a90462480c21d4137826e2b3233ed203076636aa319cbdd111516ae1be84208b3b3bb46e881251f8906b64449171035904de09b8ac889b317ec3f74141a50205049024391a31e265203ac0750b5509962ce839081cb16940724145805e0512033c60700cd020e04488c0809318243028082808f18243038047009205da0f4c2650c6502c603180b082ff170c0f440cf819e05fa121c0cf0485086624282188983023c5c0437586ea130426c465d8bce1d0435c87150bee12fc6f28c1281cb16c407291488c83046c7a4450f892e23c406e80d288eb143c24684748acf1e9c2b3848d0c6f121c58e45ff8bfe22cc24488a68bff122c2468b228acf17fc3d385670aed18d606e8b988c370aac19f44a9860e156430d810e82df05bc2548bb31e95182e7aa8b1f090a2d421ffca7f091229c20bcc3ff02f1175e3128dda82f305e44574599907a1534424458990c215344364571a24e40a22b0c5570b6e43ba298cf41133d0d2e180834a8a5b14b445b8489115514b6245848d1649) (q (ReplayFast.packedGroup 6 0x213c424410d839a23b206fc3090f3101161858696806740ec08680450346176401985b70bbe04e489d811501bd07065e584ab1a7101160e0804483cf046c77f4045821a00cc0f382270aae16dc2ef81a31ae201141c28305224e0b2401380fb03e1097609c80c2844f089c30e82270e2e0004113825d1026326a12ec54d052e114c5324227844e079c2ab8033021a00042ef825d09da01142d3880884bb29e412e837318f20a842f087470cb63fc444e83c5109509762a68aac808b0c14022422780020a841138c9b054217843a38663062a123412e8a74862b0a8443f887710fa33144384227800200cc2f087470cc6089c2a6825d94da29cc6628a58844f17843a586750e9219ac3a086b914a624641a0887e81bf0c1406f4225844a1d042f0857f1709089637a853883cf04342ef81e704a2089c445800104ba0892113c1e7021a177c11382518d56159a113c001044e113c12882250bee2a32128c44f052d089e0008251044e17042f087410dea107c61b85f724a10946000825083cf1fcc0f3429794da153454641e783ce40a212eca830a9a29aa128c2270e9a49442a68bf483cf0a8400085e10e8209440f385ff14d632e443a41e786e60a8400085e10e821bd40f38a830a9a2182128c2a104a21224245887284a30dcc2f087410dea439c113c77510ed089692485c10b7e22f444c8b4883cf14d464c85f716c21dd446b412387360cd440b8d6681fb16b41d4863081bf16b42d38c2c8067043401980df034604e4075c7f50185037e2ef802301d60a9406f80fd01d7177c01180df01d600cc06f844b169a125405481e70182089490084b9032e048a0f3c03301be112c24a8bc10b9212c425c40df8bbe2bd4019c5df01be0c242268033054a043406f81e70bb20c8c184855720760f543c99029227605ac5ba85af17de0bda0f3c0df0383177c01141bd892e0c243a240dfa07600cc152803301be03f607e80a900021b3a07ec3470692089a06fc033054a40a40e090e5201603f4019810d0546449c0fa81bd068a037c89d41bd8aae0dcc054810d000216dc1a68317064605343c4854f0a5a06f20e0d0e5201603f41b98033068e0d2489380a9021a00042db8557062e47dc151814d0f1201fc0fa854f0f3612040de84cf0b5e44ea0dec0010d06206441d4033a07600ca0ddc6b10e6d01762ed81bb022614740e040338bbe00cc401803300ba03ae2ad830704be16dc3ae85a705ea06f202ec10d00ba03ac191835081d70434019805d01d600040f3404589d6011412840eb976a13e202ec10d01d604e40d182250186480460f805c81d7155c01984950b6e2f049008263007603ac00081e7178212d434741e7862a0a8463c86c5249103ae0869201015200cc11386090b6e125415f84b91782172425880c1032e1ecc0758d3d09d503ae0f3842d01d5089e2ab88090d0a355c03f40a3a22649fc1764033883a00ca02dc4970a1e37aa019c557109a13b42648033060e0d7a019c84d09da132411380ff0066006405190bd052d00ce426810d09da16bc264803302720c8c0fa84ce806703fc27684c709920004054920100b600cc12e829b19321f9a426c84d083b0c2420e484d8aae402c42a8c0301fa402c8938227052f0ce42ef8463052d1a0e2f6868316bd20ee4b680d510d1153e2de8c090e821bd42a742979c521e8475e8d151d4a3adc0668209052d204e246845f08ae224a38bc45f1bc513e68868351063e030a0f3c73b0e2e13e401f8f8d1f06079c7cb480386121132086c10d083a0c24025445986023fd2226c49905d510762ab85b71ec6169c89d410d90da000481d841d1fb611340868a1b145217dc606444d889a21b43f9444d90da10741ea804b089a2f1c38688032076012c22c883e9007000481d886d083a3f6c2f087410d722f7222cc2a503ee177c442444d800240ec436841d1fb617843a086b9089a200c24684589007214c41f4459800217848108743111d113649e886f136d107620e844f08b21134506441d90da1134086903b07aa07dc02580010bbe10741528bc70e1a1dd444288368eeb03d4341441d90da1134086903b000240bc20e4683977a343c2f0441d883a1d042f085850b7e0cfc435441d8d721bd4401841d106e4124426444d90da012c34180010b8617843a086b920de1bd41ea844d10de204c6b4810e889b20f4420844d10751a0e2ef84590eea00042e18682913303d41ae488f8c4e222e2fb8a82910b0c04627486f8b8639047a0486d892a012c43683070ab620a42d384e890db02a402580010bbe0c04367d0290d9e391a358c2830d6121a664388b690c329ac8738a6c90a7214c7a0886290bb071c69345398a7218aa2eec4270bb9215617a8aa88a9f18dc2a79021004a26e42a689da878b230c469839b078921462a8855312f9213e2a8855311c51b062de85f50d82278492443918b7a17d491692490e8221247ab855111c50c561c8918f06292126475855512851e0685e8780903f02e404980bb183e42f402ec003011e01723c7ca7707a22a62267c5d91a5e385a02ec05d030e1e3a195c0290056133a134c32b04d1205e19a8d7903fa365a409c85310a22154226884e901f2b1456b83d115a51ffe59d8b3e8ff31bac878454fa04215542a78025166919f6838867d20d90bc66258be306c107a62ec82f124fe) (ReplayFast.packedGroup 6 0xed6279844307b50cd6398928083fb135c19a83b503fa205c21f8d20876b359c21f8d1e866b0cd41048203190907b63d987b5076a07b40938d1c876b1ed41da8d0089af135c21f8f0b1ac2348a272cd93123913867d683b91aa10dbe2bc867e82530dbc1ef411d8c8204740948d3289af205c7f244cf8f4e1c3c08b8777041e081408c8d2086d70dac16044ad9fea391c81c804120c90d361a68fec85db12542db84370c8e13942b582ed10ae1f3a254c0cb0f0510de2d1843689270afc83290391d9a331c7b64487a02a0fec80d446587360264727445d98ba453c87f4459a2aa12c210cc4c30431115e2ed9134889f446c84242c38bb60b0a226c1cd11dd0dae141836a83d300b415881e8886f16b42d88ba0883f154c0e68e0a85873bcc06d82c2883b17bc93682ee8127024c62c432587fe2e9a150c59f19950a7e192829f05410ffe0188ce0864b1ec4417832500d90d76129841a859b197c1668170852f177c1ae82a5052e0c0a1aec4d106b707640384329a062076218ac5c30b9a0942181c001060609440e28c950a96349c5104303800209440e28d3084a300cc1288a7101cb094401986af07fe039401a83151b8a0c0a072c251006617cc43380e521210c0e01a8315193609440198b7116de17dc3a892490cae160420f40e58bb200d4128803301ca0c0a18ac03304a2153454f42f1893e0c52128c41d04a2125417883ff006a0d6c53c85fb0bb203943c48329186e0f546fb835c883b094417883ff006a0d6c64d8873090e29d420e8a6e86b7152c53a425187fe177c1ad843704a214b221bc35b05e20ffc01a85df086e22ac45386ab0bee152c2bb4437886e2a941ae80f5127910de2a58b230dd22cb21adc2f107fe00d421b860106b510de91687410dea1ae464d854b1646229c07a82bd09ae1c82178c3ff05e217ec2ec8437065210dc2a883ff006a2a941ae83d501d20dcc39b878924921704488443785e20ffc21b848d090a122435588ac886f0ffc01a8551192a2a9417883d506fe134c44592490ea2195c4aa841f8b06176435582a707a23aec85c42f187fe00d420f82f1091a220c362841d10fd107e178848d091221d220ec6b1044103962dc80e4865316e436280e588120ca407242f18aa22a9401a8c9b07aa0d741b980e9083a1cdc5a082f0883b154401a83d506fe326c4ab43ff80e2012a1eac4ad0b0215fc5d543c58bea189a1d4c09907a239421cec2ab0bea1aea1aec35d0afe162c66b425584aa0cb41a7434b886e19346a08434868303cc576401589260052048c091018509de2ad8276864f1b8c07f418d84ea0632110c49104410c6e15284a885431ec46eb414782a209f2075c14707bd038e1ce82f681b3005c40f40ab82ee0374882407181c6000403887b101560c8c0d1871e8157038c00080710bbe03643d883090bae02aa06cc7b106820c9c1848301185502ae3d883090ed901c603880e308ca02ac038c0e306960c8c6488c0f09362e3c2ae807101b207340e58f6f11c6239c18d88ee81b304e41918c9103462e3c2ae80d90efe1d041508bd70b0a03ac2f042a1951a0a8460a40d9932a03643944391855623d21a5c03300e20d2c0e686508697177c22c43418ac612bc5d28255069501c601980e300e22e3c60786ab13d2157424d8a9f14e22a745458a930643130c18ac407043101c60198915132227ec038886e860721ec53f8a8b089e1dd2071c00101c504562258de881c7038c48e832102290bc687192488503122438440e3822a0a0407141bb892a102435882f10375038e08a834101c60c0c18a890c860716f4535845d01e6373c0e5890c81c70d0408a8bc70e1a156491687430e820c1c2a883911012038c18a91f7060611cc65c83d110850e462a8835b954a032464d4341822a00cc1a0831512290d060bc887b1af629fa190c5df054a2f1c64590f122ce0c0416d8186862b0c1c2ac82a5021e2f1c404926d0e1a1dbc23442a188ae2a3214bc3010f750a0608782a5015601b4140832106b5089e1e88472822b00cc08a8227052e1edc01a8cd3154a23ca14bc227022a00cc01a86b3245a1d0438a89e1052e238c0e58cad13790a5e01a86b3245a1d0438a829711c2302c47742978d6648b43a08715039613841bd8986844f00cc55181150066264414b8033044e00d491687410d7200cc48a84990612071c15e80e902e223c442b867b14c201e46a381191a3d089e01a8226852f00d43604227844e0ffc64d42278c023cd429341158002089c01981150682177c18083150541045608a895711e625cc4a5890706fe0a5c1c2cbdf191d045608a85f5245a1d041c286b311c62394244862a870b250c4a884890721089e2ef822703961162113c2270066290442e89e48623006c3a742278622177c1138301062b0c543dd4227844e00cc35986c0869b358c1d98fee862b4804118857b0a3d089e91687410d7200cc113922d0e7e1b0c2ef898113760aac4f0831506120c044e88ab306990c5687d8858862300cc18886b3245a1d0435c83150aaa326c7a086a6862348b43a086b9044e0c421afc37f09c10c464e3831113010d064798cd312e50c567a08a1e8543045491687410d720a843bf883517ba236a113c22715490a8691687410d72326c0ac8bdd1e3d0a5e4798ea312e5089e2c4885083e330840e687a0822b))))) (q (q (q (ReplayFast.packedGroup 6 0xa7615180010aae16dc25980c3096a1d4c0cb8654851312bc5d242798aba188a11acaab14ee2a3c11a8a9884bb12bc12e4275944e254c7a089c884e3125410ec4810c3a08744e1424380061ebc3c5883110160ea4413424180960d643bd891a836b0b0486081b484470f4475641b586da13b20d3c5c50b962de20c7d03b0aba185c0198aa71062202c4138321104106166ac8dac82e702ec2b94169a0ca3db47d2903920a22364723415589ee33ca0a0c1b518d10016002827924d1039e07388db039a240209ec04b05fa0204627834d127104d62458774820745c40a040e1916a0f4a06bc88922e2040c73f81551d2d033e73284fb1cad02de0b9850b1199029e0cc83368023459c008409d898a139c92f8984813716b4271843a812b301c655898500b21bba03dc0011b8901be2558d9b051214f2027c391057100f6001809505fa012c83b88270d6a20c201bc2fd154e1ee42539064802b1b1c06786ac801b00347c4400f8cd204ca006c00d240235ca006c06f024a1fa475580db001e003494082c307550036007806f025640641ea901b024a3aac3f480db019600dc7af809b001a03fc2198703202600f407d8283009e38bc0aa8014801b06540a88f5f2036036c065806f1626404c600803d25021ff415f84a505de1e5c2dd800d1b4242047178015813a458c80b400da02a00f40a88195202203047af848720360604065805f086200347178173002a0274185813d016e405a006c41502a2065480880c1202a0604065805f00de05a40068441027a090c1ab803d032a404404481810196017c03781b5014e0e8406b864500f6313c1208c4081af06d47e681a700620d5c808808918ea18bc30c838101ae134c26a916315aa0c6480b900506a24992053d1c72396099c56a9004801b105480a8357007a40440c080cb00be01bc053800d0db61b84121862f0c9206d41c0807b03963f3204dc06f06b900de03788570fd1003e037812b20320f5480d81251d561fa406d80cb18e631dc2d885a50b5e003c7178037030a0afc17382b120222c4c809818f053a4054243831307ae406c0c080cb02aa04d480880372036017c070809b027b4004138813c8137021c11183e90456407c04d827523a90a7606d8c7318ee044442b80b91ebe055404e901706d2002c5d385151f9a0fa40209000831f036c5899013006e01bc60084fd2196215c80b82831ebe054404e418580de049475591710fd103861f080159ebe404401b80872036017c04e80a7202e471c35191cb200209d461f901e801f01bc095901907aa049475587e90196017c070801522e1003680a8089200209c439a86a3244e003c00691c722f22b641cf822b02d6300200ac18f1ebe02240ca90110182013c047901b0302036c15f82b1191203ec080835502a200542198243200209c409e8a8908e2405c1b49015090e30045ce413d81120a74044813d030a464c88e4243a022088c1158241048e4014627824281c31fa4070811087ab3e241ea8d7287c32c4c80943d790ae3d7a1eac7e9024a4a0c755435d8fd2049436b8eaa86b3280c81f4113822611ea194c297064b00d466941579b2235140ab8cfa856b03bc41f428f80fe0a3c8cc823082f705ec1f04227a2ce089a137c7610c250886337842280a3125c1848bc700a213320eec84500a2088422781dc84cb03cc64187a884430d740ec420981e603bc44841fd83fa1cea04ec35907ce0f5c340809c840b006c3aa40819eea25c40e389e280c70074017802b006217ec2fe8007217a08141f2806323f201fc2398081065e17bc882808d08d20ce45ca870b225608ac8f582890daa1d6427991a323ea0fdc8d242058c0a165c93481f28407180c7a6924883df127c52e41c1838a01c20dbd04f20c240dc7218fa111b23daa0d5c2fb0baa0c12071c5a10b5e038c496419b836e0ad20bbc1770336370c1028d788337083c101902682ef415c6cb8207201104566d88115041e081c80341159b2a08146ba401182ee05cc06e8010819b3cb44e3407d800201761ed85db09a201f4185805d019a01c415280590a1a1fbc8b380ac819b01f42ef83050a61017603e830b0ab2017424c85b9218e10ea03ec4d113c2017403e819b019a17dc08a84851ede102411083ef03823c7208ac3d5022a30da0cdccd3154a238a066caa5089901f626889e1192901760a8807d0c120c2c184816907b6177c18284d103b216e47238fa5018e480c89f805d0dae0654256407d81f20f6c2dc84d10bbe07bc2168325060a01f456d8bad03ba38ec1ed84f11fea0334132841c819b41fc83b83f9207220440d58cd304dd01f62ef84d107b607bc2168325060a16e407c837301d212642b78cb5175a066c7ee81dd06523fd481c90511b5608b40d580cd041228f403e432981f242f2192c0f70b720ca42b7832483df0f6c24c84d10bbe10a421a85a903de01c43f781d883df126421a840b0b5203e42dc8305086e07bc3e68d4e88531f3407c83db09ae177c268842906520c1456d80f70b7215a4154844b01d244442f34329865201c226bc5b907b603dc21484d10bbe15bc192830501f216e485e82310aea3d8a192c07117460c941ff866518cd10fe5b3863087b70a5c025421583963782087c4e107620efc6a940978aa20dfc40081c52062043c5e3855d042a025c2a286df07e5) (ReplayFast.packedGroup 6 0x49408f8ec7064e3c92019c02b01960c1200ac02b0066026c065809b0066155c6ac801501ae00ac84d800d0282074c87885ef0635050605480371ca1026e1828032802b00cc04e80ad0aae16dc04d809d005600546e98d5b001a02b42ab85b70296068440781531a3203fc39384950eba33ec25c8141006d054e6ad80e902a61c3c0a48d44802b0034019801501ae03bc0a540158066035c00a8e97001a00ac07f8727092a12e414c8cdf08263ecc1d58ae707663eea00ac00d00660274056812b01ae005424a84b701fe3bb200ac14b0342203c2ab85b70f360d0c3a98307029602a40898a7700be02343c78b8313d62c5c1e580990f0a01e400a8e3e8297235446583d1115105060198305001a02a42ab8d59048600ac1db85a108c6139c14c818e81af027405685570b6e026e15d8304806702742ab8d59001a00ac6d58fa520ee44fc165812520f63b34399803301b613bc27389fd0fc603f2019c28301fe1c9c24a8e4709721ccc865906d0cfa0f9c573400d813a155c2db8033000202b404d818b03aa035c1828dab001a1b9c0a08ecd01fe03ec40480dd049209140b44141824a3e92006c0330136155c2db809d000202b40c580d7060a3564006823f049215e44048c2f10222d2c83d400d806616dc04e8001015a026c0c586e70aae035c025800d03aa00ac2be911919be176c0a0861109720bcc231842705ca0b1a0a0c5570b6e202412d8a350fb5035e18390f1054a1b9c8be400d8136074c2db809d000202b40c5802b0aae07ec3c98d59001a322c065cc0f0601003630a80010aae012c18285d9027236ac7d2907d001a41dc0a581c300be060406583f7011a3db481c847104d607aa04dc033038a0004015809b03f6035c02585d90a821e242ae87ed05361f5c2df8141092e12e422585e10e821ae413c4141879a492206bc09d006616dc2ab8001015a0aec75a809b0056303c0a0832d0a7a2ffc2d085bb09ce0dcc3b6861109720a6422584630bc2063c3a087470d721a2432d81550292035c1e18199078d035e01981c5000237c42c98a5907e6035c5ec885e82ab055404d418f9d2e056e01f800882ab00ac607809d00020c0489f409b8066008c0c7815502b6290c04e8001015a00cc015870f0136066c25c821d0b39066e011803316820714000844b0bc21d0435c81b30579026e2ab85b7092a026c25c84e7033617720adc155006600040e2802b02b6125425c8707089617843a086b9057a0d9c18092811f4a046479541998dd6017c03b81251c423f1c7c98fab1eb6035c1fd915282b7155c26280bb19be4114019415588ae008c019809d0056056c0c78155000206620d9c63701e640820ccc4630b390556019809d000202b40118155031e155c0a083391d6a16dc24a8809013602ec0eb8367036605340cc857d068a1d4c1768492833300048a581110e1d063e02a875682ab008c04e8001015a00ac0ad8155061a1e6a0aac61102aa45ca0adc001089609c425c41558aae16dc617412396ae116c58340bb86c613a204ec9a30ae101661008cee807b38ac71981ff19f500de450829501321d7a015c03d0056155c01b84b10c86185c2be4037813a47dc0cc807f007a43c402c802b051e00da04ec5b7007a47dc0cc807f031643c4257819303a6016401585570afa452c25a8277218a1b9c26281d51346091418281b715ea09041c182e880b300f412684b100b206648784059807a00ac8fb85570962066403f805922960ac42be40598aae16dc81d8cdf09fe174c5fb809d03aa0bcc23082d70fb500f601e8059096a13fa02cc0590aae00f412684590962452c2be403d807a055424d80bb153229dc0fd8aa70246101c10c8aaa82473f047818b2f16d225845bb89d50432130c2c8854318523ec205dc05908b2008c01585570b6e15f436a84b3017501660918059005647dc2ab85b7096615f42588711032e12d403f815a82470164258914b19be0dcc01e849b096a13fc11a4059805612bc144861704a900f625980330056055424d8557024600f425880c10326065c0de8eb5096a268c02c914b051e15f202cc0332256000466f845700b21a941c48fcf0af21c8c37d8ca11276114c4b1403d8aae05040fd84af051200f2091c02b009609742ab85df005616dc22c857d00461b5405dc30d04dd00f630b832d01862e3c145402b817212c401e802b171e2ffa015c0b9096206d40fd8017005202ec8c581d7005502ee0da803d0aae15f409185b7017212c42fd8557218900f605c84b1036a02ec01481fb03ea009c00b849b031e18940eb90f11f8600f213cc2b70b1e1efc3e58bcf0fad06d605c824d096105560aa80b9096206d4126c4b5183506d60aa80b9096209e42ae81b522ba462a0dac155017212c413c85fb0aae16dc8628123849200cc3f1402b817600a40fa802b2196005c85e8033105620843ce81230ff505562ae8279051e0a7415182b10e2200dc3c384b103f6097455383ab05fa055201bc4b30b6e1cb42ab8197095e4554124824d0efa074c81d81b50b5a038c13f80368563155c2db8c27096612d439684b10eb609248aa42a384f216dc2ab829d0546030c25a84b3032e056e3a9844502b50a768fb871100fd0a3e8fb8033053a1b644d1828e853b00cc2ab85b7053a0924862429d853a012c2ef85b709661cb412e80230619)) (q (ReplayFast.packedGroup 6 0x174c23082f306ca0254872919905ae01fc2b44015800e001404e802b075600e46af801521ca010425c8c1b092e0bd4104803724a217b426180428083155c1d5809d08da16dc617800d0b6e155c003809d075611b401c8d5f06ca005400290e5008217a42d9900b017644ec0158b9300a60b5416b81d718ae062c1248c51029a17b492881770abe3294261805480a7155c00680bb0b6e001c04e83ab08da00e46af8015000a01042f491330711010604e8f9d024a368a01cc00500561ccc5634015813a001c2ab83ab08da00340028d5f1a223a3c762836521ca00549409176802b3a3c2db85d50b660b648bb400d800a0f7400385df013a00ac2db84bb0b4e16bc2d084c70992131427190eb16d61f6c29d8abf21ca014c006811110ae456494080c1152a08a462b82df229600540d28039008600246888ea11da23acc0628040808708242f6925118a214a42af805480731b4c9288038802b005401c85ed24a21404092853e8073002468c8e971d4e39fc76a84a91d7100562ab801509f617b400480391a06324c02f8846802b05bc00a85ed112e0ee4682401589ea1cbc75883b9041100360068005000e43ac2db85a70b5e16843ed8053098e2afc2628b6b09c613242ef809d0056155c38780150012334401c8d1719fa110c03284fb008501965b98b6507a22caa02fc20100871e4c68240398aae13441dc80b5041a081c3c98e98806f05343f84015813a13145b58015058a04940f3401589a2027400385df000a138c87584c7157e16dc2d385af0b421f6c029870f002a049408d83b90fee3bdc10680b4802b155c04e80070992131400290eb098e2afc387801509f613d401381190f263522013cd35229e348200ac0070b42001487585b70b4e16bc3ed805321ca131c55f84c50aae17b424b88f10f222a548908def0182452c85a400d800e168429d800521d616dc2d385af0fb6014c87284c7157e13145b584e309920f742ef809d0056155c2688015001a1c3a00ac05303c2044442b915925022a540418c5705be452c17085ed1dce344c7698eeb00be0632006c1e1001a0054103820d0f263f4200ac015077200e40428532802b3ed408f8f38801b355468981191a590016003809d0056155c2db84ef19be139c2d385a121d617ac29d8c2f096e00342be800518ae00ec29d90db0fda009c4fe8036800b00142ab85b7000e13bc66f84e70b4214ec2f585a7185e00342be855d096e43ac1b885af09760eac04e9119229615cc0a78287002a0bdc159811101b6010c00c8d4d225a01944858209022d019610b8055022e01e42f685291b950156420884b10860bc441e4015800e155c27385a10bd612dc2d385b7002a205486d40158aae13bc32985b7000e337c27385a10a7617ac2d38c2f001a15f48a592050ae60a1c26483ab013a1a6c86d83670576096402a40058aae16dc00384ef19be139c2d0853b0bd6169c617800d096e43ac2d683ab013a00546e3910b057618f4329800506ce05349408055899e1c3c48587f1107100562ab85b7000e13bc66f84e70b4214ec2f585a7185e00342be84b721d613241d581c5013a00ac00a818b04a609140ea879321b603fc01b81732232452c34f82b301a20154064890b042e243c1a0884080ab03fc05981770eee045c08a806507ea031c09285ed041214a40ab403798ae1fb416e80030e1d00562ab84ef06ce0052019c489002f2f0c643837914b900562ab85b7000e13bc66f84e70b4214ec2f585a7185e00342be84c90b5e155c3c990db03ae005c3f691192296308a006c5a10b4e16b4124834906ce45544ce90db0222038a003c00d013a00ac2ab8d59002a000c003849700460bac184830b0b3612e418280371b4a3e7c019811f0e663c9427784e701b6015434f403785d60c2c2ab87ab00661ccc27384c701fa1de2019c467111235340b68a951f51001e0068033029603bc00680330f5600542ab809b092a0a34896802b0706432c25c809d000e00dc6808299021d00de00a8033013600ac2ab838321961254146912d000e12e4006814b0342203c01b829902b500de00680330f5600ac04d8f03002a155c24a828d225a0e0c8658003013a16dc66f84e7154e169c2d0839b0eba0edc67a80371b81001e00687ab0056125425c809d0aae001c1938733077e0ee4087811f1e61001e006814b013a155c2db84d10012001c40781a118dd001e003849501523a2474787530772313405a40a9800e032c01f83bf07723b5a04dc00d0066052c04e802b01fe22d404d80d708c63a4c26581ed03420524904880f03be43c405440d782461ed409581491d2a11c4733409b801a22d407f80330296023404e802b1a02345c0d0819d033e0fdc407809b1a2a07b4091814908e233fa04dc0ff116a342c1ec85570b6e12dc6178d8500761d4c05481131a1a34240708d0704da08bc3d691a48067155c6ac800d006622d457a809a806702742ab8d59006635546d28473002a00342db849507060a34865912d1b7a33dc06583b11b6a00fc18240cb91362b9c0d0809915761d744d94033802a155c6ac800d005600cc0658fbf01ae0e0c8658fb507722c1c0f78b1881af03fc45a8e90819700ac00680150aae3564092812b14ce0efc1dc809b092a0e0c25c90cb21160a6476e409b81fe118c7724033802a155c6ac80331f3e) (q (ReplayFast.packedGroup 6 0x3a4c8b38009007e1042021c015009e007488480d101ae03bc27f89031216010c65d40d7a2120074011804f002a034406b810901de398206bcfaf25021c64601843881a34424011801d009e00548b88205050603a427f890b0582130406888f911b6119448140d1821203448b68dfe802b008c027849501ae210c00a83fc81af013c24a80d701d2008c8848837003a101c071cccf1add035e6af804f803a442401180d701c6032460e86fd0ce2025402740a5a2120292071c09501fe20fc34a8e61014b4a0490287190032029206bc01d08a2243a011c01d0046033e22a890a812f44241848497020623c48b381ec80470c2401180970932035c2b04097921e007404b9109072212247654097803a442447c893d0556173c084840318c61c046bf84468047038c1c38097221200740658c1909fe033c3f781d900463c44074890b01a204344b740e3812e44240658f330c762e7c61e40cba5021fe406540cfa21223d2065c0190359025e884801d021223d2022c61721fd007600e80cf129a24fc04b895b12be122407985f70a9a17ac2d08044812f007449f80cf129a442447e895f05560dfc0798e4b11ce1224065809681b70e1475140cf819e126400e910911fa0aac27f895d12be242c06d87910ac2239c4ad85211799033e00e910911fa2104077800512b617ac2e8893f12c612342a8839c818f2f7c653409988b6099200ec4ff003902160e581c7137501966818ea502563a0202bc0ef01e6218a021c2c1218230e200eca5d00ae14a400e910900f2010c03281e5240203a4884808503ee00b4940811c810b35f40938d4880cb03bc4324043a402297403c801d008603fc68a845b14f5010e52e80570a524424021806512fe071c15e80050d7a3d645174065892a00748848a33010a0af435e8659195a0192042c495003a44240e58065945e02146c24043a21217c424a8a5d00f2015c0f2804300ca016c067406585562974294807903ca32bc002803080af00748848a31018e12540708a5d003a442451880c706d60a4c00e910914622cac01c8b6d00f20a0c1dd805701f60264183855b10521a14032916308e5026659588bd0dca274c1b381c7013233b2070d127240610f2063c8bd17ba1afc33780ef14ba2d2422d80331655007600e84ff165644245188a5d2402036c03c80c70932158401c8b6c818f29745958b4901e6116c1bc8d1516ea36da018c1cb018d007627880e1104a007485e9109006207dc06d8a5d061216d4071856107fe1cb40c340e3803a42f424c83bb000a0e1a070c4f114ba036c16084970612158409b879107760e1c7b2802281b70c24884860701ae04dc081923a81af181c09b849c81a304241cd845507563cec8b88ede819f0c1c69f40cb996e1c72063c1c713a1031677e8d5102363a3205dc37d04c902d630186f1016719c466a40af81e61cf2054c4bd083d027625e85890396148c5f0409b83960af419d82210d7d025607982b4812303bc44f408588c212542d4882d110e193489390dd18a5020e002834b0b460bfa037c1390a6d017e242805e80d716fc0d3405f8a9a423202dc5fd00c60faa02ac00514c1014e0028236808b189c39e90f506e640d415e404383f235246be81270242341432f8d208083072c148877f042500e61bd85510a5e072c6608588802b1f642308634801733945e584ab0016315c5e980c3032211f2005c00b0b1a12ac231868f1c761cda005c00b007212ac24785a308f20a0c1ef400ba40612ac24780390b4617442ec847922920fbc0058165054238ec1ef8041000a0052020c5a307de2f2c30b4015802a12ac2b182e304f60a142ac81db027900e603784ab0a7a11f40c88090806f31c42104015800a16540dd848f0b2a0052015ca8f02122802013cdf3105e12bc8c3805a80470b3c6184015895611f400a819118ae118c2c6401581d602ba006c0ff03d90016002848f0aae00540068d5908f220341b0863f096a06bc00c90bd03d900362ab8005091e003401380230baa17ac17f84b50309009e2db8557001a001418b8309008a008c5e08015221e12d43b9401588120d92006c557000a05142db83170612011424784ab1796166c0a1400781ea1cf2002c02b0aae001c00283dd001a44ec05d8015072600dc013849508c212e201bcbf70ba600dc623919900fd009e2ab8007001a00148058793004e16dc1ee80bb0082010c00a809d005600e4029805500be0ee449b8b11160a2b8c103822280bf345c2218cfc80ab13ec0678e83023e3412029ca5d0772344c68284fb00c9009e2db8007000a0f742ab800d0176010480590e5013a00ac02a805f006e1e4c00380050aae003405d802b013a0f7487285b70082015402f80370086005452e83b92016014c27d84f5004e04646a4405f81d2181c304807f22d21a840b881471171010687281110082065403f4055802a027401583b5002a01541cd8053800e00142ab800d017600dc805913b00a617b202ac007000a155c00680bb201644ec1048053892e1e440eb40438aae003405d8005000e02742db80ad0072357c3878041a1ca4a0440e85d500d500562ab800d01760014003809d002a02b401b83ab00723eec6e181251dc500de2ab85b717ee13fc2e9846105e61f6c16b8094802b155c00680bb000e44ec00283dd0b6e000c00a8bf709fe) (ReplayFast.packedGroup 6 0x2d4c006878d0fa62c7206fc00501fe03bc027894f12ca116c1be83871db1034e9008d14809f00e42258461009e034c0d08a4b124e037605d80d7800a2b3a069c4610896210c45680bb01a1013e02780791225013e23080ff04fa4804680403980722a6405b8a9b0b7a013a01cd10b000a00e41818a3700020c5201cc00501a62df40698a3b12d6011401c8b3681a7002423080450896034c51688b9168a0aac002833f06fa2d8a069c0d30012011422580d7000a28dc47f80bb839602ea06bc00501ad034e0048461008a112c4568a23028e04245ee86bf01a6253a06bc0f30806363c6ae86bf112a19bc2d540d5800a2d42069c66b0d91034600288c4813b0afc0254055a402034c06885b70b720e1c022809d00a9034e2da85b908c503462da85b901a2118c5dc40d18b6a16e457a409d87820ef4666405599920efc66e405397b6039a022c053008a174c119800509fe298417f844b14ba296c20187a514b1014e531800514c2242c29180530466137c3e1405381a60154029809d0fca021a04ec0530902034402285fd0e4a0c2c212405580a6015406989b5057e027202ac0d300aa014c50c40d381a618040028a61130e242c20781cb0e261c7485586570ce20af462d8045090218043c885fd14ca297c7a18b3881a7015404ec045000a298448589dd0e3a19c40e4822b0902034415e81d913e6027452382f918c21c941848c5a813b148c02081251161015648580550c020272068c60f0c1a181402280d114b2035c48580d5042a13440ec8549046618a431387c3075e0e3c87a852301d20adc2c782a90de20dfc069857b01b9034e1bf80d501a6242c0228d5f134e0a4452540dd8a92011406e8fe707ce08f46af89a681bb183430285b50252312c2e985d504e9035e24480d314b6010c02240d394ca011448580d300120014530804513e6296415583a508c2296a06ac60f008a18143068d3e81a7442c02240d19f722982022ca67000a298402283da800f122c00340cf801216d42fd8559060e30ba05fc005168d029605280c1007a1d0405f8139034600141858687018502fe05f80350e2a0014005810513c2033c315822521220dfc82640cfa2023d540678cac817f00d4002800b0e2a185429380d10c5617e42c38b51010e02fc58e40d18c161dfc16940a5818200f43a0800b0bbe159c08287890c56006e12881c5007a1d0435c8035057a006c05240cf8c16122424181cd1371030602580b7800a02da05cc24b00e102ae18480ab01a502de1ad83070d0e2adc878405b846248c402d401b8a9a494200ac51907d2006c896801481631d0401e83da814f268c7fe40a594d604d443940a3807a1d0401a862b193617e454d409983b2094204bc98706fa13443288098811f080c2bf858b23e500a601480b080b300a40d840138052004a024c0292349011602281cb1215011601a80450e8200f2022c715195a2992006c049008a00348c5836e80930114527800d1ede185404380590a42012426881d91fd60eac7ff839b12b20a444e7405980920164022800d09a22b444ec81cd03b2259c1488fea80b31854043808f0093174404b85ea808b003430a80870ba213440ec8f6f00b2023c02280b9076e065c90086dc808b01640068049065a2ffc02240598c2a06fc02c8bf6811f14bc2908966801b0934268869318ae2fe404782fb03460b5416d81390ba217ec2da800d0d1615b428b400d8ba216d40618ba303a20032047c61521e201660048a9b0b6a17ec1a180590ab230ba02cca9b00120be40438f6f00b2023c04bc4b5182d023e1d68833011e0dec59940598e3a19c402c408f93fe20cc5bf408d801214da024c2f906460122045c45b017502262308008810f014c54d40838556392a032c005152501665ec89f8809f00042f1874110f22a5c65c8a6e8093174429e81e908ba028a021c2ff03561f7a01fc1e50a5219740e58210805f03cc621402d800a1ffa014c7dd005e00a400087390e561d0c016403d806a00b608285e680531f74014808d011600143e88547091a1f02014c7710fc2125c0148791100e446c2fe92450bde1d82014c08d010e022c0148807224a44c2014c029005a1e7c88b84970f7a00f4354868d1f7211dc27f87d1193e1f5201ec08701162014017c0050fa100b601687c908aa1ef2016c4ff0f7a1f2404480870faa0eac1cd8e4f02ce3dca014c4610f8a1e7c0028087011603cc11d87d0804f0ca4192804a803b0c7c3324015a4f6097a006c029011e0cac02485b28013002400684950105002600684950b6a0c24417809701f2002406980b7230e037c217911f21e10026006809701f2002414f80268013001418485b50be2003424a882f0326025c07b912317ce0d3c0b180f901c2002488484b1014e2e6c142850d007900360068497221217c400e8015061204dc00485b5012e314c6d082bb17ce432c05b80dd13fa040418881fc801b00242f8910901fe003490488892502481419a8015005a006401790e5018218440f9912d21960d3c00287f9247203541dd827304120192006d201001900f63b3803f007a010c67682071c45010e1068058804708048ab40159cb212e2004c01d019e013c00e9109001203a400a84010856038c47a40158012480c24e804f0086008c24a8d850695002600a8023014a005402780ef03da)))) (q (q (ReplayFast.packedGroup 6 0xd6c01389910c722942025c05d0bbe09840254073804e01c63198a9e80bb02dc00280a500ba1364060803d0e86000401a800b020a00344f08b89004e2b0431c89ba80bb00140608139034609445d180c2806b001448a802787b6017401e87410e2a00d401381cb12320164609405d80e6009a023c43f00c9009e02e8001008e009c53684d90b82094408281c5094229d202eca7914ea000491687410e2a011c013854b195a0714128830b0ab2027c02e800d008a1e8c539404787b601c401a803d0e821c5402381c5195a2c8c039c0351a6101c601a803d0e821c5402381c5195a022c53a4047804e094403885df011a0c141188047217900ee185803a80e301c401383070ab200f43a08715006a13440e28cad00fa2c8c2a8809f00e501f60e2803d0e8203cc28d406988f20032013c0930132009c0348c790162262c140898880d302c438a83db006a01f426889e1004e01a402c898880d3304c034409987b600f43a180350162026426889e11712029a04cc77f1311024e2688098811715441af4073814a003401e87431712028c30584831a7624f202dc37900890126024860506120a9412f91670092181418482a504ae49b419c846907c60f9490681a923ea485c36583ce8093268c1188beb0c0e17f41158309067202ac1a39199059a05ec123846901e2216c90b91f5066613cc8fb804907ee11ca028c005092e0c2409b805100e6022c17c8093049e016c39240938612125c045808900aa0e1c09b809308d202b423583e3041618ea049c4970141022e24b8309026e014403987b106020a9400e806c80e7125c3dd8231049e022a01dc5590139000e00181a30ba2306c25a8ebf0af2001460b8d3917460362001c5d1183612d400190db0f620eda001cbf9183612d475f85d10a7a12dc00185fb0aea1c9401d830c80df35941168d888007306c03789a3000a118403784b70bf601cc04983870005024e185841a800712d42308045000630840498521182e17b2049c46101fe174425a853d17f24824387400388c203fc03784b5012601140018d191db60ecc7714003896a174429e8003019e02ca049cebf0756497c865850922b60ffa037cc1b00de12d42bc8ebe80df02e4864800900de024c2e884b30a7a09a417d406f80de02e604985d1019e12d429e80b384d2436a037c093097212bc06180090ba201ba053c00b0019015602a81dc8143015440a409f80aa0c5a04ec0550f3100ee02a803a811b01540c5408b80aa4342043c055111901de02a872c80e70154129406580aa16ca027cf070199007e00f804a807f01547b081b8803f0d6c00f8001007e0c1c02780e903c602e405087bb00da0c3c1cc844b119a1592027c001007e48b43a086b9052e27ec0e08d98807f007c14b80b700aa2e3424b83070ab20c5c0c590f1001a02ac8fb82271679007e14b80b710ce000412881c51a4e28fc0ac85070405004e00280748023139400f400d800a00440068acf001a0044493800d0022011403c804f140a01cc17d803f17ee2b42008c0730026125c184804f0012040c2308011008a0194511894f168a01e40848d330a5e0352032c91300ca01141bc807301e61224004844b190e1bf4336804f00f204bc544810913f1019603980090896013c2308a1d163a2c9c15580f30212318c3348065025d013e039910b009d01960be8044809f0034493804500f2013c56880730026125c032846101c22b2c22a839b075636fa032c00d124e0114525845b01b9013e00680d7001a011403984ff124e112c05d804314950036032800d00ee0734022808b14f900360398013092e01dc0e68553001a118402787eb00e6118427f8013011a28e42d184bd110e30f40748373211e0af2027c04f1d4501de002807713ae076402288e900f23dbc03989ab240202ec6b58461138901de0398013092e001419c830b00ca011409b8d3f008602b41c3852f08d60df44a7400d80e62a6c006806480e701cc54d800500ee021c41182c9146d021e04e8073010e2a642df85250bc61d0438a8c9f00262a6c05284d919a626e204ec01300e62a6c54c80a509b2021c032852b00fa334c4ec4077953201dc04e407380ee2a64025806500e62a6401e87410e2a29bc605804480e700145bd80731532004c03e803d0e821c5459a8b7f193e0112039c005153200f43a085f516f601cc59a407780ca01dc25e8a99052e00d405b8a9b0b7a01c41d68a5680ef2a640328297007a1d0438a8035016e2a6c2fa801300e207146568b7f166a01f4039c28116a901862a885f50de202cc3e3405986f60112027c6b72156333c34c403986fa0112009c045009e2a6443c80ef054e117c04f80390342373c34e8d8d0bca05fc55c81c504ce1d0439f8749055a0abc07286790d721bfc33582d100c204cc09680bd00e601dc0c4815d027e19cc33b91930cc2004c0ba805902160e5418e84a3194500e601c80d6813f117c43c80ef00720c0c295803d0e821d2438a86790d721dfc28d866b01da1da40e281cf01ca027c0d08a4e813f0184099812d00ee029c00983750c0205840af809f0306086c32540a78c9e19cc237815d030604fa027c0d301a2013c06988b908aa037c1d588c70736148442180790396029c6e140df809e13fa069c0d30072010a069c0ff01de013c00280df00f2034c27f845b16a2) (ReplayFast.packedGroup 6 0x340a00ec1d9003e00ac07f801d1d4d0026000802f03b2007c01580ff05f200240199127071a008c75380571842036c3d04023800200c4017801f005603fc01082f9005a008c10785971d3500ce00f802b01fe008474f802d1ff500c600f802b01fe0084681802d1ad90026000802b005e0be4004844b01ce00f430d827280570004010802f05f2007c1848051092e040c09b8079000a0e1c0ec802b1a5201fc0738109006100ae000802f00a200140ec802100f200ac1848497026e0be4081805b0072021450f8b290212347a015c00100a2001401e802f03b2007c1c38309092e04dc17c8103003a008403c802b1a0636848654021800200bc00280210066250c18482f9003e005424b80cb026e0e1c31d81d911c6073403f40338002008401782f9003e24f447c80c91aba24fa010c001005e0084079800505f20024225801f070e18ec01986fd0ce200540ec803f0612125c065813700a601fa01fc001005e007c07f800505f207640298e9e8043007c4aa8001003e00bc00289510016255c17c88fb00120084225801d129a18ec348808301760284472403d803e013a017c01b005d00d601c809a805f00bc00f801d01fe01b2017c30906a64804118849700ed008e011805e805b03540028c20804348040568021009200b423680d308d605ac0334021803e03fc002801f00420f62016c0010b4e181488586070b3e14ec92f84e70726018c3048049026e076428883c918ce48c4131402b8dba01fc06880d31acd007e0448000801f03cc017800e80372fdc000400d89fe0002003c54b128d0006002801f001a0004003803d01be0354656868d00fa01346c380b101721fba006c00b005a000401a807b039a029c0518099061e0034003801f007e171c03e805900c231fc4ff8f01016212142c882a90e2603a400d86ff21aa112c01584490bb6041a015c09f005500fe005808a805b001c0258495008e003400580010116026403e85c7019a154402c803f0c4201ec00d81cd214e1b44376872b0eca0cf4881849b005a0f241f8822f074e007a025c00b013a011c000804b00fa15441d1404d80160274000881b00f9011e01a8092807f171c04680b90276007a015c00d00160004055807500d6136a006c001015201f40008551001601a4006809d02a2001c040848501720292006c03500d2002c00384990726000403d8553039a022c04c805d018202ac01585db00e2429c03e8d8700b202e401f807305520194043804716ce0e2c006804d10ae0c1404a4073839a02da038c0070b5a006c047876300e21dfa015c035012601cc015821e811f00d40498099039a127c5df90a10aba01cc2ed8512810304c406980b480d3002c04e80b10002001c045809900fa154431387510e0a00f406f80691b9a007a030c1cd00c101c606a803c806b005401a800500020074047801f010201c201ac005003a007c0408005000212fc2a98f0115fe016401a407180b23c02034c0bd0036429a016c01b00d100a61578028800f01c4005802d000e19c404585f5066201f2003c0b3001600b4045800701b2031403d40d9800a17d4000808d003e02e425f848301521bc2062c005000203cc7454007816600b4003804a816702cc03840c3890a00ea059c00500020dfc03e40a9839600f204acd631e1a046c74e400d87be0032048d05b01ba417203fcf7f1aca047c787403581aa00d200bc489019e005a037c4bd016602a2036cecd00da3b0c8608ec501b2449c685406d81a60eac762401d802a00740708095000a308406a81f103b230841c38ffb007201640484021812a308406a80ac803b125c074830902e2014447891870042006400e807722d201fa00ec49701d223c4028867b02d6194c002800b061205c43d880e100da064400e837701862224142876b0c761e9c46e80c5024a01ba070c0e9092a005407088f1061205c40b586470b520fb403b819100d903860778089009501a605e806881bf072c0004013802602240214045872e011206ec3b3008903661dc804480f301e402240d78a52011206ac52f0089034e1d8804481a30efc02240cf88b60112066c455008903061cd8044801b11fc00640bd8922003205dc48f001902e62fe800c816f31fc00f40b38c022bfa058c07d091a012a02fcd03040e3a62005c00300fa000c00f80b1001600340018005000201141bd808113fe1c6c333805e8163002c0068003003e0f44242800500020114058837b081a31ea058c0ab000a00046028044814b029431640158ab20c1c02882a5002a40c201dc03b001900060008aa08057000401540ab80022a9a040c0010101029e0008b8a814b000465f40a380021ee204fc00122890276000904081330004547409380022952047c001137d022e0008aae80fb000453b407b8002265a039c001140101c60008a8480bb00043f1404b8002220201ec001123500d60008948805b000401640278a42011200fc0011555006e204800c8003001402e803500360004082802716e217042f0874111a22e3465c8b3c8037006c0138a9e8037007c01a805d004e219c128801b038a21141ff804b07be10241b0401b820a00049168741004e00f40bc801b00f5012e000802708ea01cc047403d804e22ec0138cb9165100d6013804b007a1d0c01a800d00e22e2453840358bfa02340008035020a)) (q (ReplayFast.packedGroup 5 0x441859201003e35b2000c0090002008c00580130bea006c00180170396035403c8041003a00ac0988551004d00ae01d8001090a009a011c02b0072000c07980230076000448b899301aa330a011c0f3005600042418023122d00ae0008a9c803f007c02a4029803e0e1a013c01f1641007600f89c88037007c5ad4017803e254a00ac01f1395004e00f8b5e8023007c4c5400f803e29fa001c01f001e0e1c00480ff0026000c01c801f000603d40084013803e003c1c3801f0026227c019805901aa01e49008dba8027007c07f801f007203cc76d80d50b320324057400f90f6007c07f8c21007a003c00f80ff18420e1c004801183423a32007c009019e068400e800e801300fc023801f008612242a88039003e02bc021400180120004002803e8003001400080130022002443d808d01ae4804056400180260004018801f02a2000c03c800e80270024009401180120044009c00512290046002801101e600240088013057a1afc337801714e1004e0e386508023002400f80148013002400885f5004e004c00f80090036007c00480290a9615445914029803e002400880270a4617d43e180c314d5009e0048019803e243a009c01f0a46010c00c898a8023002400f800b150d002607980090a4612f401c833a801300040798031001218040138039194e1c6c33780110b221082004c00b0042002407980130b8a12f40138039019e321c37c86f30cb2198c85584dd0a0614140e78045177600a430f4011807210840088bba801f122c0d0800e8047035401a401d81a23a5a00dc00310e9006602088b1024a01ba009c55f123201e42af84f12402035c1d58dc301822a32008c6010832105c06382b880130afc00440018002002600e802b000a002494088450032006c36686eb066a0eac00587810042012400d800520ca004400982388013480400440118122367a004c009004600b400584b5002200bc025807908ce31ac6928da10886432c6d1402f801600bc6cf905b01a24192008c4670e66008a004c01100160022008c00b005d00260048010809700243ca40498012364a000c5d50001011e0048a4880870024525403f8012294201ec003115d00ce001883e8063112c2f58000805f0024197402d88c20002015c81d0001008e2f880008043007c4ab800512e6252c1bf84890aa202ba00fc0090086000200ec00905f500560028a7e8007243c0048a4b034200140018a7f17e6072c066807921fa0af2001c003091a2c6a001c0bf0002000c5a785f5129a072c0778d2b075d002600a80050042002400e803d00b6021200ec00903b2007c01580ff0042007401680d12402) (q (ReplayFast.packedGroup 2 0xc008803b004a1be432c86fd0ce2004c37b84050906003c0058021078a1e94003401381aa072c68d401180120004006844b002203cc0e6803919863c0401b80d50806257a008c0970011003e0058c788013003c00480030032035403c80410022005490080ad0119004600480d50082072c0018e0f0902) (ReplayFast.packedGroup 1 0xa0024000800314e2016c24489e1015d000e0008009000600a4046920108d6016c5384001801200e4000800d0896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33005 : (runProg 6 (evenMask 217) (s33005,get4 s33005 0) p33005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4518 u102 102) u107 107),(R Z7568 u28 28),(R u1 Z3 1)⟩,⟨Z974,(R (R Z5429 u29 29) u93 93),Z974,Z974⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z6919,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4977 u29 29) u93 93),Z7776,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1169 71),(R (R Z5546 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,⟨Z3472,(R Z7068 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5096 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5679 u100 100) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2632,(R Z6733 u80 80),Z2632,Z2632⟩,⟨Z3718,(R Z7196 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z714 7),Z5216,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z5831,Z1736,Z1736⟩,⟨(R u57 Z2939 57),(R Z6816 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4100,(R Z7405 u80 80),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4616 u107 107),Z7599,(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),(R (R Z5460 u102 102) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2160 u58 58),(R Z6236 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3234 u64 64),(R (R Z6944 u80 80) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z290,(R (R Z5003 u102 102) u107 107),Z290,Z290⟩,⟨(R u120 Z1212 120),(R (R Z5575 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2415,Z6511,Z2415,Z2415⟩,⟨Z3524,Z7088,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5116 u84 84) u102 102),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1585,(R Z5712 u102 102),Z1585,Z1585⟩,⟨Z2669,Z6751,Z2669,Z2669⟩,⟨Z3786,Z7244,Z3786,Z3786⟩⟩,⟨⟨(R u12 Z770 12),Z5242,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,(R Z5972 u80 80),Z1788,Z1788⟩,⟨(R u121 Z2955 121),(R Z6840 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4200 u29 29) u93 93),(R (R Z7449 u28 28) u80 80),(R (R Z4200 u29 29) u93 93),(R (R Z4200 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4912 u84 84) u107 107),Z7667,(R u1 Z41 1)⟩,⟨Z1105,Z5498,Z1105,Z1105⟩,⟨Z2200,(R Z6304 u80 80),Z2200,Z2200⟩,⟨Z3341,(R Z6995 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z330 71),(R Z5027 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R Z5602 u102 102),Z1352,Z1352⟩,⟨(R u57 Z2515 57),Z6592,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3570,(R Z7128 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z626,(R (R Z5140 u84 84) u102 102),Z626,Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5749 u102 102) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2738,Z6775,Z2738,Z2738⟩,⟨Z3859,Z7279,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z854 65),(R Z5267 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,(R Z6023 u116 116),Z1838,Z1838⟩,⟨(R u57 Z3021 57),Z6866,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R (R Z4379 u29 29) u93 93) u102 102),(R (R Z7477 u80 80) u116 116),(R (R (R Z4379 u29 29) u93 93) u102 102),(R (R (R Z4379 u29 29) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4955 u102 102),(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R (R (R Z5526 u29 29) u93 93) u100 100),Z1129,Z1129⟩,⟨(R u112 Z2280 112),(R Z6364 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3425,Z7049,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5061 u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R (R Z5657 u100 100) u102 102),Z1376,Z1376⟩,⟨(R Z2586 u58 58),Z6708,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3651,Z7155,Z3651,Z3651⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5163 u84 84) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5785 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2837,Z6795,Z2837,Z2837⟩,⟨Z3881,Z7326,Z3881,Z3881⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5299 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z6100,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6889,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R Z4415 u29 29) u93 93),(R Z7512 u28 28),(R (R Z4415 u29 29) u93 93),(R (R Z4415 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4540 u102 102) u117 117),Z7581,(R u1 Z13 1)⟩,⟨Z982,(R (R Z5443 u100 100) u102 102),Z982,Z982⟩,⟨(R u121 Z2115 121),Z6188,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z6924,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4983,Z7786,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2365 62),(R Z6456 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3498,(R (R Z7072 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1542 126),(R Z5693 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2651,Z6737,Z2651,Z2651⟩,⟨Z3738,Z7203,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5224 u29 29) u93 93) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5855,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2943 57),Z6821,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4108 u117 117),(R (R Z7413 u28 28) u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4696 u117 117),Z7620,(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5469 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2166,Z6252,Z2166,Z2166⟩,⟨(R Z3259 u128 128),Z6955,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5010 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1235,(R (R Z5580 u29 29) u93 93),Z1235,Z1235⟩,⟨(R Z2426 u48 48),Z6532,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3530,Z7096,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z561 12),(R Z5121 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1597,(R (R Z5719 u102 102) u107 107),Z1597,Z1597⟩,⟨Z2676,Z6756,Z2676,Z2676⟩,⟨Z3803,(R Z7254 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5249 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5988,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2959 121),(R Z6845 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4224,(R Z7457 u80 80),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4917 u84 84) u117 117),(R Z7676 u116 116),(R u65 Z63 65)⟩,⟨Z1113,(R (R (R Z5510 u29 29) u93 93) u102 102),Z1113,Z1113⟩,⟨Z2213,(R Z6318 u80 80),Z2213,Z2213⟩,⟨Z3359,(R Z7000 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),(R Z5032 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,Z5611,Z1359,Z1359⟩,⟨(R u121 Z2542 121),Z6614,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7133 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z647,(R (R Z5146 u84 84) u102 102),Z647,Z647⟩,⟨Z1643,(R Z5756 u107 107),Z1643,Z1643⟩,⟨Z2772,(R Z6780 u80 80),Z2772,Z2772⟩,⟨Z3863,(R Z7288 u116 116),Z3863,Z3863⟩⟩,⟨⟨Z877,Z5272,Z877,Z877⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨(R u57 Z3031 57),Z6871,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R (R Z4387 u29 29) u93 93) u107 107),(R (R Z7488 u80 80) u116 116),(R (R (R Z4387 u29 29) u93 93) u107 107),(R (R (R Z4387 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4960,(R Z7744 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5531 u29 29) u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2299,Z6392,Z2299,Z2299⟩,⟨Z3433,Z7054,Z3433,Z3433⟩⟩,⟨⟨Z440,(R Z5065 u84 84),Z440,Z440⟩,⟨Z1381,(R (R Z5662 u100 100) u102 102),Z1381,Z1381⟩,⟨(R Z2608 u116 116),Z6715,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3671,(R Z7161 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z695,(R (R Z5168 u84 84) u117 117),Z695,Z695⟩,⟨(R u65 Z1698 65),(R Z5794 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2849 u56 56),Z6800,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z4054,(R Z7356 u28 28),Z4054,Z4054⟩⟩,⟨⟨Z940,Z5305,Z940,Z940⟩,⟨Z1933,Z6108,Z1933,Z1933⟩,⟨Z3107,Z6894,Z3107,Z3107⟩,⟨Z4452,Z7518,Z4452,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4570,(R Z7588 u28 28),(R u1 Z17 1)⟩,⟨(R Z994 u28 28),(R Z5448 u100 100),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2128 121),Z6202,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z6933 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4992 u100 100),(R Z7813 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1193,Z1193⟩,⟨(R u126 Z2380 126),Z6470,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7076 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1560,(R (R Z5698 u100 100) u117 117),Z1560,Z1560⟩,⟨Z2658,Z6741,Z2658,Z2658⟩,⟨Z3763,Z7211,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5229 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5871 u117 117),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),(R Z6827 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z7428 u80 80),(R (R (R Z4134 u29 29) u84 84) u93 93),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4716 u117 117),Z7639,(R u65 Z33 65)⟩,⟨Z1080,(R Z5476 u107 107),Z1080,Z1080⟩,⟨Z2175,Z6268,Z2175,Z2175⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z311 7),Z5016,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1276 121),(R Z5588 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2453 u103 103) u107 107),(R Z6560 u28 28),(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3547,Z7106,Z3547,Z3547⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5128 u84 84) u100 100),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1602 u93 93),(R Z5726 u102 102),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2686,Z6761,Z2686,Z2686⟩,⟨Z3823,Z7265,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5254 u100 100) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1821,Z6000,Z1821,Z1821⟩,⟨(R u121 Z2963 121),(R Z6854 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4316 u29 29) u93 93),(R Z7465 u80 80),(R (R Z4316 u29 29) u93 93),(R (R Z4316 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4926 u102 102),(R (R Z7695 u28 28) u116 116),(R u65 Z67 65)⟩,⟨Z1119,(R (R Z5515 u29 29) u93 93),Z1119,Z1119⟩,⟨(R u12 Z2246 12),(R Z6328 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3376,(R Z7025 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z387,Z5046,Z387,Z387⟩,⟨(R Z1364 u28 28),Z5627,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,Z6644,Z2560,Z2560⟩,⟨Z3616,Z7138,Z3616,Z3616⟩⟩,⟨⟨Z652,(R Z5151 u84 84),Z652,Z652⟩,⟨(R (R Z1657 u80 80) u128 128),Z5762,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u62 Z2789 62),(R Z6785 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,(R Z7298 u80 80),Z3873,Z3873⟩⟩,⟨⟨Z887,(R Z5279 u107 107),Z887,Z887⟩,⟨Z1879,Z6048,Z1879,Z1879⟩,⟨(R u121 Z3045 121),(R Z6879 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4399 u29 29) u93 93),Z7495,(R (R Z4399 u29 29) u93 93),(R (R Z4399 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z4967 u29 29) u93 93) u100 100),(R (R Z7752 u28 28) u116 116),(R u12 Z152 12)⟩,⟨(R u7 Z1146 7),(R (R (R Z5536 u29 29) u93 93) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6408,Z2310,Z2310⟩,⟨Z3443,(R Z7058 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z453 12),(R Z5071 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1390,(R Z5667 u100 100),Z1390,Z1390⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,⟨Z3677,Z7181,Z3677,Z3677⟩⟩,⟨⟨(R Z701 u80 80),(R Z5181 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5806 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2860 120),Z6807,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R (R Z4067 u29 29) u93 93),Z7377,(R (R Z4067 u29 29) u93 93),(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨Z961,(R (R Z5418 u29 29) u93 93),Z961,Z961⟩,⟨(R Z1947 u40 40),Z6124,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6899 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,⟨(R (R Z4472 u100 100) u102 102),(R Z7525 u28 28),(R (R Z4472 u100 100) u102 102),(R (R Z4472 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4598 u107 107),(R Z7593 u28 28),(R u65 Z21 65)⟩,⟨Z1030,(R Z5453 u100 100),Z1030,Z1030⟩,⟨Z2143,Z6220,Z2143,Z2143⟩,⟨Z3230,(R Z6938 u80 80),Z3230,Z3230⟩⟩,⟨⟨Z267,(R (R Z4998 u100 100) u117 117),(R Z7832 u116 116),Z267⟩,⟨(R Z1205 u56 56),(R (R Z5564 u29 29) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2393 126),Z6492,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,Z7082,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1577 u29 29),(R Z5707 u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2663 u116 116),(R Z6746 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3780,Z7221,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5234 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,Z5960,Z1770,Z1770⟩,⟨(R u121 Z2951 121),Z6833,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4167 u84 84),(R (R Z7442 u80 80) u116 116),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4907 u29 29) u84 84) u93 93),(R (R Z7650 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z1089,Z5483,Z1089,Z1089⟩,⟨Z2186,(R Z6288 u116 116),Z2186,Z2186⟩,⟨Z3325,(R Z6980 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z324 71),(R Z5021 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5594 u100 100) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6572,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3564,(R Z7116 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5136 u84 84) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1606,(R (R Z5739 u102 102) u117 117),Z1606,Z1606⟩,⟨Z2729,Z6767,Z2729,Z2729⟩,⟨Z3833,Z7272,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),(R Z5260 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6860,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4372 u29 29) u93 93),(R Z7471 u80 80),(R (R Z4372 u29 29) u93 93),(R (R Z4372 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4931,(R Z7721 u116 116),(R u65 Z71 65)⟩,⟨Z1125,(R (R (R (R Z5521 u29 29) u93 93) u100 100) u102 102),Z1125,Z1125⟩,⟨Z2256,(R Z6348 u80 80),Z2256,Z2256⟩,⟨Z3385,Z7042,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z405 1),Z5056,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1370,(R Z5649 u117 117),Z1370,Z1370⟩,⟨(R Z2581 u58 58),(R Z6668 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3642,Z7148,Z3642,Z3642⟩⟩,⟨⟨Z663,(R (R Z5157 u84 84) u107 107),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5767,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6790 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3877,(R Z7303 u80 80),Z3877,Z3877⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5287,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R u121 Z3057 121),Z6885,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R (R Z4405 u29 29) u93 93) u117 117),(R Z7502 u28 28),(R (R (R Z4405 u29 29) u93 93) u117 117),(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4971 u29 29) u93 93),(R Z7758 u28 28),(R u12 Z161 12)⟩,⟨(R u71 Z1161 71),(R (R (R Z5541 u29 29) u93 93) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨Z3452,Z7062,Z3452,Z3452⟩⟩,⟨⟨Z484,(R (R Z5091 u84 84) u102 102),Z484,Z484⟩,⟨Z1427,(R (R Z5674 u100 100) u107 107),Z1427,Z1427⟩,⟨Z2622,Z6727,Z2622,Z2622⟩,⟨Z3712,(R Z7191 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z705,(R (R Z5208 u29 29) u93 93),Z705,Z705⟩,⟨Z1723,(R Z5816 u107 107),Z1723,Z1723⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6811,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4082,Z7387,Z4082,Z4082⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5423 u29 29) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z6144,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6905,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4506 u100 100),Z7533,(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4524 u102 102),Z7572,(R u1 Z5 1)⟩,⟨Z976,(R (R Z5430 u29 29) u93 93),Z976,Z976⟩,⟨(R u57 Z2086 57),(R Z6176 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6920,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4978 u29 29) u93 93),Z7783,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1171 71),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2354 62),(R Z6444 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3473,(R Z7069 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R Z491 u90 90),(R Z5097 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5681 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2634,Z6734,Z2634,Z2634⟩,⟨Z3719,(R Z7198 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),(R Z5218 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5833 u117 117),Z1746,Z1746⟩,⟨(R u57 Z2940 57),Z6817,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4102,(R Z7407 u80 80),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4628,(R Z7603 u116 116),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z5465,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2161 u58 58),Z6240,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3254,Z6946,Z3254,Z3254⟩⟩,⟨⟨(R Z294 u72 72),(R Z5004 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1217 120),(R (R Z5576 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2418,Z6512,Z2418,Z2418⟩,⟨Z3525,Z7089,Z3525,Z3525⟩⟩,⟨⟨(R u12 Z555 12),(R Z5117 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1586,(R (R Z5713 u102 102) u117 117),Z1586,Z1586⟩,⟨Z2670,Z6753,Z2670,Z2670⟩,⟨Z3789,(R Z7248 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u12 Z775 12),Z5246,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1790,Z5976,Z1790,Z1790⟩,⟨(R u121 Z2956 121),(R Z6841 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4211 u102 102),(R (R Z7450 u28 28) u80 80),(R Z4211 u102 102),(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4913 u84 84),(R Z7671 u116 116),(R u1 Z42 1)⟩,⟨Z1106,Z5502,Z1106,Z1106⟩,⟨Z2207,(R Z6308 u80 80),Z2207,Z2207⟩,⟨Z3351,(R Z6997 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5028 u107 107),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1353,(R (R Z5604 u102 102) u117 117),Z1353,Z1353⟩,⟨(R u57 Z2518 57),(R Z6596 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7129 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z629,(R (R Z5142 u84 84) u102 102),Z629,Z629⟩,⟨Z1633,(R Z5752 u102 102),Z1633,Z1633⟩,⟨Z2740,Z6776,Z2740,Z2740⟩,⟨Z3860,Z7280,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z856 65),(R Z5268 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u40 40),(R Z6024 u116 116),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z3022 57),(R Z6867 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4380 u29 29) u93 93) u102 102),(R Z7478 u80 80),(R (R (R Z4380 u29 29) u93 93) u102 102),(R (R (R Z4380 u29 29) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4956,(R Z7738 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6368,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3427,Z7050,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5062 u84 84) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R (R Z5658 u100 100) u102 102),Z1377,Z1377⟩,⟨Z2596,(R Z6712 u116 116),Z2596,Z2596⟩,⟨Z3656,(R Z7156 u116 116),Z3656,Z3656⟩⟩,⟨⟨Z683,(R (R Z5164 u84 84) u107 107),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5790 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2839,(R Z6796 u28 28),Z2839,Z2839⟩,⟨Z3882,Z7337,Z3882,Z3882⟩⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨(R (R Z1922 u102 102) u117 117),Z6103,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4416 u29 29) u93 93),Z7513,(R (R Z4416 u29 29) u93 93),(R (R Z4416 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4548 u102 102),Z7582,(R u1 Z14 1)⟩,⟨Z983,(R Z5444 u100 100),Z983,Z983⟩,⟨(R u121 Z2117 121),Z6192,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z6925,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4985,Z7797,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1177,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1177,Z1177⟩,⟨(R u62 Z2367 62),Z6460,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3500,(R Z7073 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z519,(R (R (R (R Z5103 u29 29) u84 84) u93 93) u100 100),Z519,Z519⟩,⟨(R u126 Z1546 126),(R (R Z5694 u100 100) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2652,(R Z6738 u28 28),Z2652,Z2652⟩,⟨Z3750,Z7204,Z3750,Z3750⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5225 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5858 u117 117),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u57 Z2944 57),Z6822,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4116,(R Z7417 u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4704,(R Z7621 u116 116),(R u65 Z30 65)⟩,⟨Z1076,Z5472,Z1076,Z1076⟩,⟨Z2169,(R Z6256 u28 28),Z2169,Z2169⟩,⟨(R Z3260 u128 128),(R Z6957 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z303 7),(R Z5011 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u112 Z2430 112),(R Z6536 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5123 u84 84) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1598,(R (R Z5720 u102 102) u107 107),Z1598,Z1598⟩,⟨Z2680,Z6757,Z2680,Z2680⟩,⟨Z3805,(R (R Z7255 u28 28) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z817 1),(R Z5250 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z5992 u28 28),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2960 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4240 u117 117),(R (R Z7459 u80 80) u116 116),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4920 u84 84),(R Z7688 u28 28),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z5511 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2242,(R Z6320 u80 80),Z2242,Z2242⟩,⟨Z3372,Z7003,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),Z5034,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1360,(R Z5617 u107 107),Z1360,Z1360⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7134 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5147 u84 84) u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1654 u128 128),(R (R Z5757 u107 107) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 Z2777 62),(R Z6782 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R Z7294 u80 80),Z3864,Z3864⟩⟩,⟨⟨(R u26 Z879 26),(R Z5273 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1873,Z6036,Z1873,Z1873⟩,⟨(R u57 Z3032 57),(R Z6872 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4388 u29 29) u93 93) u107 107),Z7490,(R (R (R Z4388 u29 29) u93 93) u107 107),(R (R (R Z4388 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4961,(R Z7745 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5532 u29 29) u93 93) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2304,(R Z6396 u116 116),Z2304,Z2304⟩,⟨Z3437,Z7055,Z3437,Z3437⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z5067 u84 84),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1384,(R (R Z5663 u100 100) u107 107),Z1384,Z1384⟩,⟨(R Z2610 u116 116),(R Z6716 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3672,Z7162,Z3672,Z3672⟩⟩,⟨⟨Z696,(R Z5170 u84 84),Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z5795 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2850 u56 56),Z6802,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4056,(R Z7358 u28 28),Z4056,Z4056⟩⟩,⟨⟨Z942,(R Z5308 u117 117),Z942,Z942⟩,⟨Z1934,(R Z6112 u80 80),Z1934,Z1934⟩,⟨(R (R Z3118 u116 116) u128 128),Z6895,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,⟨(R Z4456 u117 117),(R Z7520 u116 116),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4576 u117 117),(R Z7589 u28 28),(R u1 Z18 1)⟩,⟨(R Z996 u28 28),(R Z5449 u100 100),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2131 u107 107),Z6204,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6934 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4993 u100 100) u107 107),(R Z7821 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1194,(R (R Z5560 u29 29) u93 93),Z1194,Z1194⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3506,(R Z7078 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5107 u29 29) u84 84) u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1562,(R Z5700 u100 100),Z1562,Z1562⟩,⟨(R Z2660 u116 116),Z6742,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3775,(R Z7213 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5230 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6829 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R Z7432 u80 80) u116 116),(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4719 u117 117),(R Z7641 u116 116),(R u65 Z34 65)⟩,⟨Z1082,(R (R Z5477 u107 107) u117 117),Z1082,Z1082⟩,⟨Z2177,Z6270,Z2177,Z2177⟩,⟨Z3320,(R Z6969 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z314 7),(R Z5017 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R (R Z5589 u100 100) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u104 Z2482 104) 112),(R (R Z6562 u28 28) u116 116),(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3548,Z7111,Z3548,Z3548⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1603 u93 93),(R Z5727 u102 102),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2692 u56 56),(R Z6762 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3824,Z7268,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),(R Z5256 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z6004,Z1822,Z1822⟩,⟨(R u121 Z2964 121),Z6856,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4319,(R (R Z7466 u80 80) u116 116),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4927,Z7699,(R u65 Z68 65)⟩,⟨Z1121,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1121,Z1121⟩,⟨Z2250,(R Z6336 u80 80),Z2250,Z2250⟩,⟨Z3378,Z7037,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),Z5050,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),Z5630,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2570,(R Z6648 u116 116),Z2570,Z2570⟩,⟨Z3619,Z7139,Z3619,Z3619⟩⟩,⟨⟨Z653,(R Z5152 u84 84),Z653,Z653⟩,⟨(R (R Z1658 u80 80) u128 128),Z5763,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u62 Z2790 62),(R Z6786 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,(R Z7299 u80 80),Z3874,Z3874⟩⟩,⟨⟨Z897,(R Z5280 u107 107),Z897,Z897⟩,⟨Z1885,Z6052,Z1885,Z1885⟩,⟨(R u121 Z3046 121),(R Z6881 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4400 u29 29) u93 93),Z7497,(R (R Z4400 u29 29) u93 93),(R (R Z4400 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z4968 u29 29) u93 93) u102 102),(R Z7753 u28 28),(R u12 Z156 12)⟩,⟨(R u7 Z1148 7),(R (R (R Z5537 u29 29) u93 93) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,(R Z6410 u28 28),Z2313,Z2313⟩,⟨Z3445,Z7059,Z3445,Z3445⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z5072 u84 84),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1391,(R (R Z5668 u100 100) u117 117),Z1391,Z1391⟩,⟨Z2617,Z6720,Z2617,Z2617⟩,⟨Z3707,Z7182,Z3707,Z3707⟩⟩,⟨⟨(R Z702 u80 80),(R Z5182 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1712,(R (R Z5807 u107 107) u117 117),Z1712,Z1712⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6808 u28 28),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨(R (R Z4068 u29 29) u93 93),Z7379,(R (R Z4068 u29 29) u93 93),(R (R Z4068 u29 29) u93 93)⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5419 u29 29) u93 93) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1950 u40 40),Z6128,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3124,Z6900,Z3124,Z3124⟩,⟨(R (R Z4478 u100 100) u107 107),(R Z7527 u28 28),(R (R Z4478 u100 100) u107 107),(R (R Z4478 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4602 u107 107),(R Z7594 u28 28),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),(R Z5454 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2154,Z6224,Z2154,Z2154⟩,⟨Z3231,(R Z6939 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z268,(R Z5000 u100 100),(R Z7840 u116 116),Z268⟩,⟨(R Z1206 u56 56),(R (R Z5565 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2401,(R Z6496 u28 28),Z2401,Z2401⟩,⟨Z3519,Z7084,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1578,(R (R Z5708 u102 102) u107 107),Z1578,Z1578⟩,⟨(R Z2664 u116 116),Z6748,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3782,Z7227,Z3782,Z3782⟩⟩,⟨⟨(R Z754 u80 80),(R Z5238 u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1773,Z5962,Z1773,Z1773⟩,⟨(R u121 Z2952 121),Z6835,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4171 u84 84),(R (R Z7444 u28 28) u80 80),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4909 u84 84) u100 100),Z7654,(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),Z5486,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2187,Z6292,Z2187,Z2187⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),(R Z5023 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5596 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2507,Z6576,Z2507,Z2507⟩,⟨Z3566,Z7122,Z3566,Z3566⟩⟩,⟨⟨Z621,(R (R Z5137 u84 84) u100 100),Z621,Z621⟩,⟨Z1614,(R Z5741 u102 102),Z1614,Z1614⟩,⟨Z2731,(R Z6769 u28 28),Z2731,Z2731⟩,⟨Z3835,Z7274,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),(R Z5262 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z6016,Z1832,Z1832⟩,⟨Z3018,(R Z6861 u116 116),Z3018,Z3018⟩,⟨(R (R (R Z4374 u29 29) u93 93) u100 100),(R (R Z7472 u80 80) u116 116),(R (R (R Z4374 u29 29) u93 93) u100 100),(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨Z87,Z4936,(R Z7733 u28 28),Z87⟩,⟨Z1126,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1126,Z1126⟩,⟨(R u12 Z2257 12),Z6352,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3386,(R Z7043 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R Z5058 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z5653 u100 100) u102 102),Z1372,Z1372⟩,⟨(R Z2582 u58 58),Z6672,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3644,(R Z7150 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z667,(R (R Z5159 u84 84) u107 107),Z667,Z667⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),(R (R Z6791 u80 80) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3878,(R (R Z7305 u80 80) u116 116),Z3878,Z3878⟩⟩,⟨⟨(R Z913 u84 84),(R Z5288 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨(R u121 Z3059 121),(R Z6886 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R (R Z4406 u29 29) u93 93) u117 117),Z7506,(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R (R Z4406 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4973 u29 29) u93 93),(R (R Z7764 u28 28) u116 116),Z164⟩,⟨(R u71 Z1163 71),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2344,Z6424,Z2344,Z2344⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5092 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5675 u100 100) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2623,(R Z6729 u116 116),Z2623,Z2623⟩,⟨Z3713,(R (R Z7192 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z707 7),(R Z5210 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z5824 u117 117),Z1724,Z1724⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6812,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z4084,(R Z7393 u116 116),Z4084,Z4084⟩⟩,⟨⟨Z969,(R (R Z5425 u29 29) u93 93),Z969,Z969⟩,⟨(R u7 Z1995 7),Z6148,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6906,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4508 u100 100),(R Z7544 u116 116),(R Z4508 u100 100),(R Z4508 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4531 u102 102),(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨Z977,Z5435,Z977,Z977⟩,⟨(R u57 Z2089 57),Z6180,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),(R Z6922 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z194,(R Z4979 u100 100),Z7784,Z194⟩,⟨(R u71 Z1172 71),(R (R Z5549 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 Z2356 62),Z6448,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3488,(R Z7070 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5098 u84 84) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5682 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2635,Z6735,Z2635,Z2635⟩,⟨Z3733,(R (R Z7200 u80 80) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5222 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5834 u117 117),Z1758,Z1758⟩,⟨(R u57 Z2941 57),Z6818,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4104,(R (R Z7409 u80 80) u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4636 u117 117),Z7612,(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5467,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2162 u58 58),Z6244,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3257,Z6948,Z3257,Z3257⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5006 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u120 Z1223 120),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2423 u48 48),Z6524,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3527,Z7091,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5118 u84 84) u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1588,(R Z5716 u102 102),Z1588,Z1588⟩,⟨Z2674,(R Z6754 u28 28),Z2674,Z2674⟩,⟨Z3800,(R Z7251 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5247 u100 100) u102 102),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1791,Z5980,Z1791,Z1791⟩,⟨(R u121 Z2957 121),(R Z6842 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4212 u102 102),(R (R (R Z7451 u28 28) u80 80) u116 116),(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4915 u84 84),Z7674,(R u1 Z44 1)⟩,⟨Z1107,Z5508,Z1107,Z1107⟩,⟨Z2210,(R (R Z6312 u28 28) u80 80),Z2210,Z2210⟩,⟨Z3352,(R Z6998 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),Z5030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1355,(R Z5606 u102 102),Z1355,Z1355⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3608,(R Z7130 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z632,(R (R Z5143 u84 84) u102 102),Z632,Z632⟩,⟨Z1634,(R Z5753 u107 107),Z1634,Z1634⟩,⟨Z2741,(R Z6777 u116 116),Z2741,Z2741⟩,⟨Z3861,(R Z7281 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z864,Z5269,Z864,Z864⟩,⟨Z1842,Z6028,Z1842,Z1842⟩,⟨(R u57 Z3029 57),Z6868,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4383 u29 29) u93 93),(R (R Z7484 u80 80) u116 116),(R (R Z4383 u29 29) u93 93),(R (R Z4383 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4957 u107 107),(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5528 u29 29) u93 93) u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,Z6376,Z2295,Z2295⟩,⟨Z3428,(R Z7051 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z430 65),(R Z5063 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R (R (R Z5659 u100 100) u102 102) u117 117),Z1378,Z1378⟩,⟨Z2605,Z6713,Z2605,Z2605⟩,⟨Z3661,Z7159,Z3661,Z3661⟩⟩,⟨⟨Z684,(R Z5166 u84 84),Z684,Z684⟩,⟨(R u65 Z1694 65),(R Z5791 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,Z6798,Z2842,Z2842⟩,⟨Z3883,Z7347,Z3883,Z3883⟩⟩,⟨⟨Z926,Z5302,Z926,Z926⟩,⟨(R (R Z1923 u103 103) u117 117),Z6104,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4418 u29 29) u93 93),Z7515,(R (R Z4418 u29 29) u93 93),(R (R Z4418 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4554 u107 107),Z7584,(R u1 Z15 1)⟩,⟨Z986,(R (R Z5445 u100 100) u107 107),Z986,Z986⟩,⟨(R u121 Z2119 121),(R Z6196 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z6926,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4987 u117 117),Z7799,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R (R (R (R Z5555 u29 29) u93 93) u107 107) u117 117),Z1182,Z1182⟩,⟨(R u62 Z2368 62),Z6464,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3501,(R Z7074 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z531,(R (R (R (R Z5104 u29 29) u84 84) u93 93) u102 102),Z531,Z531⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5696 u100 100),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2656,Z6739,Z2656,Z2656⟩,⟨Z3754,(R Z7205 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u100 100),(R Z5859 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2945 57),Z6823,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4123 u84 84),(R Z7419 u80 80),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4706,Z7622,(R u65 Z31 65)⟩,⟨Z1077,(R Z5473 u107 107),Z1077,Z1077⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨(R Z3261 u128 128),Z6960,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z5013,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u112 Z2431 112),(R Z6544 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3545,Z7101,Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5125 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1600 u93 93),(R (R (R Z5721 u102 102) u107 107) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2681,Z6758,Z2681,Z2681⟩,⟨Z3806,Z7259,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z823 1),(R Z5252 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5996,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u121 Z2961 121),Z6850,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4245,(R Z7461 u80 80),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4922,(R Z7691 u28 28),(R u65 Z65 65)⟩,⟨Z1116,(R (R (R Z5512 u29 29) u93 93) u107 107),Z1116,Z1116⟩,⟨Z2244,(R Z6324 u80 80),Z2244,Z2244⟩,⟨Z3373,(R Z7007 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),Z5035,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1361,(R Z5619 u107 107),Z1361,Z1361⟩,⟨(R u121 Z2548 121),(R Z6622 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R (R Z7135 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5148 u84 84) u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5759 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u62 Z2780 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R Z7295 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u26 Z882 26),Z5275,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1874,Z6040,Z1874,Z1874⟩,⟨(R u57 Z3033 57),Z6873,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4390 u29 29) u93 93),(R Z7491 u28 28),(R (R Z4390 u29 29) u93 93),(R (R Z4390 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4962 u117 117),(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5533 u29 29) u93 93) u102 102) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2306,Z6400,Z2306,Z2306⟩,⟨Z3439,Z7056,Z3439,Z3439⟩⟩,⟨⟨(R u26 Z446 26),(R Z5068 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1388,(R Z5664 u100 100),Z1388,Z1388⟩,⟨Z2611,Z6717,Z2611,Z2611⟩,⟨Z3674,(R Z7168 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R Z699 u80 80),(R Z5171 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1701 65),(R Z5802 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2856 120),(R Z6804 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z4062,(R (R Z7360 u28 28) u116 116),Z4062,Z4062⟩⟩,⟨⟨Z943,(R Z5309 u117 117),Z943,Z943⟩,⟨Z1942,Z6116,Z1942,Z1942⟩,⟨(R (R Z3119 u116 116) u128 128),Z6897,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,⟨Z4465,(R Z7523 u28 28),Z4465,Z4465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4590 u107 107),(R Z7590 u28 28),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5450 u100 100) u117 117),Z1023,Z1023⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨Z3211,(R (R Z6936 u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4996 u100 100),Z7822,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,(R (R Z5561 u29 29) u93 93),Z1199,Z1199⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6484,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3509,(R Z7079 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5109 u29 29) u84 84) u93 93),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1563,(R Z5701 u100 100),Z1563,Z1563⟩,⟨(R Z2661 u116 116),Z6744,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3776,Z7216,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,Z5958,Z1767,Z1767⟩,⟨(R u121 Z2949 121),Z6830,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4141 u84 84) u100 100),(R Z7438 u80 80),(R (R Z4141 u84 84) u100 100),(R (R Z4141 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R Z4904 u84 84),(R Z7646 u28 28),Z35⟩,⟨Z1086,(R Z5480 u107 107),Z1086,Z1086⟩,⟨Z2183,Z6272,Z2183,Z2183⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),Z5019,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5592 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R (R Z6564 u28 28) u116 116),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3550,Z7112,Z3550,Z3550⟩⟩,⟨⟨Z599,(R (R Z5132 u84 84) u100 100),Z599,Z599⟩,⟨Z1604,(R (R Z5728 u102 102) u117 117),Z1604,Z1604⟩,⟨Z2722,Z6763,Z2722,Z2722⟩,⟨Z3825,Z7269,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z843 65),(R Z5257 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,Z6006,Z1826,Z1826⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6857,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4352,(R Z7468 u80 80),Z4352,Z4352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4928 u107 107),(R Z7703 u116 116),(R u65 Z69 65)⟩,⟨Z1123,(R (R Z5519 u29 29) u93 93),Z1123,Z1123⟩,⟨(R u12 Z2251 12),(R Z6340 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,(R Z7038 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),(R Z5052 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z5631,Z1368,Z1368⟩,⟨Z2576,Z6652,Z2576,Z2576⟩,⟨Z3620,(R Z7143 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z654,(R (R Z5153 u84 84) u117 117),Z654,Z654⟩,⟨Z1659,(R Z5764 u117 117),Z1659,Z1659⟩,⟨(R u62 Z2792 62),(R Z6787 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R Z7300 u80 80),Z3875,Z3875⟩⟩,⟨⟨Z909,(R Z5283 u107 107),Z909,Z909⟩,⟨Z1888,Z6056,Z1888,Z1888⟩,⟨(R u121 Z3048 121),(R Z6883 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4403 u29 29) u93 93),(R Z7499 u116 116),(R (R Z4403 u29 29) u93 93),(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4969 u29 29) u93 93),(R Z7756 u28 28),(R u12 Z158 12)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2316,(R Z6411 u28 28),Z2316,Z2316⟩,⟨Z3446,Z7060,Z3446,Z3446⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1392,(R Z5670 u100 100),Z1392,Z1392⟩,⟨Z2619,Z6724,Z2619,Z2619⟩,⟨Z3708,Z7184,Z3708,Z3708⟩⟩,⟨⟨Z703,(R Z5185 u84 84),Z703,Z703⟩,⟨Z1715,(R Z5810 u107 107),Z1715,Z1715⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6809,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R Z4076 u100 100),Z7385,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5420 u29 29) u93 93) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6132 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6902 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R (R Z4480 u100 100) u107 107),(R (R Z7529 u28 28) u116 116),(R (R Z4480 u100 100) u107 107),(R (R Z4480 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4603 u107 107),(R (R Z7595 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z1046,(R Z5456 u102 102),Z1046,Z1046⟩,⟨(R Z2157 u58 58),(R Z6228 u116 116),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3232 u64 64),(R Z6940 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z269,(R Z5001 u100 100),Z7841,Z269⟩,⟨(R Z1207 u56 56),(R (R Z5572 u29 29) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2412,Z6500,Z2412,Z2412⟩,⟨Z3521,(R Z7085 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1579 u29 29),(R Z5709 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2665,(R Z6749 u80 80),Z2665,Z2665⟩,⟨Z3783,Z7232,Z3783,Z3783⟩⟩,⟨⟨(R u12 Z759 12),Z5239,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1779,Z5964,Z1779,Z1779⟩,⟨(R u121 Z2953 121),(R Z6837 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4184 u84 84),(R (R Z7446 u28 28) u80 80),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4910 u84 84) u102 102),(R Z7658 u116 116),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),Z5487,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2188,(R Z6296 u80 80),Z2188,Z2188⟩,⟨Z3328,Z6988,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),(R Z5024 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5597 u100 100),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),Z6578,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7124,Z3568,Z3568⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z5138 u84 84) u102 102),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5742 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2732,Z6772,Z2732,Z2732⟩,⟨Z3854,Z7275,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5264 u102 102) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨(R u57 Z3019 57),Z6863,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4375 u29 29) u93 93) u100 100),(R Z7475 u80 80),(R (R (R Z4375 u29 29) u93 93) u100 100),(R (R (R Z4375 u29 29) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4952 u29 29) u93 93),(R Z7734 u28 28),Z88⟩,⟨Z1127,(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),Z1127,Z1127⟩,⟨(R u12 Z2258 12),Z6356,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R (R (R Z5654 u100 100) u102 102) u107 107),Z1373,Z1373⟩,⟨(R Z2584 u58 58),(R Z6694 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3645,Z7152,Z3645,Z3645⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5160 u84 84) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1674 1),(R Z5775 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2825,Z6793,Z2825,Z2825⟩,⟨Z3879,Z7309,Z3879,Z3879⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5290,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6080,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z3069 u107 107),Z6887,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R (R Z4407 u29 29) u93 93) u117 117),Z7508,(R (R (R Z4407 u29 29) u93 93) u117 117),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4974 u29 29) u93 93),(R (R Z7766 u28 28) u116 116),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5543 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2345,Z6426,Z2345,Z2345⟩,⟨Z3470,Z7065,Z3470,Z3470⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5093 u84 84) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2626,Z6731,Z2626,Z2626⟩,⟨Z3715,(R Z7194 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z710 7),(R Z5211 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z5826,Z1726,Z1726⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6814,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4088 u107 107),(R Z7398 u80 80),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z971,(R (R Z5426 u29 29) u93 93),Z971,Z971⟩,⟨(R u7 Z1996 7),Z6160,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6911,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4510 u100 100),Z7548,(R Z4510 u100 100),(R Z4510 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4539 u102 102) u117 117),Z7579,(R u1 Z7 1)⟩,⟨Z980,(R Z5439 u117 117),Z980,Z980⟩,⟨(R u57 Z2095 57),Z6184,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),Z6923,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4981,(R Z7785 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5550 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2358 62),Z6452,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3491,(R Z7071 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z493,(R Z5101 u84 84),Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z5685 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2637,Z6736,Z2637,Z2637⟩,⟨Z3737,Z7202,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5837,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2942 57),(R Z6819 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4105 u117 117),(R Z7412 u80 80),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4644,(R Z7616 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5468,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2164,Z6248,Z2164,Z2164⟩,⟨(R Z3258 u128 128),Z6953,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5008 u102 102) u117 117),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5579 u29 29) u93 93),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2425 u48 48),(R Z6528 u116 116),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3528,(R Z7093 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z559 12),(R Z5119 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1589,(R (R Z5717 u102 102) u107 107),Z1589,Z1589⟩,⟨Z2675,Z6755,Z2675,Z2675⟩,⟨Z3801,(R Z7253 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z811,(R Z5248 u100 100),Z811,Z811⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5984,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2958 121),(R Z6844 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4218 u107 107),(R Z7455 u80 80),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4916 u84 84),Z7675,(R u65 Z62 65)⟩,⟨Z1108,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1108,Z1108⟩,⟨Z2212,(R Z6316 u80 80),Z2212,Z2212⟩,⟨Z3353,(R (R Z6999 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),Z5031,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R Z5608 u107 107),Z1358,Z1358⟩,⟨(R u121 Z2541 121),Z6608,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,(R Z7131 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5144 u84 84) u102 102) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1637,(R Z5755 u107 107),Z1637,Z1637⟩,⟨Z2744,(R Z6779 u80 80),Z2744,Z2744⟩,⟨Z3862,Z7282,Z3862,Z3862⟩⟩,⟨⟨(R u26 Z875 26),Z5271,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1844 u40 40),Z6030,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z3030 57),Z6870,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4384 u29 29) u93 93),(R (R Z7486 u80 80) u116 116),(R (R Z4384 u29 29) u93 93),(R (R Z4384 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4958,(R Z7742 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2297,Z6380,Z2297,Z2297⟩,⟨Z3430,(R Z7053 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5064 u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R (R Z5661 u100 100) u102 102),Z1379,Z1379⟩,⟨(R Z2607 u116 116),Z6714,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3663,Z7160,Z3663,Z3663⟩⟩,⟨⟨Z686,(R Z5167 u84 84),Z686,Z686⟩,⟨(R u65 Z1695 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2848 u56 56),Z6799,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4052 u84 84),(R Z7355 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z938,(R Z5303 u117 117),Z938,Z938⟩,⟨Z1931,Z6107,Z1931,Z1931⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6892,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4420 u29 29) u93 93),Z7516,(R (R Z4420 u29 29) u93 93),(R (R Z4420 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4568,(R Z7586 u116 116),(R u1 Z16 1)⟩,⟨Z989,(R Z5446 u100 100),Z989,Z989⟩,⟨(R u121 Z2126 121),Z6200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z6928,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4991 u100 100) u102 102),(R Z7801 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1187,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1187,Z1187⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6468,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3503,(R Z7075 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5105 u29 29) u84 84) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,(R Z5697 u100 100),Z1553,Z1553⟩,⟨Z2657,Z6740,Z2657,Z2657⟩,⟨Z3756,Z7207,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5227 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u102 102),Z5868,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2946 57),Z6825,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4124 u84 84),(R (R Z7421 u80 80) u116 116),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4707,Z7637,(R u65 Z32 65)⟩,⟨Z1079,(R Z5475 u107 107),Z1079,Z1079⟩,⟨Z2173,Z6264,Z2173,Z2173⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z305 7),Z5015,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5586 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u112 Z2437 112),(R Z6548 u28 28),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3546,(R Z7105 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R (R Z5127 u84 84) u100 100) u102 102),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1601 u93 93),(R (R Z5723 u102 102) u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2682,Z6760,Z2682,Z2682⟩,⟨Z3820,Z7261,Z3820,Z3820⟩⟩,⟨⟨(R u1 Z828 1),(R Z5253 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1820,Z5998,Z1820,Z1820⟩,⟨(R u121 Z2962 121),Z6852,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4248,(R Z7462 u80 80),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4925 u100 100),(R Z7693 u28 28),(R u65 Z66 65)⟩,⟨Z1118,(R (R Z5513 u29 29) u93 93),Z1118,Z1118⟩,⟨Z2245,(R Z6326 u80 80),Z2245,Z2245⟩,⟨Z3375,Z7018,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z342 7),(R Z5043 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z5626,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2556 u117 117),Z6632,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,(R Z7136 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z651 u93 93),(R Z5149 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5760 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u62 Z2781 62),(R Z6784 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R (R Z7297 u28 28) u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u26 Z884 26),(R Z5277 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1876,(R Z6044 u80 80),Z1876,Z1876⟩,⟨(R u57 Z3034 57),Z6878,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4392 u29 29) u93 93),Z7494,(R (R Z4392 u29 29) u93 93),(R (R Z4392 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4966 u29 29) u93 93),(R Z7747 u28 28),Z141⟩,⟨(R u7 Z1145 7),(R (R (R Z5534 u29 29) u93 93) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2308,Z6404,Z2308,Z2308⟩,⟨Z3441,Z7057,Z3441,Z3441⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z5069 u84 84) u117 117),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1389,(R Z5666 u100 100),Z1389,Z1389⟩,⟨(R Z2612 u116 116),Z6718,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3675,(R Z7170 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z700 u80 80),(R Z5178 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5803 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2858 120),Z6806,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4064,Z7364,Z4064,Z4064⟩⟩,⟨⟨Z958,Z5312,Z958,Z958⟩,⟨(R Z1945 u40 40),Z6120,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z3120 u128 128),Z6898,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4467,(R Z7524 u28 28),Z4467,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4592 u107 107),(R Z7591 u28 28),(R u65 Z20 65)⟩,⟨Z1024,(R Z5452 u100 100),Z1024,Z1024⟩,⟨Z2141,Z6212,Z2141,Z2141⟩,⟨Z3229,(R Z6937 u80 80),Z3229,Z3229⟩⟩,⟨⟨Z247,(R Z4997 u100 100),(R Z7828 u116 116),Z247⟩,⟨Z1203,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1203,Z1203⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6488 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3512,(R (R Z7080 u80 80) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1574 u29 29),(R (R Z5703 u100 100) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2662 u116 116),Z6745,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3778,(R Z7217 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5233 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,Z5959,Z1768,Z1768⟩,⟨(R u121 Z2950 121),Z6832,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7440 u80 80),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4906 u84 84),(R Z7648 u28 28),(R u1 Z36 1)⟩,⟨Z1088,Z5482,Z1088,Z1088⟩,⟨Z2185,Z6284,Z2185,Z2185⟩,⟨Z3322,Z6978,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z317 7),Z5020,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5593 u100 100),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z6568 u28 28),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3563,Z7114,Z3563,Z3563⟩⟩,⟨⟨Z606,(R (R Z5133 u84 84) u100 100),Z606,Z606⟩,⟨(R Z1605 u93 93),(R Z5730 u102 102),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2723,(R Z6764 u80 80),Z2723,Z2723⟩,⟨Z3830,(R Z7270 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),(R Z5258 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,Z6008,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6859,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4371 u29 29) u93 93),(R Z7470 u80 80),(R (R Z4371 u29 29) u93 93),(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4929,(R Z7716 u116 116),(R u65 Z70 65)⟩,⟨Z1124,(R (R Z5520 u29 29) u93 93),Z1124,Z1124⟩,⟨(R u12 Z2252 12),(R (R Z6344 u80 80) u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,Z7040,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z404 1),(R Z5053 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1369,(R Z5648 u117 117),Z1369,Z1369⟩,⟨Z2579,Z6664,Z2579,Z2579⟩,⟨Z3633,Z7145,Z3633,Z3633⟩⟩,⟨⟨Z657,(R Z5156 u84 84),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6789 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3876,(R Z7301 u80 80),Z3876,Z3876⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5286,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z6060,Z1893,Z1893⟩,⟨(R u121 Z3055 121),Z6884,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4404 u29 29) u93 93),Z7501,(R (R Z4404 u29 29) u93 93),(R (R Z4404 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z4970 u29 29) u93 93) u107 107),(R (R Z7757 u28 28) u116 116),(R u12 Z159 12)⟩,⟨(R u71 Z1158 71),(R (R (R Z5540 u29 29) u93 93) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,(R Z6412 u28 28),Z2334,Z2334⟩,⟨Z3447,Z7061,Z3447,Z3447⟩⟩,⟨⟨Z473,(R (R Z5090 u84 84) u100 100),Z473,Z473⟩,⟨Z1393,(R Z5671 u100 100),Z1393,Z1393⟩,⟨Z2620,Z6725,Z2620,Z2620⟩,⟨Z3710,(R Z7188 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R Z704 u80 80),(R Z5186 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1718,(R (R Z5812 u107 107) u117 117),Z1718,Z1718⟩,⟨(R u120 Z2908 120),Z6810,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4080 u102 102),(R Z7386 u116 116),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5422 u29 29) u93 93) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z6136,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6903,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4484 u100 100),(R Z7530 u28 28),(R Z4484 u100 100),(R Z4484 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4614 u107 107),(R Z7596 u28 28),(R u65 Z24 65)⟩,⟨(R Z1047 u29 29),(R Z5458 u102 102),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2159 u58 58),Z6232,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3233 u64 64),(R Z6942 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z270,(R Z5002 u102 102),(R Z7842 u116 116),Z270⟩,⟨Z1210,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1210,Z1210⟩,⟨Z2413,Z6508,Z2413,Z2413⟩,⟨Z3522,Z7087,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5115 u84 84) u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1584,(R Z5711 u102 102),Z1584,Z1584⟩,⟨Z2668,Z6750,Z2668,Z2668⟩,⟨Z3784,Z7242,Z3784,Z3784⟩⟩,⟨⟨(R u12 Z769 12),Z5241,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1787,Z5968,Z1787,Z1787⟩,⟨(R u121 Z2954 121),(R Z6839 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4199 u29 29) u93 93),(R (R Z7447 u28 28) u80 80),(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4911 u84 84),Z7661,(R u1 Z40 1)⟩,⟨Z1103,(R Z5495 u117 117),Z1103,Z1103⟩,⟨Z2198,(R Z6300 u80 80),Z2198,Z2198⟩,⟨Z3337,(R Z6990 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5025 u107 107) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5598 u102 102),Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z6580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7126 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5748 u102 102) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6773,Z2735,Z2735⟩,⟨Z3858,(R Z7276 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z853 65),(R Z5266 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z6022 u116 116),Z1834,Z1834⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4376 u29 29) u93 93) u100 100),(R Z7476 u80 80),(R (R (R Z4376 u29 29) u93 93) u100 100),(R (R (R Z4376 u29 29) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4954 u100 100),(R Z7735 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1128,Z1128⟩,⟨(R u12 Z2262 12),Z6360,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,Z7047,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z5060 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5655 u100 100) u102 102),Z1375,Z1375⟩,⟨(R Z2585 u58 58),(R Z6704 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3649,Z7154,Z3649,Z3649⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1675 1),Z5782,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2836,Z6794,Z2836,Z2836⟩,⟨Z3880,(R Z7322 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R Z915 u90 90),Z5298,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z6092,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨Z3071,Z6888,Z3071,Z3071⟩,⟨(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z7510 u116 116),(R (R (R Z4408 u29 29) u93 93) u117 117),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z4975 u29 29) u93 93) u117 117),(R (R Z7768 u28 28) u116 116),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u71 Z1167 71),(R (R Z5545 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2346,Z6428,Z2346,Z2346⟩,⟨Z3471,(R Z7066 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5094 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5678 u100 100) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2631,Z6732,Z2631,Z2631⟩,⟨Z3716,(R Z7195 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z713 7),(R Z5213 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z5828 u117 117),Z1729,Z1729⟩,⟨(R u57 Z2938 57),Z6815,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4092,(R Z7403 u80 80),Z4092,Z4092⟩⟩,⟨⟨Z973,(R (R (R Z5427 u29 29) u93 93) u117 117),Z973,Z973⟩,⟨(R u7 Z1997 7),Z6168,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3182 62),Z6913,(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R Z4516 u102 102),(R Z7550 u116 116),(R Z4516 u102 102),(R Z4516 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33005 ok33005)
