import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s20913 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 954865382698156090) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1531963) (lf 7674737322161552801800) (lf 1531963) (lf 1531963)) (lf 201219084509286) (lf 1117015862219309152)) (node (node (lf 11879456909) (lf 1026930672914874440) (lf 11879456909) (lf 11879456909)) (node (lf 8412670170696942895236) (lf 107764488814660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1007725) (lf 94563771711528)) (node (node (lf 12013838499) (lf 136347898544214) (lf 12013838499) (lf 12013838499)) (node (lf 15101206729) (lf 936856486981271620) (lf 15101206729) (lf 15101206729)) (lf 3522881) (lf 125352782102568)) (node (node (lf 97318390292621) (lf 16443031590) (lf 97318390292621) (lf 97318390292621)) (lf 15101296848) (lf 3408255) (lf 1116987273641803820))) (node (node (node (lf 1409359877) (lf 9150620990736868098106) (lf 1409359877) (lf 1409359877)) (node (lf 12953559197) (lf 972878683977744396) (lf 12953559197) (lf 12953559197)) (lf 811059) (lf 7379517370382741323804)) (node (node (lf 1946329107) (lf 1117002667207360584) (lf 1946329107) (lf 1946329107)) (node (lf 48933703852103) (lf 114362363281476) (lf 48933703852103) (lf 48933703852103)) (lf 3416479) (lf 864793387331960872)) (node (node (lf 125905692565637) (lf 8486529217773582450784) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531270608053633044) (lf 7969903274725300846660) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3359063) (lf 8486340038001930223660)) (node (node (lf 16040583343) (lf 1103489671985922086) (lf 16040583343) (lf 16040583343)) (lf 1876069) (lf 136348502523944) (lf 9150485880549023481910))) (node (node (node (lf 1237127) (lf 1026926274868330560) (lf 1237127) (lf 1237127)) (node (lf 106115691389105) (lf 7969876226739257507860) (lf 106115691389105) (lf 106115691389105)) (lf 2040053) (lf 9150485866255372320796)) (node (node (lf 14563860617) (lf 1008922871877861460) (lf 14563860617) (lf 14563860617)) (node (lf 14564335817) (lf 972878685588357156) (lf 14564335817) (lf 14564335817)) (lf 3408169) (lf 109956934729768)) (node (node (lf 8486322024707295297670) (lf 126452293779558) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287348809) (lf 3424615) (lf 900814491930394668)) (node (node (lf 12282388643) (lf 81372987424776) (lf 12282388643) (lf 12282388643)) (lf 13208400242012121219110) (lf 102263910383674) (lf 100064014549046))) (node (node (node (lf 95118293049477) (lf 1116998269160849472) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235375299) (lf 107764488781892) (lf 15235375299) (lf 15235375299)) (lf 16577781943) (lf 8412724189696705167388)) (node (node (lf 156132597465100) (lf 136347495645270) (lf 156132597465100) (lf 156132597465100)) (node (lf 1495254455284219916) (lf 8781623047872106397734) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 3522869) (lf 126450683002920)) (node (node (lf 837765199746654346) (lf 1103472078054785036) (lf 837765199746654346) (lf 837765199746654346)) (lf 1117015867454554312) (lf 3424633) (lf 1035922479141044268)) (node (node (lf 135802102669463) (lf 118756383326216) (lf 135802102669463) (lf 135802102669463)) (lf 109412288176133265261609002) (lf 109960223506504) (lf 1116992771602710582)))) (node (node (node (node (lf 1335429) (lf 1116994970223034426) (lf 1335429) (lf 1335429)) (node (lf 105015911276715) (lf 765696608443908108) (lf 105015911276715) (lf 105015911276715)) (lf 1941713) (lf 774704900767809564)) (node (node (lf 14027202705) (lf 8486511190180933402696) (lf 14027202705) (lf 14027202705)) (node (lf 56630687899719) (lf 12349374500) (lf 56630687899719) (lf 56630687899719)) (lf 2056381) (lf 1035922479140667432)) (node (node (lf 15235080355) (lf 1117015860944044122) (lf 15235080355) (lf 15235080355)) (node (lf 1008921229322158224) (lf 936859785516154954) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3342663) (lf 8456585256)) (node (node (lf 8707709976289488486564) (lf 16443277380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6913040483) (lf 85771235426332) (lf 8264979114614571089974))) (node (node (node (lf 9463472261) (lf 7822320312737077985344) (lf 9463472261) (lf 9463472261)) (node (lf 106115691372719) (lf 7969876222341210996748) (lf 106115691372719) (lf 106115691372719)) (lf 2007267) (lf 8412535038512355262492)) (node (node (lf 10537312403) (lf 1035944469373567060) (lf 10537312403) (lf 10537312403)) (node (lf 44535120437257) (lf 7231871364596804927524) (lf 44535120437257) (lf 44535120437257)) (lf 3383707) (lf 1008908577555300392)) (node (node (lf 125355399856260) (lf 1035951066711900256) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510330671253) (lf 8781623065464292442182) (lf 121510330671253) (lf 121510330671253)) (lf 3318163) (lf 864785692495446060)) (node (node (lf 11879702701) (lf 16443228344) (lf 11879702701) (lf 11879702701)) (lf 1603340847750594596) (lf 900814492534374444) (lf 8265096208204882935862))) (node (node (node (lf 145138219294724) (lf 1026926274868363328) (lf 145138219294724) (lf 145138219294724)) (node (lf 106115624272048) (lf 1261718) (lf 106115624272048) (lf 106115624272048)) (lf 8523817079) (lf 9150539909450900865052)) (node (node (lf 14564139157) (lf 1026937270387376212) (lf 14564139157) (lf 14564139157)) (node (lf 7181393995) (lf 8781532974780047196196) (lf 7181393995) (lf 7181393995)) (lf 3195179) (lf 109959619084328)) (node (node (lf 26940786647049) (lf 134704670924888) (lf 26940786647049) (lf 26940786647049)) (lf 66526963769429) (lf 3441003) (lf 8486457131592242069548)) (node (node (lf 837769598262853778) (lf 7674512142180183867400) (lf 837769598262853778) (lf 837769598262853778)) (lf 15503777959) (lf 1035933476472012864) (lf 1116992771199811638))) (node (node (node (lf 774704907479523466) (lf 8486457146985404858440) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 5704851525) (lf 972886381230227526) (lf 5704851525) (lf 5704851525)) (lf 25233924214) (lf 8486529180390187106332)) (node (node (lf 103914386137229) (lf 123152416637014) (lf 103914386137229) (lf 103914386137229)) (node (lf 14027448519) (lf 891813893100847152) (lf 14027448519) (lf 14027448519)) (lf 3473719) (lf 123151745499176)) (node (node (lf 26941055131685) (lf 1130493676355878932) (lf 26941055131685) (lf 26941055131685)) (lf 14832803997) (lf 3539321) (lf 8412724198492798189612)) (node (node (lf 135802505322647) (lf 104465953783816) (lf 135802505322647) (lf 135802505322647)) (lf 1941613) (lf 1008922874092453972) (lf 8265006138411358617658)))) (node (node (node (node (lf 1597575) (lf 1116994970223067194) (lf 1597575) (lf 1597575)) (node (lf 9224227824150620029098) (lf 7231862344203410636812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1007735) (lf 85769020833820)) (node (node (lf 14161191059) (lf 8486529204579442917448) (lf 14161191059) (lf 14161191059)) (node (lf 8486430125394151096454) (lf 118759067680816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941725) (lf 100061329932328)) (node (node (lf 1351717) (lf 1117018059967332442) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 936856487383924804) (lf 6107619411) (lf 6107619411)) (lf 3490125) (lf 819749696221659180)) (node (node (lf 8707709976289488437388) (lf 134702523777060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6913024067) (lf 100064618266664) (lf 864791190053584950))) (node (node (node (lf 10000375941) (lf 954868680159297600) (lf 10000375941) (lf 10000375941)) (node (lf 105565935583406) (lf 108861583835156) (lf 105565935583406) (lf 105565935583406)) (lf 2023603) (lf 837755298369716252)) (node (node (lf 14295474325) (lf 1008922871206723668) (lf 14295474325) (lf 14295474325)) (node (lf 12101460473106039078920) (lf 828759099465662500) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3244301) (lf 105558888153128)) (node (node (lf 56628540153895) (lf 123153758896224) (lf 56628540153895) (lf 56628540153895)) (lf 9003002017000365523092) (lf 3375461) (lf 864785693569187884)) (node (node (lf 11879686289) (lf 134704671473752) (lf 11879686289) (lf 11879686289)) (lf 15369789637) (lf 837769595577647158) (lf 9150539923744552026166))) (node (node (node (lf 1155211) (lf 8412724209487914467392) (lf 1155211) (lf 1155211)) (node (lf 13356277955) (lf 11812388912) (lf 13356277955) (lf 13356277955)) (lf 8523800679) (lf 1035913683047989276)) (node (node (lf 118759605059732) (lf 1035944470984310868) (lf 118759605059732) (lf 118759605059732)) (node (lf 5436432453) (lf 7231916401692590342182) (lf 5436432453) (lf 5436432453)) (lf 3457325) (lf 1026937269984591912)) (node (node (lf 1400875) (lf 1103472077786349576) (lf 1400875) (lf 1400875)) (lf 136904298930389) (lf 3482023) (lf 94564040491052)) (node (node (lf 169328146415636) (lf 891795198718820360) (lf 169328146415636) (lf 169328146415636)) (lf 2040039) (lf 109960223178824) (lf 1008906379203444790))) (node (node (node (lf 1433745) (lf 109957203279944) (lf 1433745) (lf 1433745)) (node (lf 117111478853827) (lf 1556634) (lf 117111478853827) (lf 117111478853827)) (lf 16712130745) (lf 1035913683316555804)) (node (node (lf 990895282651873428) (lf 125351439925334) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16040714439) (lf 7969876242132420296752) (lf 16040714439) (lf 16040714439)) (lf 3440955) (lf 8456454184)) (node (node (lf 26941055082509) (lf 2056342) (lf 26941055082509) (lf 26941055082509)) (lf 8523620439) (lf 3391869) (lf 1008900882987483180)) (node (node (lf 9076626847213796245654) (lf 972878683709308936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 893029) (lf 123154362794070) (lf 900822185827434554)))) (node (node (node (node (lf 1597587) (lf 1008908578226700346) (lf 1597587) (lf 1597587)) (node (lf 12953559227) (lf 7969786150348663422988) (lf 12953559227) (lf 12953559227)) (lf 1007715) (lf 8412490002516081475612)) (node (node (lf 12013756563) (lf 9150620998433449492552) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 14497022040) (lf 1646665) (lf 1646665)) (lf 1720444884832141422) (lf 1035927976698888232)) (node (node (lf 6778363941) (lf 126452293746778) (lf 6778363941) (lf 6778363941)) (node (lf 1744981) (lf 972888582937837642) (lf 1744981) (lf 1744981)) (lf 3424597) (lf 819749697295401004)) (node (node (lf 11745452199) (lf 1103489671851704356) (lf 11745452199) (lf 11745452199)) (lf 15369789603) (lf 116557292929064) (lf 8265042165009354391606))) (node (node (node (lf 13221666949) (lf 954868681233039424) (lf 13221666949) (lf 13221666949)) (node (lf 21475369008) (lf 882806691967041556) (lf 21475369008) (lf 21475369008)) (lf 1859795) (lf 8412580074508629049372)) (node (node (lf 100065692762246) (lf 1117009263874228308) (lf 100065692762246) (lf 100065692762246)) (node (lf 114912455614601) (lf 7969786163542802956324) (lf 114912455614601) (lf 114912455614601)) (lf 3522845) (lf 1035933474257109032)) (node (node (lf 819750800901554310) (lf 1035953267077333092) (lf 819750800901554310) (lf 819750800901554310)) (lf 1777753) (lf 3506533) (lf 900814489514475564)) (node (node (lf 450611) (lf 1103496271203270726) (lf 450611) (lf 450611)) (lf 9003074083391570215076) (lf 900822189115768890) (lf 1026920777310191670))) (node (node (node (lf 1155085) (lf 9150611986836148224064) (lf 1155085) (lf 1155085)) (node (lf 13624729795) (lf 13288783942) (lf 13624729795) (lf 13624729795)) (lf 7986798647) (lf 1008892084881145884)) (node (node (lf 85772310036618) (lf 123151745499222) (lf 85772310036618) (lf 85772310036618)) (node (lf 7315480589) (lf 972881984257458214) (lf 7315480589) (lf 7315480589)) (lf 3391797) (lf 116556688949288)) (node (node (lf 96218878664867) (lf 1103492968507588616) (lf 96218878664867) (lf 96218878664867)) (lf 16711885013) (lf 3506547) (lf 1116987273641639980)) (node (node (lf 170432221601842) (lf 12349145096) (lf 170432221601842) (lf 170432221601842)) (lf 2040009) (lf 1035937874518523976) (lf 1026920777712959542))) (node (node (node (lf 1695879) (lf 109958277021768) (lf 1695879) (lf 1695879)) (node (lf 125908377182341) (lf 765702106941571108) (lf 125908377182341) (lf 125908377182341)) (lf 1007723) (lf 1116978477951549468)) (node (node (lf 2617548835) (lf 1117019159478976598) (lf 2617548835) (lf 2617548835)) (node (lf 184724396580936) (lf 114361961480272) (lf 184724396580936) (lf 184724396580936)) (lf 3375425) (lf 1117015860944044072)) (node (node (lf 11068532859376786292772) (lf 134704671146072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 193520556769360) (lf 3506557) (lf 1026915281496997932)) (node (node (lf 136902151184567) (lf 972881982244192264) (lf 136902151184567) (lf 136902151184567)) (lf 1941677) (lf 9060728922) (lf 900822188511789114))))) (node (node (node (node (node (lf 1106053) (lf 9150539925943575281722) (lf 1106053) (lf 1106053)) (node (lf 172631513325618) (lf 7969885227341442498568) (lf 172631513325618) (lf 172631513325618)) (lf 131407076245678) (lf 123154363039840)) (node (node (lf 14026940557) (lf 109958277054536) (lf 14026940557) (lf 14026940557)) (node (lf 1026937276495052932) (lf 108864000442438) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 25502367852) (lf 94564040146984)) (node (node (lf 15235063971) (lf 1026943867054456922) (lf 15235063971) (lf 15235063971)) (node (lf 123709085524113) (lf 972885284000301124) (lf 123709085524113) (lf 123709085524113)) (lf 3547567) (lf 126450951569448)) (node (node (lf 95119232770189) (lf 16443113520) (lf 95119232770189) (lf 95119232770189)) (lf 15101264080) (lf 3441023) (lf 94566456573996))) (node (node (node (lf 2483101701) (lf 1116994970223198266) (lf 2483101701) (lf 2483101701)) (node (lf 12684992669) (lf 1071957875780075532) (lf 12684992669) (lf 12684992669)) (lf 679987) (lf 7822239228152575868956)) (node (node (lf 5704425491) (lf 116554273046612) (lf 5704425491) (lf 5704425491)) (node (lf 44535120453641) (lf 114362497499206) (lf 44535120453641) (lf 44535120453641)) (lf 3449251) (lf 954865381221548072)) (node (node (lf 94569074278532) (lf 1026943867457142880) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522401300) (lf 7969930296323065118788) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3359067) (lf 837764095804915756)) (node (node (lf 1450033) (lf 1103496269055787046) (lf 1450033) (lf 1450033)) (lf 55531981545509) (lf 136348770959400) (lf 900819989488533558))) (node (node (node (lf 1368199) (lf 105560230510656) (lf 1368199) (lf 1368199)) (node (lf 869299194305118384) (lf 7674737328758622568468) (lf 869299194305118384) (lf 869299194305118384)) (lf 2007269) (lf 900805695837372444)) (node (node (lf 14564139159) (lf 9150593983432754987092) (lf 14564139159) (lf 14564139159)) (node (lf 14027399305) (lf 1071957877390688292) (lf 14027399305) (lf 14027399305)) (lf 3424553) (lf 109957203165224)) (node (node (lf 26940786663461) (lf 1117019159881777254) (lf 26940786663461) (lf 26940786663461)) (lf 66526963769431) (lf 3457383) (lf 954857684774584364)) (node (node (lf 12282388627) (lf 828743704423596040) (lf 12282388627) (lf 12282388627)) (lf 13208400238163494748198) (lf 1116994971498381370) (lf 1008906378532306998))) (node (node (node (lf 6346382602072256233604) (lf 954873077937373256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8338874188302428700867) (lf 891820488425783364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136356019617974) (lf 8486511165991677591580)) (node (node (lf 86322065875085) (lf 8456454230) (lf 86322065875085) (lf 86322065875085)) (node (lf 1495254454881517580) (lf 7969786166841337839658) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3359031) (lf 7114244136)) (node (node (lf 837764100167843978) (lf 1103489670241091596) (lf 837764100167843978) (lf 837764100167843978)) (lf 1558312547387064394) (lf 3449251) (lf 94565114265644)) (node (node (lf 105015642841255) (lf 828752500516749320) (lf 105015642841255) (lf 105015642841255)) (lf 109412288176133265261412394) (lf 116557292945492) (lf 7379562422871689527354)))) (node (node (node (node (lf 1597573) (lf 1008908577555562554) (lf 1597573) (lf 1597573)) (node (lf 105015911276699) (lf 792718206208180236) (lf 105015911276699) (lf 105015911276699)) (lf 1941681) (lf 85767678656540)) (node (node (lf 10134659219) (lf 1008916274808094792) (lf 10134659219) (lf 10134659219)) (node (lf 1468220762355195970) (lf 118758262374436) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2007277) (lf 1116987273641295912)) (node (node (lf 12013887651) (lf 123153758814298) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 972888582535184458) (lf 1728595) (lf 1728595)) (lf 3457353) (lf 136347898544168)) (node (node (lf 8707655931444491223180) (lf 16443293766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7181475939) (lf 837755301926486044) (lf 837769593363054646))) (node (node (node (lf 10000343173) (lf 900825484362317888) (lf 10000343173) (lf 10000343173)) (node (lf 105015911309487) (lf 882788000269369364) (lf 105015911309487) (lf 105015911309487)) (lf 2007219) (lf 819740901202378780)) (node (node (lf 14295408787) (lf 116555346788436) (lf 14295408787) (lf 14295408787)) (node (lf 48933166948361) (lf 7969741127546529169444) (lf 48933166948361) (lf 48933166948361)) (lf 3178761) (lf 1116994970222805032)) (node (node (lf 1026915284114751620) (lf 9150621011627589025888) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9003002018649834406084) (lf 3440993) (lf 8265006130714777223212)) (node (node (lf 12953460911) (lf 134703463465030) (lf 12953460911) (lf 12953460911)) (lf 1603336999258325028) (lf 900814492802809900) (lf 8412670160794827784246))) (node (node (node (lf 145140366778372) (lf 105560230543424) (lf 145140366778372) (lf 145140366778372)) (node (lf 106115490054320) (lf 12349292694) (lf 106115490054320) (lf 106115490054320)) (lf 8121147495) (lf 85767947468828)) (node (node (lf 14564139145) (lf 9150611997831264501844) (lf 14564139145) (lf 14564139145)) (node (lf 13826089098) (lf 7969885242734605287460) (lf 13826089098) (lf 13826089098)) (lf 3244331) (lf 116554004594728)) (node (node (lf 1333091880732508196) (lf 1103458883646619656) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 66526426865737) (lf 3457387) (lf 954857686116761644)) (node (node (lf 3422855189) (lf 7969660047360073564168) (lf 3422855189) (lf 3422855189)) (lf 9076870067985174806694) (lf 1116998269764829248) (lf 100064014581814))) (node (node (node (lf 774704907278172292) (lf 954873079279550536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6778593349) (lf 972891878788366416) (lf 6778593349) (lf 6778593349)) (lf 206716307161176) (lf 1026906484061798428)) (node (node (lf 121506572181645) (lf 1117015860944044118) (lf 121506572181645) (lf 121506572181645)) (node (lf 16040730831) (lf 972878686393663536) (lf 16040730831) (lf 16040730831)) (lf 3522871) (lf 125351037190184)) (node (node (lf 26941055131661) (lf 1103496267847827476) (lf 26941055131661) (lf 26941055131661)) (lf 123160135106716) (lf 3187075) (lf 8486511174787770613804)) (node (node (lf 7010591510958326464662) (lf 882806691161735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315742821) (lf 1117009264881107028) (lf 864793390150582330)))) (node (node (node (node (lf 1204363) (lf 102263037837370) (lf 1204363) (lf 1204363)) (node (lf 9224227824150620029082) (lf 7969732107153134878732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 974947) (lf 1116978477548240924)) (node (node (lf 10403111059) (lf 1026930673317609544) (lf 10403111059) (lf 10403111059)) (node (lf 1035937878814244998) (lf 13154844740) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941693) (lf 100061598367784)) (node (node (lf 3020234789) (lf 125352782102618) (lf 3020234789) (lf 3020234789)) (node (lf 14295916739) (lf 972885284402954308) (lf 14295916739) (lf 14295916739)) (lf 3244369) (lf 8264961094718503436332)) (node (node (lf 11879702699) (lf 101166076616740) (lf 11879702699) (lf 11879702699)) (lf 6913024035) (lf 102263909990440) (lf 8412580088802280210486))) (node (node (node (lf 11074117765) (lf 8265096213702441074752) (lf 11074117765) (lf 11074117765)) (node (lf 105565935550638) (lf 118757188632596) (lf 105565935550638) (lf 105565935550638)) (lf 2056419) (lf 837755299711893532)) (node (node (lf 14295408773) (lf 1026937269984641108) (lf 14295408773) (lf 14295408773)) (node (lf 13490512069) (lf 855780697229885476) (lf 13490512069) (lf 13490512069)) (lf 3293453) (lf 105559156588584)) (node (node (lf 1324087979945549858) (lf 1117015861346893920) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 9003002018649834291348) (lf 3391845) (lf 9150449846254446313516)) (node (node (lf 12953460881) (lf 1103490773510832196) (lf 12953460881) (lf 12953460881)) (lf 15369789605) (lf 900819990092513334) (lf 954863185017077814))) (node (node (node (lf 1269899) (lf 9150593972437638709312) (lf 1269899) (lf 1269899)) (node (lf 13624713411) (lf 1507478) (lf 13624713411) (lf 13624713411)) (lf 8523800663) (lf 85769021210652)) (node (node (lf 118759605059720) (lf 1117009263874359380) (lf 118759605059720) (lf 118759605059720)) (node (lf 5436432397) (lf 7305703377987562766374) (lf 5436432397) (lf 5436432397)) (lf 3522861) (lf 1035944469373550632)) (node (node (lf 58827831877675) (lf 134702523547656) (lf 58827831877675) (lf 58827831877675)) (lf 15101272277) (lf 3359091) (lf 1008900880974135340)) (node (node (lf 20669825044) (lf 936831194992607240) (lf 20669825044) (lf 20669825044)) (lf 1892553) (lf 109960223211592) (lf 9150593966940080570422))) (node (node (node (lf 1695889) (lf 1008916274136924232) (lf 1695889) (lf 1695889)) (node (lf 125908377182403) (lf 13154598980) (lf 125908377182403) (lf 125908377182403)) (lf 16711884985) (lf 1035913684658733084)) (node (node (lf 990895282651873420) (lf 1117018059967332438) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1071971074416656582) (lf 107764891713604) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3473723) (lf 1026943867054456872)) (node (node (lf 59926672416805) (lf 16845881494) (lf 59926672416805) (lf 59926672416805)) (lf 8523571287) (lf 3416479) (lf 8486529189186280128556)) (node (node (lf 9076653869361651826838) (lf 1071957875511640072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693613) (lf 123154631229526) (lf 900822186095870010)))) (node (node (node (node (lf 1597603) (lf 9150593969139103825978) (lf 1597603) (lf 1597603)) (node (lf 12685107373) (lf 882806691430170636) (lf 12685107373) (lf 12685107373)) (lf 1007699) (lf 774704904928591900)) (node (node (lf 14161240211) (lf 1035937873914544200) (lf 14161240211) (lf 14161240211)) (node (lf 44535120453701) (lf 13960200272) (lf 44535120453701) (lf 44535120453701)) (lf 3227907) (lf 100062672109608)) (node (node (lf 6778298373) (lf 136347495776346) (lf 6778298373) (lf 6778298373)) (node (lf 48933972254741) (lf 972891881472720976) (lf 48933972254741) (lf 48933972254741)) (lf 3473749) (lf 9150404810258172526636)) (node (node (lf 12819226795) (lf 1103496268921569316) (lf 12819226795) (lf 12819226795)) (lf 15504007363) (lf 9060401192) (lf 8412616117599299239990))) (node (node (node (lf 13221798021) (lf 9150539929242110165056) (lf 13221798021) (lf 13221798021)) (node (lf 2621505) (lf 891813891221798932) (lf 2621505) (lf 2621505)) (lf 1859763) (lf 864776897476165660)) (node (node (lf 12416376981) (lf 116556688998484) (lf 12416376981) (lf 12416376981)) (node (lf 14027399365) (lf 882806693040783396) (lf 14027399365) (lf 14027399365)) (lf 3309861) (lf 105560230330408)) (node (node (lf 1035923583015338118) (lf 1117018059967381604) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332287348821) (lf 3539301) (lf 8486403088396713525292)) (node (node (lf 483379) (lf 1103500669249847366) (lf 483379) (lf 483379)) (lf 1892455) (lf 900822189384204346) (lf 1035927976699150390))) (node (node (node (lf 3020136461) (lf 1026926276613275712) (lf 3020136461) (lf 3020136461)) (node (lf 14161600707) (lf 13959872592) (lf 14161600707) (lf 14161600707)) (lf 7986667575) (lf 1026906483659063324)) (node (node (lf 837755303000948874) (lf 125351037190230) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 7315529797) (lf 7674728331454972461094) (lf 7315529797) (lf 7315529797)) (lf 3424565) (lf 6040502312)) (node (node (lf 102816082665643) (lf 1103496267042521096) (lf 102816082665643) (lf 102816082665643)) (lf 15101272265) (lf 3252619) (lf 94566456410156)) (node (node (lf 105015777091751) (lf 107761266884616) (lf 105015777091751) (lf 105015777091751)) (lf 136354878750920) (lf 109960223342664) (lf 1026920779055136822))) (node (node (node (lf 1695919) (lf 1117002666804428872) (lf 1695919) (lf 1695919)) (node (lf 1026937276696404162) (lf 792723704705843236) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1007707) (lf 837764092583575592)) (node (node (lf 2885984291) (lf 126452293746774) (lf 2885984291) (lf 2885984291)) (node (lf 123709085573321) (lf 118760007991384) (lf 123709085573321) (lf 123709085573321)) (lf 3408193) (lf 123153758814248)) (node (node (lf 11068532859376786292748) (lf 2056346) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 123709890961617) (lf 3539325) (lf 1035922479409578028)) (node (node (lf 16711622839) (lf 7305793433487435923464) (lf 16711622839) (lf 16711622839)) (lf 15906676909) (lf 1026943869403299936) (lf 954865381355978810))))) (node (node (node (node (node (lf 1138821) (lf 954865384040333370) (lf 1138821) (lf 1138821)) (node (lf 1414197357163462698) (lf 7969930263337716285448) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 1958097) (lf 1117018061242564708)) (node (node (lf 11879456905) (lf 1117002666804461640) (lf 11879456905) (lf 11879456905)) (node (lf 1026937276696404100) (lf 118759605092440) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2056429) (lf 1008900880973791272)) (node (node (lf 11476983971) (lf 1035951066443415642) (lf 11476983971) (lf 11476983971)) (node (lf 14027399313) (lf 936857586492899398) (lf 14027399313) (lf 14027399313)) (lf 3162439) (lf 126452293746728)) (node (node (lf 97318390243469) (lf 2007224) (lf 97318390243469) (lf 97318390243469)) (lf 123709823844560) (lf 3473791) (lf 1116987274044571692))) (node (node (node (lf 4630585349) (lf 102263037968442) (lf 4630585349) (lf 4630585349)) (node (lf 106115691405495) (lf 7305793435686459179020) (lf 106115691405495) (lf 106115691405495)) (lf 13651140118577370775602) (lf 819740899860201500)) (node (node (lf 5704491029) (lf 1008922871206690900) (lf 5704491029) (lf 5704491029)) (node (lf 48933166964745) (lf 118760544075846) (lf 48933166964745) (lf 48933166964745)) (lf 3514795) (lf 102260353220648)) (node (node (lf 125355869642914) (lf 9150612004428334268512) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311307530437) (lf 8781587035567761784900) (lf 119311307530437) (lf 119311307530437)) (lf 3391835) (lf 9150422824656682041388)) (node (node (lf 35737416605737) (lf 134702926528560) (lf 35737416605737) (lf 35737416605737)) (lf 59930162274341) (lf 819749699509993516) (lf 954863182332723254))) (node (node (node (lf 1630343) (lf 1116998268757917760) (lf 1630343) (lf 1630343)) (node (lf 106115624304824) (lf 7969885233938512265236) (lf 106115624304824) (lf 106115624304824)) (lf 2007253) (lf 954848888681562140)) (node (node (lf 12416360585) (lf 1008922873220038740) (lf 12416360585) (lf 12416360585)) (node (lf 7969930299079227113608) (lf 7305793448880598712356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3457321) (lf 1026930672914726952)) (node (node (lf 22542605918217) (lf 136347898544234) (lf 22542605918217) (lf 22542605918217)) (lf 66526426882121) (lf 3359083) (lf 954857685043019820)) (node (node (lf 12550824099) (lf 7231790284410349322248) (lf 12550824099) (lf 12550824099)) (lf 15504007335) (lf 900825487650652224) (lf 1026920777310224438))) (node (node (node (lf 702640716170477700) (lf 954873078205808712) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1613893) (lf 936856484699570244) (lf 1613893) (lf 1613893)) (lf 2039929) (lf 1008892085552283676)) (node (node (lf 121506572230805) (lf 1026943867054456918) (lf 121506572230805) (lf 121506572230805)) (node (lf 1495254455284170764) (lf 7674728333653995716650) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 3408183) (lf 136347495612456)) (node (node (lf 837765199679471754) (lf 1103496267310956556) (lf 837765199679471754) (lf 837765199679471754)) (lf 15101305045) (lf 3473785) (lf 1116987273641672748)) (node (node (lf 105015642841239) (lf 828753600028393480) (lf 105015642841239) (lf 105015642841239)) (lf 109412288167125515646877738) (lf 116557561380948) (lf 7822284280641524072506)))) (node (node (node (node (lf 1204359) (lf 1026922976333479994) (lf 1204359) (lf 1204359)) (node (lf 105015911211163) (lf 828752500785184780) (lf 105015911211163) (lf 105015911211163)) (lf 1712305) (lf 1008892084880736284)) (node (node (lf 10403094675) (lf 9150593976835685220424) (lf 10403094675) (lf 10403094675)) (node (lf 1468229558448218178) (lf 12349390886) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 2007261) (lf 94566456066088)) (node (node (lf 15235113123) (lf 1035953265466703962) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 972891881070067792) (lf 5839167571) (lf 5839167571)) (lf 3490121) (lf 7822239236948668891180)) (node (node (lf 8707709976289488486540) (lf 16443375696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6778806339) (lf 900805696441352220) (lf 9150422830154240180278))) (node (node (node (lf 11074084997) (lf 8265042170506912530496) (lf 11074084997) (lf 11074084997)) (node (lf 864796144299327662) (lf 891795199524126740) (lf 864796144299327662) (lf 864796144299327662)) (lf 2023651) (lf 9150404801462079504412)) (node (node (lf 117108525670547) (lf 1117009263874195540) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933703852041) (lf 7231889378995314442276) (lf 48933703852041) (lf 48933703852041)) (lf 3227913) (lf 102263037575208)) (node (node (lf 125355869642884) (lf 1035951068054077536) (lf 125355869642884) (lf 125355869642884)) (lf 9003002018649834406036) (lf 3490145) (lf 8412580083304722071596)) (node (node (lf 106114751766673) (lf 134704134553680) (lf 106114751766673) (lf 106114751766673)) (lf 13134568224772871192612) (lf 94567328989228) (lf 8486457137089800208438))) (node (node (node (lf 145140367032329) (lf 1116998268757950528) (lf 145140367032329) (lf 145140367032329)) (node (lf 4765294659) (lf 11007082532) (lf 4765294659) (lf 4765294659)) (lf 8121147479) (lf 1008892084881113116)) (node (node (lf 101165137297544) (lf 1026937271729553492) (lf 101165137297544) (lf 101165137297544)) (node (lf 13624688778) (lf 8781623046772594769956) (lf 13624688778) (lf 13624688778)) (lf 3309867) (lf 116554273030184)) (node (node (lf 1333088032240467976) (lf 134700241846280) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 66526963769417) (lf 3506539) (lf 9150539918246993887276)) (node (node (lf 20669939748) (lf 10067443720) (lf 20669939748) (lf 20669939748)) (lf 1892581) (lf 105562176995392) (lf 8412724203990356328502))) (node (node (node (lf 1187979) (lf 9150539933640156676168) (lf 1187979) (lf 1187979)) (node (lf 55531042054213) (lf 11141333030) (lf 55531042054213) (lf 55531042054213)) (lf 25233924184) (lf 9150611967044938924060)) (node (node (lf 846763051944411276) (lf 123153758814294) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13893198023) (lf 1071957878195994672) (lf 13893198023) (lf 13893198023)) (lf 3359035) (lf 7114276904)) (node (node (lf 24741897609229) (lf 1103500665894404116) (lf 24741897609229) (lf 24741897609229)) (lf 6510305367) (lf 3219847) (lf 1008900881645305900)) (node (node (lf 9076653869361651925158) (lf 891813890416492552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 893035) (lf 1117009265149542484) (lf 9150449853951027707962)))) (node (node (node (node (lf 1335435) (lf 8412724206189379584058) (lf 1335435) (lf 1335435)) (node (lf 9224227824150619963546) (lf 7969759128750899150860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 974931) (lf 85770363011100)) (node (node (lf 12013723795) (lf 9150611991234194735176) (lf 12013723795) (lf 12013723795)) (node (lf 1035941177416278150) (lf 13289062470) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1810621) (lf 1008906378532012072)) (node (node (lf 55528357437477) (lf 126450951569498) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295916691) (lf 936857586895552582) (lf 14295916691) (lf 14295916691)) (lf 3375445) (lf 8412535047308448284716)) (node (node (lf 11879702695) (lf 138001058660388) (lf 11879702695) (lf 11879702695)) (lf 15504023779) (lf 105562176487464) (lf 7822320307239519846454))) (node (node (node (lf 13221601413) (lf 8412670166292385923136) (lf 13221601413) (lf 13221601413)) (node (lf 105015844192430) (lf 828752501322055700) (lf 105015844192430) (lf 105015844192430)) (lf 2056403) (lf 9150422815860589019164)) (node (node (lf 954848892909928580) (lf 1035944469373599828) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 119311039013063) (lf 7231916400593078714404) (lf 119311039013063) (lf 119311039013063)) (lf 3440925) (lf 1008911876090232872)) (node (node (lf 1324114368224616482) (lf 1035953265735155812) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 5973401671) (lf 3424613) (lf 7822320301741961707564)) (node (node (lf 864788446912544912) (lf 1103496271069052996) (lf 864788446912544912) (lf 864788446912544912)) (lf 15906676901) (lf 100064618528822) (lf 100061598629942))) (node (node (node (lf 1400971) (lf 8486529200181396406336) (lf 1400971) (lf 1400971)) (node (lf 14161584323) (lf 1556630) (lf 14161584323) (lf 14161584323)) (lf 8523800631) (lf 1116978477548617756)) (node (node (lf 118759605043336) (lf 116556689129556) (lf 118759605043336) (lf 118759605043336)) (node (lf 7315480645) (lf 104465954029606) (lf 7315480645) (lf 7315480645)) (lf 3244337) (lf 116555346772008)) (node (node (lf 1342104577746755618) (lf 1103489669972656136) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 136903762026697) (lf 3391859) (lf 1026915279752052780)) (node (node (lf 1499191) (lf 10335879176) (lf 1499191) (lf 1499191)) (lf 2040037) (lf 1008916276754251848) (lf 1008906380545622070))) (node (node (node (lf 1433739) (lf 1026930672914841672) (lf 1433739) (lf 1433739)) (node (lf 125908377215173) (lf 13288816710) (lf 125908377215173) (lf 125908377215173)) (lf 1121531563521802424) (lf 1116978477548781596)) (node (node (lf 8117414155484147122316) (lf 125352782102614) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1712209) (lf 108864403341382) (lf 1712209) (lf 1712209)) (lf 3522875) (lf 1035951066443415592)) (node (node (lf 59926672416781) (lf 134703328968772) (lf 59926672416781) (lf 59926672416781)) (lf 1843297) (lf 3441021) (lf 1026915280154820652)) (node (node (lf 9076653868811560468630) (lf 882809989696618504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 892973) (lf 136348770959446) (lf 8265042167208377647162)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008908579568877626) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685107357) (lf 909828289194442764) (lf 12685107357) (lf 12685107357)) (lf 1007667) (lf 9150359765465805717532)) (node (node (lf 7748434236364146507923) (lf 1117002666804592712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964805) (lf 14497071192) (lf 48933166964805) (lf 48933166964805)) (lf 3293443) (lf 1116992771199516712)) (node (node (lf 88255274378863047984037892) (lf 8456585306) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1531272257522516036) (lf 7674737355146901635140) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3490133) (lf 819749698637578284)) (node (node (lf 16040452267) (lf 1103500666968145956) (lf 16040452267) (lf 16040452267)) (lf 15504007331) (lf 123154362794024) (lf 8486403093894271664182))) (node (node (node (lf 7231862348606289805445) (lf 954868682575216704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 21475369008) (lf 882809990501924884) (lf 21475369008) (lf 21475369008)) (lf 1728691) (lf 9150449837458353291292)) (node (node (lf 14563860629) (lf 8412724220483030745172) (lf 14563860629) (lf 14563860629)) (node (lf 114912455598217) (lf 891813892295540772) (lf 114912455598217) (lf 114912455598217)) (lf 3162407) (lf 1116998268757737512)) (node (node (lf 1035927981061849222) (lf 125352782151780) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 48934106603593) (lf 3359079) (lf 900814490588217388)) (node (node (lf 3959873587) (lf 1103500669920936016) (lf 3959873587) (lf 3959873587)) (lf 61029808136231) (lf 102263910219834) (lf 100062672371766))) (node (node (node (lf 1206988891270258692) (lf 9150620994035402981440) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15235342531) (lf 747687708163620900) (lf 15235342531) (lf 15235342531)) (lf 16712130791) (lf 85769021243420)) (node (node (lf 102264984453258) (lf 126450683035734) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436383245) (lf 7969876236634862157862) (lf 5436383245) (lf 5436383245)) (lf 3473717) (lf 123151745466408)) (node (node (lf 102815948431523) (lf 1103500665089097736) (lf 102815948431523) (lf 102815948431523)) (lf 16711950553) (lf 3375481) (lf 1008900880974168108)) (node (node (lf 105015777091735) (lf 108860778528776) (lf 105015777091735) (lf 105015777091735)) (lf 61030211084331) (lf 109960491778120) (lf 1035927978309894198))) (node (node (node (lf 927837190414745734) (lf 109959619199048) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 954873085387358340) (lf 972867689800990756) (lf 954873085387358340) (lf 954873085387358340)) (lf 1007675) (lf 864785690750451752)) (node (node (lf 11208532131) (lf 136347495776342) (lf 11208532131) (lf 11208532131)) (node (lf 14027448521) (lf 891820490707484740) (lf 14027448521) (lf 14027448521)) (lf 3440961) (lf 1035953265466703912)) (node (node (lf 11068532859376786243596) (lf 16845881498) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 123709823844560) (lf 3359103) (lf 9150620983040286703660)) (node (node (lf 16711688377) (lf 7674728314962298044424) (lf 16711688377) (lf 16711688377)) (lf 1957999) (lf 1035951068658057312) (lf 954865381624414266))))) (node (node (node (node (node (lf 1204357) (lf 1008908577555529786) (lf 1204357) (lf 1204357)) (node (lf 105016045559963) (lf 738675010679635980) (lf 105016045559963) (lf 105016045559963)) (lf 1958065) (lf 126453166194790)) (node (node (lf 14026940553) (lf 109959619231816) (lf 14026940553) (lf 14026940553)) (node (lf 1630279) (lf 118760007745624) (lf 1630279) (lf 1630279)) (lf 2056413) (lf 1026915279751708712)) (node (node (lf 12013854883) (lf 123152416637018) (lf 12013854883) (lf 12013854883)) (node (lf 15101206673) (lf 972886383511928902) (lf 15101206673) (lf 15101206673)) (lf 3211591) (lf 136347495776296)) (node (node (lf 6936768500368374268044) (lf 2007230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1859683) (lf 3539327) (lf 837769592289312822))) (node (node (node (lf 2483200005) (lf 1116994970625966138) (lf 2483200005) (lf 2483200005)) (node (lf 106115691405487) (lf 7674728317161321299980) (lf 106115691405487) (lf 106115691405487)) (lf 2023669) (lf 8264961085922410414108)) (node (node (lf 5704425477) (lf 1026937269984608340) (lf 5704425477) (lf 5704425477)) (node (lf 48933703852101) (lf 828753601907441700) (lf 48933703852101) (lf 48933703852101)) (lf 3547567) (lf 102260621656104)) (node (node (lf 1026915284114751620) (lf 1026943868799320160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311307415701) (lf 7969930297422576746566) (lf 119311307415701) (lf 119311307415701)) (lf 3490139) (lf 837764097147093036)) (node (node (lf 167130062790696) (lf 1103489672657010736) (lf 167130062790696) (lf 167130062790696)) (lf 1603340847750594628) (lf 837764098019508268) (lf 954863182601158710))) (node (node (node (lf 1122313) (lf 1008911876090445888) (lf 1122313) (lf 1122313)) (node (lf 106115624304816) (lf 7969930269934786052116) (lf 106115624304816) (lf 106115624304816)) (lf 2023543) (lf 954848888949997596)) (node (node (lf 14563844233) (lf 8486529211176512684116) (lf 14563844233) (lf 14563844233)) (node (lf 1663051) (lf 7969876235535350530084) (lf 1663051) (lf 1663051)) (lf 3522857) (lf 1117002666804314152)) (node (node (lf 26940786663433) (lf 2007163) (lf 26940786663433) (lf 26940786663433)) (lf 53332287332425) (lf 3391851) (lf 8412670155297269645356)) (node (node (lf 12550824083) (lf 7305577260705321746440) (lf 12550824083) (lf 12550824083)) (lf 16040911047) (lf 1026926277217255488) (lf 100062672404534))) (node (node (node (lf 774698310208405636) (lf 8265096218100487585864) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6778560579) (lf 936857584211198022) (lf 6778560579) (lf 6778560579)) (lf 206716307161176) (lf 9150593952646429409308)) (node (node (lf 121506572230797) (lf 1035951066443415638) (lf 121506572230797) (lf 121506572230797)) (node (lf 14027448523) (lf 882806693846089776) (lf 14027448523) (lf 14027448523)) (lf 3424567) (lf 8456421416)) (node (node (lf 1417261) (lf 1103500665357533196) (lf 1417261) (lf 1417261)) (lf 15101304989) (lf 3506553) (lf 94566456442924)) (node (node (lf 100617327796375) (lf 828759097586614280) (lf 100617327796375) (lf 100617327796375)) (lf 109412288176132714901618730) (lf 1008922873824018516) (lf 864793389076840506)))) (node (node (node (node (lf 1335431) (lf 102261695660090) (lf 1335431) (lf 1335431)) (node (lf 102816351084699) (lf 855774098549407756) (lf 102816351084699) (lf 102816351084699)) (lf 130857723101360) (lf 1026906483658653724)) (node (node (lf 12013707411) (lf 1008916276150272072) (lf 12013707411) (lf 12013707411)) (node (lf 927851487757353094) (lf 12349472816) (lf 927851487757353094) (lf 927851487757353094)) (lf 2007229) (lf 954863182198259752)) (node (node (lf 8338730055520019054755) (lf 125351439925338) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 891820491110137924) (lf 6107603027) (lf 6107603027)) (lf 3457357) (lf 819749695953223724)) (node (node (lf 8707709974640019669132) (lf 16443441240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7181492323) (lf 900805696709787676) (lf 7822284278442500816950))) (node (node (node (lf 13221568645) (lf 9150485886046581620800) (lf 13221568645) (lf 13221568645)) (node (lf 105565935583414) (lf 936831195797913620) (lf 105565935583414) (lf 105565935583414)) (lf 2023635) (lf 819740902544556060)) (node (node (lf 10537312389) (lf 116556688965716) (lf 10537312389) (lf 10537312389)) (node (lf 12101460473106039095364) (lf 7969759141945038684196) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3326217) (lf 954868679756480552)) (node (node (lf 56627600613411) (lf 1117015860944126048) (lf 56627600613411) (lf 56627600613411)) (lf 9002984002601856041108) (lf 3514795) (lf 8486367059599694495788)) (node (node (lf 12953460909) (lf 134704671424600) (lf 12953460909) (lf 12953460909)) (lf 1603340847750348836) (lf 1116987274916986924) (lf 954863183674900534))) (node (node (node (lf 900799099506311300) (lf 105561572720704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 5033746499) (lf 11141300262) (lf 5033746499) (lf 5033746499)) (lf 8121147447) (lf 1026906483659030556)) (node (node (lf 118757323341960) (lf 9150621005030519259220) (lf 118757323341960) (lf 118757323341960)) (node (lf 113263322349706) (lf 828759099599880230) (lf 113263322349706) (lf 113263322349706)) (lf 3391789) (lf 1008922871206674472)) (node (node (lf 1333091880732491784) (lf 16442785800) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 123709622493385) (lf 3211631) (lf 954857687458938924)) (node (node (lf 20669939732) (lf 882787999464062984) (lf 20669939732) (lf 20669939732)) (lf 15504023753) (lf 954873081225707592) (lf 8486511180285328752694))) (node (node (node (lf 1187975) (lf 954873080621727816) (lf 1187975) (lf 1187975)) (node (lf 6778691653) (lf 1507482) (lf 6778691653) (lf 6778691653)) (lf 16712130777) (lf 1026906485403975708)) (node (node (lf 990878240020267148) (lf 1035953265466703958) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040714443) (lf 7305793455477668479024) (lf 16040714443) (lf 16040714443)) (lf 3391803) (lf 136347495645224)) (node (node (lf 59926403964965) (lf 2007190) (lf 59926403964965) (lf 59926403964965)) (lf 8523620443) (lf 3375485) (lf 9150593961442522431532)) (node (node (lf 9076653869361651925142) (lf 936849886690279432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315742765) (lf 9060434006) (lf 7822320309438543102010)))) (node (node (node (node (lf 1335443) (lf 8486511182484352008250) (lf 1335443) (lf 1335443)) (node (lf 9224218816401005428890) (lf 855780695619272716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 974899) (lf 774704903854850076)) (node (node (lf 14161207443) (lf 1026930674659786824) (lf 14161207443) (lf 14161207443)) (node (lf 1035941177349128326) (lf 13960151120) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1126034063100707004) (lf 1026920777309929512)) (node (node (lf 6778331173) (lf 1117019159478976602) (lf 6778331173) (lf 6778331173)) (node (lf 116562394103954) (lf 972886383914582086) (lf 116562394103954) (lf 116562394103954)) (lf 3391829) (lf 8486322023603420708908)) (node (node (lf 12819243183) (lf 134702926430244) (lf 12819243183) (lf 12819243183)) (lf 15369789635) (lf 109960223064104) (lf 900819986804178998))) (node (node (node (lf 11074183301) (lf 8486457142587358347328) (lf 11074183301) (lf 11074183301)) (node (lf 1581121) (lf 7231862348601457147924) (lf 1581121) (lf 1581121)) (lf 2056371) (lf 864776896402423836)) (node (node (lf 12282159251) (lf 116555346821204) (lf 12282159251) (lf 12282159251)) (node (lf 14027399367) (lf 7305703376888051138596) (lf 14027399367) (lf 14027399367)) (lf 3490077) (lf 1026926274868150312)) (node (node (lf 127005875298467) (lf 9150621013826612281444) (lf 127005875298467) (lf 127005875298467)) (lf 12618104419557713788998) (lf 3457381) (lf 900814489246040108)) (node (node (lf 1466419) (lf 1103500669115629636) (lf 1466419) (lf 1466419)) (lf 15369543845) (lf 100064887128118) (lf 1008906378532274230))) (node (node (node (lf 1663115) (lf 1026926275271098432) (lf 1663115) (lf 1663115)) (node (lf 15235326147) (lf 13154566212) (lf 15235326147) (lf 15235326147)) (lf 7986798679) (lf 85770363387932)) (node (node (lf 102814874558611) (lf 1117009264277127252) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730061) (lf 972878685722574886) (lf 5033730061) (lf 5033730061)) (lf 3375413) (lf 1117009263874179112)) (node (node (lf 1342130966025822242) (lf 1103490769484300296) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 14564368585) (lf 3424627) (lf 94565114232876)) (node (node (lf 1396180759362289702) (lf 101165405634568) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 1876169) (lf 1026930675263766600) (lf 8486529194683838267446))) (node (node (node (lf 1433735) (lf 1035937872303800392) (lf 1433735) (lf 1433735)) (node (lf 117111478853765) (lf 14496776280) (lf 117111478853765) (lf 117111478853765)) (lf 1040507) (lf 85770363551772)) (node (node (lf 990895282651824268) (lf 126450951569494) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6510223433) (lf 111063426596938) (lf 6510223433) (lf 6510223433)) (lf 3350935) (lf 123152416636968)) (node (node (lf 59926403915789) (lf 134704134275152) (lf 59926403915789) (lf 59926403915789)) (lf 6510288977) (lf 3473789) (lf 9150611975841031946284)) (node (node (lf 12953526455) (lf 891817188951375880) (lf 12953526455) (lf 12953526455)) (lf 1941733) (lf 9060728918) (lf 9150485882748046737466)))) (node (node (node (node (lf 872488965) (lf 1026922976736215098) (lf 872488965) (lf 872488965)) (node (lf 12953559213) (lf 936849886958714892) (lf 12953559213) (lf 12953559213)) (lf 811091) (lf 774704906270769180)) (node (node (lf 1220629) (lf 109959619362888) (lf 1220629) (lf 1220629)) (node (lf 40136939708425) (lf 108864805060676) (lf 40136939708425) (lf 40136939708425)) (lf 3318163) (lf 100064014286888)) (node (node (lf 125905692565667) (lf 136347898544218) (lf 125905692565667) (lf 125905692565667)) (node (lf 1531272257522515988) (lf 7969885260326791331908) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3539285) (lf 8412553061706957799468)) (node (node (lf 12819226791) (lf 134702926446630) (lf 12819226791) (lf 12819226791)) (lf 1035953273856082082) (lf 9329000488) (lf 900819988146356278))) (node (node (node (lf 1122439) (lf 105559156768832) (lf 1122439) (lf 1122439)) (node (lf 106115691421881) (lf 7305793440084505690132) (lf 106115691421881) (lf 106115691421881)) (lf 9224480056518695862450) (lf 900805694495195164)) (node (node (lf 12416376969) (lf 8486511196778003169364) (lf 12416376969) (lf 12416376969)) (node (lf 13490495625) (lf 936849888569327652) (lf 13490495625) (lf 13490495625)) (lf 3309863) (lf 954873077803057192)) (node (node (lf 1035927981531652230) (lf 1117018060370149476) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 66526426882133) (lf 3408231) (lf 9150485875051465343020)) (node (node (lf 12550856883) (lf 675621317092999176) (lf 12550856883) (lf 12550856883)) (lf 13208400242012121219142) (lf 1008908580441292858) (lf 1116992771199778870))) (node (node (node (lf 95118293082253) (lf 1116998268758081600) (lf 95118293082253) (lf 95118293082253)) (node (lf 14161633475) (lf 792723704437407780) (lf 14161633475) (lf 14161633475)) (lf 16712130743) (lf 1116978477548650524)) (node (node (lf 1286173) (lf 7114276950) (lf 1286173) (lf 1286173)) (node (lf 1495254455284219972) (lf 7969885243834116915238) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 3506485) (lf 125351037157416)) (node (node (lf 783720904639398026) (lf 16442818572) (lf 783720904639398026) (lf 783720904639398026)) (lf 16711885001) (lf 3408249) (lf 1026915279752085548)) (node (node (lf 135802505339063) (lf 114358336749576) (lf 135802505339063) (lf 135802505339063)) (lf 109412288176133265261609034) (lf 1117002667811340360) (lf 100064014712886))) (node (node (node (lf 9731940489) (lf 1008916274136957000) (lf 9731940489) (lf 9731940489)) (node (lf 1026930679425286276) (lf 972870988335874090) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056379) (lf 954857684640038952)) (node (node (lf 11476967587) (lf 8456585302) (lf 11476967587) (lf 11476967587)) (node (lf 15101206735) (lf 909834889216999492) (lf 15101206735) (lf 15101206735)) (lf 3506497) (lf 1117018059967332392)) (node (node (lf 97318390292645) (lf 16443015204) (lf 97318390292645) (lf 97318390292645)) (lf 15101296856) (lf 3383707) (lf 1035922480751755308)) (node (node (lf 136352328261814) (lf 7969876220142187741192) (lf 136352328261814) (lf 136352328261814)) (lf 69826438324327) (lf 1117015861950873696) (lf 8265096210403906191418))))))
set_option maxRecDepth 524288 in
private def p20913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1925a0c01b04fd12ce220849680bb12cc02e457f806601922bdc49d09ad062e2808482830f062c24981868af32d741d645778066020c03244b180ba12c425680488ae7020c033457184a20a022b1c03100d5055e02e84b302ad095e24185010475095612b8255087d156e27184d683e70c3c5c741eb83d610c40f9455788ee2d022a8c47d1761152e23e8bb488d711dc23543e788f20f9a1f1c47907c50f9623c83e487c311e41f043df88f20f7a1b1c47b06c5081623e8204840711f4101449988ee12622a0c5630aad14d62b1854089cf158c273452f8ac614d2281c5730ae1133e2b984ce8937156c24d45018a06140227ac50309e9138628184e089a7140c26944c78a06131a25cc503097114b6297852c8a4f14bc293451d8a5e1472288c52f0a211436297850c896f14bc25b45458aa2152a2a1c5510a85143e2a8850e8a17154428545378aa214da24ec57f093914f62bf85448a5315fc29e44bb8a5212ea241c57b090515d62bc84828ae315c424145598aee120a2a9c575090510962ac8424893b154c2124001893a000224dc49b00012e1e1b48b8697a7010c5e94b6f80aa2dba035c05100d504e60218138859b015c16641418086050209ec043027904ee021813a827f010c09f416580aa05920afc05502bd058602a816082c701540b1421388fe084a196c44506590a4602282908173010405c406380a2018a034c05100d10ee622183b886671114199432f888a0cba195c44506550cc62228330809f00fc0274475888211d210ac47f0429084623f8210967b014c59e40d980a6036206dc05301b50a4e0228292852b011414a44ef80aa13ba5acc25916b12d4e0168b52975f021c5d742eb83420baa5fcc39704c52fde26e84d18aa21342077c21f031103b6077849501d90a5e02282968ea30dc43a844ef88fe13ba5fac11716912fce1ec81fe97e303f4094409d816e02725f7c19d080515ae01f802d009d141602a8489090a11fc2b58160895714142554bed923a241c1b888de97d706c403e42cf80ae0b3a5f4c2e705952f9e1e6812897cb12b428945558ae615542124be386da0dc43784be1828a008c0244bdf835e091a26ac4ad09a92f760cb82348a1303fc0c644f789ee14225edc033030603fc0914bd9810206d25d6c0fd17592e7e02e804b095a12c25c2c47f032e08c2262cbc3098a159226cc57309b125ee5cf808d01ed25c60d2823c89872e1426144ef8326059206ec97b01ba25c2266c57309dd12ce266852909652f5e040818503692f562b084fc97a7065409c4bd188d22f3e241855f0ae615c2262c551098a052a5e6c4dd179715442624bc991fe0db44984bc7969a073a5e2c1fd04891296252851c9787112423445258ae614925e0c90f06e623c25dfc94512360dcc47e497d8f8e0dcc3de45618ac615824b9c97d01ba25ca5dec1f704892eee18083848a2f15cc28b4bb98376073a5dbc1bb039912862508482976b06f410142eb85d601f25d9c47f046a07dc1184bb183762ec2256c55b09592ec60e68109040513b62bf84ec8597015c1654b95839a2d365ca846880cf014403344d989b207322b6c42509062d342a944c98ada132206ec05301b92ebe0168b54975b067c02181db027112fe08b88e480cb014403244bd897e12f25d5c1f70495151e244848508fe06340c880550336151a2b5c1910a8f03fc0b245058ad6141225fc56b0955127e24f84be825b15cc2a340dd88fe0372092c125001204b25d4c05301bb024c06e4ba780e208d25d2c043033e03f409d446b889211ac24c4ba3808a09441494ba18016006c09142bd805e0af22bec451095312642be84a90adf15bc2414b9f88fe2e7602980dc97030d143ad4b4188922d02275c47f034208c2253c4a709d504265c084ec820f041c084843e97370f443b944a5894a159a235c46b0af92e662258466972f027c0674b958abe2e4e2b984d88947128c2b084669723158425184fd047111ae254855d08d52e3e134831c971b117c22081f908e92e2e081801c9713146418f44f989f2138e2bf84e2970f02c407844db89b608ec5c2c4a309f92e0e2be8b818afe135a5bfc1cf16b7120c5ad84da96fb0d041448b2896f706e409881d68aaf155c21245198ac614625bcc241081e124423983848a2b1454291c57f0a4514862bf852096ef11fc1098215038a057a5bac56309b52dce0d981ab00f92dc6110849696df06640af4b6d8ac2158c2954b6b88aa075a5b4c33d16cf0c3418e4b65800e006413e4af1945205c45784101820203fc5b04b6380ae0bb412c82ce842f11fc10d821696c311fc10b428f808a0a3a5afc3af16bb120c29a8b5b8ac615d2081c101020610fa5acc04505da0a3a5abc091062d2d5601f82c3009d2d4e01f8085009d0afe01f82bf009d0af601f8087057a013a5a8c03f05d20ae41484b4f890608e42b8857309f512862ba84a309b615c4250855f16692d362bf856e969711ec1f682c907c52d2623483a9168f157c299c5730a652d1623d83f502f2120c26885510aed2d0e23d82c906c5026e048809b01e10bee17d830300f92d0623484990aba2cfe2bf857c967b026c06c4b3b869a11b259cc44f08d52cde189831500392cd62358b33882e0732598c34105ee2caa597cb2f0f2e0d343db4b2f86860d143cc4b2d8262052a595c289055d) (ReplayFast.packedGroup 6 0xc13e8327138a01e40378041007e0d4c18489bf00820a8c5174a2d808200fc4e649c5938a01140208a2c938b27140648328947f00345ce821d01b1271614c80110006271413e49c989c2074a4e2c329064e3312194ca4705320044006800306520d9c1b2827d138a02d44e449cb889a119a4e3c269094b129418e49c5801a000c05a8045007e27144e382ab147d2716152829d13890ca652183289393011401f89cb148a0a7c5204329948e01144e4832919ce2a94022804119d50ca61c18299007e29a466082a505420cd414e85e3065227f2534c04114d633a2523ca4714d233a4673803f19d929a60228041195e29a4675c2ad14cd29a6022804114d132be0208cea948f0dfc521c299195d272602289c9148e29141568a42948f0a941518a469393011401f89c9138d33b615089de99d70a94535c2a314d526ce4dc82a9136533a601f89e099cf011401f89dc99cb167c1d74ce3828a04ca670cb4d0b110ac628582b095430044001844508860a0254fca9f05462a8266fc417039d3376008800306a609f266dc467093a15724e4c9cb054227225e5c4dd1796053266cc38b07d60ea266bc389074d33565c981d299a70a7c5804cb3876e32ca668c443188d333e26c855e999b04641f983ae9997330c4f64cc9843e06bc1254cc78b9e02942c64cc5808200fc0664cc385460aa457e428d87f6125a126c24d0519330666085d5067a17c2660c33b068e174265fc59f039932f611c8cbb8a02161a65cc49706d209f2170c2c905c132de53d8bb89563051c0a28ab0996b051c5744cb38006003c0944cb187aa04a2657c07900de0c22656c07900220b3a255c48f0955043e21c843d021d32ae0b2815f195306fc653c21b0425329603980710805025e04b80b8994701fc0274c9d8ab215141ef4c5f8432317a64dc041007e033a64ac47f0432125a525c3f11495322e2cf81ce990b10840e84c3987160e9a53cc415082e326a536c3670701292e13583a69417105c2344a0984da30e2503c38907e20e9c16f86078a2214e22e1c5590a1e0b922e0c3f3022a06940be406b806a01aa2dfc55316ea07322dec35908e916de028805301d916961a68c1c8b47068c0be459386ba11d2212c4250a3a0c72093c4e10b85004e093801300a6292a093c1fd0b46049c2c9858b0b4a113c23e85ad17a116c62af84688b5b0fb42d645a78752167e29b84dc8b27049c2d3858b843e014402a81af192916260dc81ce824f07f42d181270b6216242cf85bf0b26162c2af459f844232122c5c58b0a0611e42e0459396720d0c2de458b87de17022c4c58b0b26059c002801500b6048c089805100a6281a093c05100aa014c64e81270b3e16242d7c05b1411167e00a8167000a048c089805500a629e2093c1270482322a093c15300ea005409c8167000a282c2d781270b6e167c5368131079a181a50bc16d02d2285a650c113193f2d6c5db4ab388ce157c5c98bb694170144029816d02d2282a507ca0f02d62aca64ec05100a603b404f8bb909c211f42e1c3f50905168e2d185c299370c7c64cc1cf14f7138428f45af80a201540298a0714f205ac53d45a38b5e168c64bc1130aa118160028015024516be2d7821f00a201542d185510222045c0c783fb0c09004e00980b894db014c53644ab8956063a64ac3f9031913ce2a284f29927156429b83a69923001400a81289847308c1f04c8f88fa140a646c47d0219322e0298a709913133427244a783b2129c2b44c8783762dfa642c05100a60d9c0794c839712154a640cc3b063931fe24a824a83330664082813a98fb065463c46bf8da209ac35f4c7b9726140c0bb81d28afb11dc1f783ff0af904361f781530ade13b4102410b8216043421f4c7981fa04ea63bc0810302019a63ac451093131ce58182a9161931c617882948327064c0af4b47968e11a21d6c38b075931b6636807d00a62d82637cbcf167131b602a819b00f931ae0cf813898d303ec0b6815487370e6c633c461087d319603d80730276002402742ed812602e212cc2ed04b1318e040806698c32dd427e4c5f844a06fc1084c5d86ca0dfa56ac13115a9316e1c483a898b30c3419d831e98af14a42984c5586ba314e1b3837e98a30d9424b4c4f86ca0caa626c08d01b5312e0cd823284b309641484c498a5e1522623c3f7092d31162208c4384460fe424b428588ee156213dc27b00160a12620c03b050930fe2198496987b06e427081cc987714742ba4c398a2e14cc1d3841f06390f8e1f7856f0a7a0f8a61bc1b903b10f962ac854507c930d62b0846898670cfc618c31f0a3a159c2334c2f8892119a616c19b04612fae0d48bea9857086c24b4bd597aa08ea614c35306f9309e058832c984b0cfc60e4c238a8a1562610c4830822119a60fc1af081d30765e7846698370e2c1f24363861e0d8a60cc0070245305e01a80648957110c094428d804a0a7c14684ab0095305604980da98270d6c1c14c11810a0afe01782be981f00d4033439f873e10fa5f0c369092d097612e825b087d12f61748290826703e45f084bd026530365fb81789817010403e4c0980f60c22603c233037e2d82602c22307f2063a601c08b01710bae02082ea980307a40f2843e82af007c0ab4bff837608125aac08716a92ff627d823897f70ba41844bb58812125a5d8c08301d6)) (q (ReplayFast.packedGroup 6 0x375c3364da78602304a64cc0a51b4d1dd6052877498d33264191405d84de11e42ac8aa10a6e143c4ef82e3023601746344ddd837e317c112845f03f204140f64ddb822e1a326ecc00917a5375e23c8da89bab0a241a28dd49a4f0cf41868d269bab119c2b28543077d374e1c4844b169137460dc84590939373e098828915a533f61c783ff19f935066a088bc938311dc4e04dcd8b3e074a679ccf318b1372e1868dc99a4e16226e3c33f069621ca6e2c53d1b31270622489c09b870fcc5ad4dc1820a133a6dfc5a71b5936f60dc8dbd09ba07326dec38b0a6e0ea2167cd85059d369e02d8da69b7714dc61c4db9889611a26dbc47917a136d61f6847919d136ce3a788cd1b6304646ac4daf823236b60dc81cc9b570c6c1d64da984de0fb42ba85531542144429782e302da277a6d3c11904de35ac17181d10a1e10742ac47759b161dd43c1826f08ee15d428e8321061a1d5a4e4c9c9090536963c28d990ef9368e1f78da18ab215146cc42cf9b360b3a5cdc47907da15642a282c71b2a1de43bb8d991735367e19f834911c9367608c81d29b0b006c0058d849b3701ec0398d889b330e3c1ff83de9b2f0fb46cac26f1b270e2c23c8c92987b30f42414d91823209bc5af4d8f8f061f7c08c8d429b1b08640df82250425362e1f883f50ee936260da8cfe9b0f0fd45354d8584c2094c5174d8387720f5c13e4d81814a29e26bfc1170e1535f61c58b9f84de0dea53cca79173d35ee0a182389af311241a48479183935de1ff8c9c9a5311246944cff85ce33fa6bac4771ae711246b8c3f117a1281e17b8a069adf08946b6c1f7048535ae26f84e10a3a120c20d83209ad32dbc1904b8988f22e22687c3ed1a1d2e261f68b88987730ec1914d67861a320a69ecd3d124930ce4788c330cd535961f68c1c9ac709bc5b34d6184de0fc4640439b88fe06fc1cd4d5f88f235761f68502980f03646034d5b80f217526acc47907160fac6abcb5d075135560d0840e993b11e41c583eb1939354e4838d518686237a686cd0d08cd353e02b8b3706560cb412980ad003930ae23f8c2a9a970dc446d44f184a6352a251c4f10892128a6a6c5490a5e30e26a5c359065535261a6834511d1351e03c85e09a8b01e42ef45c580f2171250bc44d142d350e0dc81d09a830d0c4534d3f82a22a8260dc3eb183534f619d88f29a772a8449f4d399542244269bc4550931321e23e8c8687cf11e41c7845107cd34d628e85389a670cfc1a588789a630d241a5888a9a5f0cfc474457b837215ec2c44d2d83de34ae04980d89a530d2460e4b9f88ce157c5c98517173d349e53d831e9a4b044413283b8999f333c2364d2389b61622690c47719d12e261f28553083e2e22681cd03128930d661a85489a3f157c2364d1d8a06154c2af8b7519be11a268dc37311d1346661d83209a2f11cc4ec4d15888211fc21f8ca708be08ca689c4d7039934461b783711145343e1c783e490c70d0c1a688629a1b33542af4515861e0d8c28a831c9a17029432e4b7d90da233c5be88ac9a130dcc4734d07923e34161b689009a070dbc48d4c33861a30ca639cc7313e13406005812899ff0bbc2074ced801e01dc0b241ad835a0642084cbff02122eda1f3cced07cd33f614483be87cf0e3c1ff83e699f7029462c4cf984da2da267bc077003933d619c8474986702942268c3299e7147c270858899e304841dc4cef96ea073a676c5410a9133ae2a98b750b1133a62818ce78abe2f0a1f2c47907c933761a38349113933062248b4899670294659458d80f21632659c32314f6074a657c0790b9d328e02780cc98870d1c1a4833b10f52df61ff8b7c97630ddc4c74aa188f20fac5504b9f863e2dbe21181ce95430e2c1f24a6b88ee112460e4a69979e11b252dc44d1839285e1a18c1c8957122c2554a0f942e283a503c26b140d277e1f589de8adb007c5cf43ad87d60eb21e2c3c50ad916b61fa85ac94af00a4651403180622ec252ac073059529460588330869f0d3c1be44cf837e07b20bdc4cf02f5293e08a83f318b529360ca813e948f005c0038128948b03f409e4a43887a07c2520c08300d128b601b80b493bf09bc1d649dd87ea1d124e6c457089a114c4a149c581120e0a4bac461052512c600f84b08c3308d4119821916c104160828b6e8c13182408981170c31182630481190c1d17c61b38c428bcf0884122456d885a10a42198439020e065409d4063806a018a1bdc3f1074d08fe11f85e70686178a11fc349067e17c2103c1b90ad904ce1f88b4880f301e40998041007e277c4e680410546290c52d413393ba277c14c89c5145a0a7c099820706f603745da420780822a844ba4133853e010403b804314ae293c2068cb314a229345248a55028e081c11f822d03aa04ca4e2c29913be337402089c5053e0a8c5324a31861e0c7224fcb9108d904d624f8134945f048c1dc4a2b862e10fa03cc079013e326a25dc0dd092d047625d811c93bf01140208a5893bb01e404f8cc493b7010406749d388720cc24e0c3ef18390ca64ed89df0536277203cc0790652274c01f80c91381274e03c803f13b12716020803f139e26fe14d89d280f301e44df8328801b00340018353016926fe0228a3101922a5203cc32900f20a7c4e280c9137d27160208a2a937f0a7c03c804114c101e619482990022) (q (ReplayFast.packedGroup 6 0x15c16682cb05de055c1e883f907ee094c17383e9058e0e6c26283d91bae1844292836f0ed518463ae8761140e1ce2262c47907b222021cdc3f907ee0f44163837b07b2375c592437b9b1e249a0abc05707ee0fe41f4815706f611dc262836f0eda36444914157858e015c1f4849307f20fdc16582ef059a006c03d815f1afe11e42458b9b02ae317c1cd8da91bc10e6e23c844907360c3c1b78da9071611e41038712873735e46eb875c82af006c0af826104be2d8c4e0839b04660844218813982720f2a02bc9c70cda271c5f4815700ae1dd45b186111a2a377453682cb059a186c33582ef19fe006c0058253023209bc5e9812b07a22b145648aa9077a19c2308c9c702ae110402b877518560d9c32e847b0c21271e0ab83d500ae055c16383d107b21bb430b8859921e241c48a8a0711051bb649e89311282281c44f415782ae19b43ba805702ae2fa4376847717d229b4308c66b0c220fc4137811716bd1bb6536867682af015c0ab885906f6131430bc36f1a35131623b8763121e246c48383f31a51128648e8783128a24c423d83f302320d24250440189c22cca1bdcd8b123a24f44a2893108f60c3c1a4837a82af015c3ba816708020b2c16682e719fe098412983cd03460f5c1dc8b53094a04440c2817f0c2e246c48386ed122a220c262826905ee04bc4fe8ae502ae289a200c0570802243c49e873b86de248a30bc30f06de24bc4458d31138e2f0a252c91d128a250444f830f1a621292200c4010c2e1cec6ba892e8e770dbc20046179aea246a200c91d128a24c423d830f069235821bdc26f190101761a3826d0639015e02e877500ae0b1c200885906f62fa468a821914da0b2c16683ed00f60bbc00d801907a2057c06c8b7716c22de4218847506721cec6dd830f0c2d1cee337865b0a4a19a21bdc2c705960b341f6807b05ce0bbc6cd801b04a60f446ee813b07b22b6c1c58db1164a09bc1bd85310a7214f42888d9905be1cec17b876a964b1dc43a08a070efd2b6e1ec8b2515b514961ff84510a4a160424c4adb924e225c38089390fb609a417b813115b5100602e84410eea0b1c10d8c2b05960b3403d82e705de00641ea8c1f07a210041b38c0702a22a84687866888030b1c16582cd05ce0bbc12983d107b210046cb8b2588f20fb4440c88106de3684490488192062204592890c8803368c673405d88020174336c8590c3f110c5f4821b18560d9c16582cd00f60bbc67f801904c2094c60f8c0702fe0ee202ec40117d21dd402e82c70c3e3654536866d0c3936561f68383067229aa30bc6171bae196a30fca6d0cde36c430f405d8eea01746ca4dc58716045c1d4405d858e059c1008db51b460fb402e89109b2b100416582e707da37146ca893e9b8b0fb423c85030abe11b46e1c3390705368e1f68dc299cf365c48949c1858e11e44e08ce706de1dbc6d1892a99cf11e43b28da3122d270616389c11b8a339c292c52506c5371623c875d1b4624124e0c36f06922704224876107fe119c2ae8b3f093128f62258c1c8803100423c82c71bda28f46f883ed079a15bc6e2892a9be30b2c16682e705de094c1e683d706de245c4428b2587fe09a417b8b24947b28f41eb83ed1b8e29aa6f6c40108f20f5c6f688a1123e24cc1f68269068e37be1878c809bdb0b341298261077204441eb84791bda223c1f6834b094137b61a48479059a098412983b9173304441f684a0894b09a42528b9899b706e466d4deb86e623926e1c4791b85379e6d887669b7709bc6dd851b063910062008d7f07da36545cdcd21173535fe1f68479058e35fc6e1c56f0a460d8a6bfc9131bae1d9a5c4ccff059510063ba840102ce08041638db507da2e2402e892497130fb40b3805d171128f61a483ed14d5100623c82c7080224fc1f685530a5e35fc4ef440184360804200892712160c3c51e854f867e23b2200cd8f02ce0fac1a484791542154c64e8b750ac22e64200854f0992055407d8b349b1f244c6b9c36d11e928f61f5826f063a146c29b850f0a8a277c1718c1b022201640a8818e8eeb28f43ba88599b0a0b323baca3d10b21dd46b94c99923a24f43c18d8f08f6370a3bac0a5058e379c23b82cb059a362c3ba807b0036154c0af8b7518be162464c87d89ae728f468acd9b059528f606f821b05960b3403d82e705de00641308253183e301c51e83b9186705fc67f4a3d81be086c1668019059601ec17382ef183e301c42c800b016a0364129826104be379c0528c3319fe068c6b98d1504122f041378a3c9ae711dc49d885f07e22d3a619c85901be379c23b8d73186537a61f885029bcf247449e847b061e02941f8826f1a3137966ac81170d160f443444de18eca0dbc3b74b9b924a2e261b7891090b3029423c80df05960b3403d82e70036006406c88591b0a057c1f6855316ea158428c8d9b04322d840db842b03a232541b5838306720c7c20a830f08ce2e6c08c81130dd52166166825304c2006416582ef05ce01ec05280df058e086c60f8c0702a22a846f08cff034605fc1dc885907a20f646878b8911de0cf44484859954211e41f68b4f10b1378616380df05960b9c1778c1f059a006403d821b180e05441298261014a11e467f817f077237846f1c3ed19d137865508a791a1e0d2c49c83d3112d301e06c8c070429377e08986d08cdb) (ReplayFast.packedGroup 6 0x35dc62188631ac134e669c82109aef35e46e38d769af32294461834510cd35de446833d11d53586456834110d9353e224844f08961f72517c01b00160e5c5174d3f8426085402a8d389a77014c02a821495370ddc54d4d39838a071c00e40f580a6014407a4d2988f611e448d4d1b88f611e43e34c218ad2308268ac41d082e3072291c56f0a462d0a3c1c3ed07ea1e0a507c369141d34361a1834d10f932fe535834d10e132f61ff8c74995b0fb41fa8780988f0da410e844308fe311a1abc36901620d5c1994c99816203da61ec3f50ec530ce1b8883e972b11341a28c1c96ef32f424c4b6382260732572c4771b412b6e65e8d36959304445ca4a0f86b23272503c47708f6247248ac1131b59216623d8dee897312e4070454598be08946e0439b82e2074a163c25305990986224844f0fbd097e5a4855f08421362099c417197d04ae02b854507360b1c095885902560e6c099839b04be24746ba890e84bf0e6c166826104be015c222847f08f60dbc49e83f117a2111c227843f037e1f7a099c907124611ec1f88bd1089224c2095c12b00ae0b2c17782e70cfa0b3412983f904c20ee400c8c3304360fe403d844508fe2f84603412b859a0e6c163812b026621660af8d0307a20f6442c836d11e223dc503887882bf241c68d893082670e6c166812b00360b2c03d815f04c200641778b6300ae2b6c10c8c5f15ca283c06c8ac916ee24743b1890f122a112408c838902652dde1b6836f11fd283e166801b059601ec0af8c5f0256362c129825f001632b41b48d4f06620ce404f8c9908ee283a572cd8b120e1db449187d108f630f256dc39b059a04ac02b8adb1b160b34129825f0016006c65683691a9e0cc419c809f15ca11ec208876316ee243a64ec0b106652c961fc8c2a897312d425c8b75090610740e744f18242047c00e43e586860d3443c439b80ae0f941cd836506a22fa41be439b87ca015c16582cd00e6006c00583d507a213c4248849506d2019409483d907aa0b1c1bd8b25058e0e6c6d88465058e35dc6f24b259b620e6c592437b86f62a8464e44f180ae0f94166825f09e13276472837312052a861b78d4a8d0b046408b868487cb015c1f2854586ca2fa461443e5859a094c12f8057183e0b2c17782e70a8a19f410d82cd003201ec1f282c7180e054464e8aa11a72343469d4c9d85960bbc17385450cfa0b3400c807b0436301c1fc825304c23272642cb751909151602b8545059a097c1298c1e8a8b0f9416680190596036409583ed003601ec0af826105de2d8c1638adb0432317c5648d0f08f215642a28db11b4930f608c8c3c9a1f244449f8d0d86de24921cec461073a10fa67fc081081d33be08c81170d15339e1b9836f11d5337e1f68bd0993b0ee461ac17f081d307e1b48a5095931ce421883cb027204140cf82148e732d84109819b02bd0f9602b83e5059a006c129825f001632b439c83691a9e0cc419c809f07da11e450747398eea0b2c17382ef0cfa0b3400d807b02be098400c821916c603646c68b61086204e417382ef0cfa0fb423c82c716f236c45648d590e722e6e08b868896f3154c2b08bc308d2112c49c4b77823234321f2c05707ca0b34129825f06d211e41f68ae487cb0b3400c82cb00f611e41638adb0436301c0a883ed07ca104c5e84b4782321a0a374c3eb07161ba2599c44b089a23ea572c55316ea0cac1988339013e337c60e46e988922fd43744adb859a006c165807b02be00640398c0709263622564c4790aa615846d88db90efd1c4e1358712944f00e413f47718ee2044c37d4a0f983a154c20b8cee938f0d1447249c182261bca467cdcd075922064998d9912551dae1ab832c859f0d0c4554057859a0b3c02b812b87ee361202bc05702560b3c3a583f5116e0b34130825f08f6232408c876b11a61dec61e87ae8ed704ac02b82cf0e960fd445b847b0ed50b3e02b812b116e0b2c17782e708f60fe460f888111922354167836f118122061fc8c1f10720fc420781a3169d1dae2a985611786235230fc1a5169d04ae30f805707aa04ac16582ef07a20b9c33e83d507da0b1c23c8db31b42231c6d8874882570b2c03d861f059a097c130877b04660f440058019003601cc02b82c7119e019c6cd812b07da102c23c8553110214bc507876a919f0fb41e8807b08820b1c1fc821b185633fc0d183d9119e0d9c60381511101233e1f68479169e20dc41a8829140e20ca440caa107ca0e3c463477b888211fc0df845f087d1dd61fb82cb059a0b9c1778c1f1b091dae3a3867f07d637123aec3ed1b6d19f61fc8c1e8cdb2e44234461f8cda015c1fb82cd1b0a0f341eb861f0cfa1cee45c88d706de230a33ec4791bc619c623c88c511a221bc1f6844b0b4919b633680570ce2235c1638c9d07fe19f446746718cda015c338473988920fac61a8d988cdb015c336471387d62d1c61c46ed862222b2338c6710cfb0fac23c85590a6e0f4c6ac8c39022e1afa338c3eb0ce23484468467187d611e42258bd08cdb23346da88ca859f0fdc30f82ce8cbb0c3447042cf87ee0b3a292c119022e19f2262c0e7031d0e6e69f818e82af02e4069405780ae0b2c17384910702015c1fc83f707d20b1c0ab83d107361314292847704de18443b6877b140e0f6439e461182322d7a292c73b121d13161ec86ec8737)))) (q (q (ReplayFast.packedGroup 6 0x2b3c6c24dab999e36aa683cd0712651fde3fb880298eb31d448b836f12551fde13487f69b57228413488d69b17031c0764d7f93e212c4510482f9afe1ec2414c829105e20ec1a38852905320a41a58349105935e645088d7068e24ca567c34b0692223a452c8a506e622c24f3cacf1562279a6a9c1c904a91ff6426836f10a51fee3fd83730ff902462738582811f023c048843e97072e0c69b4d33999e24ca687c463087d34161b78d03917231b644282f718d932fe0e684e10ad22cca65dc6f9026224aa599c46917862cca612c44b11f51a8635086af0d6211f46124c6d84d20d1c5914b8186ce125a578c361019d089e113807c8e83000c008803f008a0a0c162473797021d0239ac73506960cfc39b47358e860d1439a4a659a6621ac1a288aa94c709b46c94a5b83960c824efcce50399273e53289cf0546298a3b3c0790b511d5e22888f88ea301c4119474f85fe0c1c63643df87160f7a376c19704651ba61ad8bba8d0729ec51845238b0634da28acaf1158d05f66dd817c893732ec24c4363861e1bb20afc15f06c6126c48184a19bd6249a24dc15f13be0d8c24d893b09420d0c47844a186c6057c24d88f106c6277c0af849b127611346db8d8b1839126e0af836309360fbc3a8877889371d3c23c815f06c6285c46d836f11e90eb65b9824a82bf0eb424d815e826704cc1d4449b87d6126c1c584a108922fd41d686e906e61b72250c3ad1bb5126e1d689df093624221d6c3ad06de12843a78515068623fa250c3ad06de0fac28a8339075a12841b4847b01620cb418585228a2b14541d6874f06c611ec6f387571b16296a28ac74f0a2a0eb43a783eb08f61a0c1f58de48d07296c3ad451587d629aa1d6c74f0ece11241d6876307d60e2c34143ad82320fcc681876708ee1d3c2a9852f14d60d0c6a98cbf0a2a0eb2681c74f0ece112423b8d051a061d8c1f58c1c9a07340c682c3430692228a681c3f318391a0e5fa86828ecf27743a78a07142e238a3a7c74f06de1d3c4ef8d048e9f277c470837113be247a28ac26506ad128668189df140e1d3c1a484a107d6120c2ac84e10a6e14546d587668e9f1d3c6d888d49a07340c4ef83631a1d340e4ef8d030ede04644978df118de37b22a0c1b908aa1502681c9df1a061e141b887589a07277c68189df1be235e46f64df187e60fac3c04def841a07d26f6c9df0e9a36c44694dab87e604646ce8dab1841336e1878cda9bcf0fcc6f2c119184135366a68dc099b7113c66d4de388aa116c4764ddd8a76131c59649df9bba277c1b1876912460fbc48188e506220e526eec9df02be277c6ed83eb08f215bc2ac8b3f0a6e32f46ee83730ea604641d6826b07b221ca6eec3d11209376e1f58479121623b418885229baf0dcc3db4dcd8232376a6e3c36f121d2d1e08b8b468a1b143429c4d738676358a5a2c113034a2d124efc36313be37145508d729b8b2a8448949df93be0dbc6e2836d0eb537166d8836d11fd277e1b18a071b8a1d4469285590a6e0dc446f811913be0eb44518265141d37166f3891c909f30cc427475186de1d425c1cb831b5930ce1b78c328e5f0ffc3974dc187160f826dec1171b7936ee269853a9b6f11ec23c890e9b6704c41e04da9864234d461c4da589c60762441c47b11050b7e16482de8a2b0b2413785149af304646374d2587da362a637c47916ba277a633c26916462c841698a2898970e3c2124c4784d210925a1cb611896084a572c45110ed222600b801b062d0d8e1ea8362899709a45b4449b99ce24ca07dc0fb0936132c0aa473b81fe064a1b1c3d706c50e5623d852286c70e541b14671861e0b241a3826905ee0c7416f850f0a35169620a8c1c8a4f113c5e84363988e16942938671195a0d8a338ca07069219c41f4878313ba112439d886587ea0fb438c473b861e06e4233855f1726145c2aa81cd14620e1c69246718692281c637867114d61f2a338c34918de2164134836f0f45149e62385a50eda281c2ba85270e76281c3388865069634c443f82c915ca0f3444448658aea1474637879903e61f0a2d2ca0711021d2c5a188bb10ca22e422485a496871d2c6d28b43069a319c4374b43940e31bc1b787b28e970fd41f6874a9103230c4628d971a4112961348858872b12941ca473b9aee24245a1892e872b311c39d839511010d8e69485750a4e14741b1888504d22da44704395995a34a42ba8527037e11fc1b188851af209a41a38395061632021b1c36f06c60b244a24881995a34a42b7853d121224bc16483cd110136961b788d69b47002400d827c9b23145c281847b083611e46c8831c9b3711ec23c89069a2b1054640439588860e52633ca6b069a0dbc4324395872a319a503c479140d19c6447890b1b2a0d2c42c44a58ce20f342524c219842138468a81cc894b366c3c184a508f2120c28184e10abe282c23683490ee1366e690876d187b0dbc4eec3ed18791db61f683f50ed919c662383cd0ce234844ee836f1b2f0fb446046718ce22352394c36f0e513656134888e9417282c0e64d9184d2220a6c4c47b08f222da6c2c8c5069a21ba6bfc7d3068e1e826bcc91f12361d942be8916905320a44194d7792120c3c4614829869a20a26b0c7a906961e62594c88d126624bc475892b05120ffc5944b7d86c2230c46b8b7d11a5310e179807c90c7) (ReplayFast.packedGroup 6 0x1440ff8603013e02a400e8a79195d180e61680cf008200720b7c09b02ae042423f83f7088608745c083cd06c205ba177c46d0abe2e4c0e8416f8306087452b82ef02de0352177c1850306295c07182ef042e11b40df81ff148a27c46398aeb15ae051c36342ef8abe2e4c0c18111013e038c10b81b703a105be0ff80cf037e0774108410988fe0fdc221821d1702057a04dc10901360ce4629409b8212026c0ab83cd07ee0bbc1dc839902c605bc301465d8ec60ffc3b046038c061e1438588d7114213ac08982691559180e3c18a0714d105be53682f502dd0b864e6875682df281c02c816f195a15642878603109a0b8442f4603940e32b412b416f8cba1ad45e1855f099a11242ab86030e5e2ffc0b781130d411ad65ea8bc28cbb2f0c2af8b930aae2edc301c7fb0e420fd46c845c383da15ce06181f48ab7067c09d44038342100a275ca3d0f090d8e22a8c3685df00cc04d83cd07ee0b1e2b98067050f02046f2410981360a1c08482c70d6a044c394872a82130f3404d8109050e0d8c1fb83cd01360bbc14343638346020420381b510c601ec148836106c60f76594836f0c050d8e5c88bc285df0bbc2078083061201ec118886306c22a72177c3fd10c6281c2358cad0fc615ba143c09b079a09465678a070e4e1e0c5348b4482b325c46308bb68213026c0ab83f7145d03c648588c51b2a28c204dc3f70886088c173809b07660a1c04d82cd0732017c11183cd14ae01441fb844301e206240d4840d080e12ec075836105260bcc4ed807c81e3017c111818102ca0674128409b90c60fdc0ab83b9023e0a1c1e684430ab60a4c0c2811100b20564078830b062e04243fb822305de026a078c05902b2295c1b080dd00c2088c028843f08c603c46a2801d07ba13ac5be83630fee04221b1c3630cb90f760758c2c81e3118c02c815914ae0d84111846d0abe17e428b8ccf08460c7c04f82ef185a03c2177cccf00be039c3f2415982b20f74177455b87ee055c1dc8111050e0f3414981b700b2042466783630cba22e2143c22307ee110c14382e781ba2e02143c863050d0abe6d6855b186d0a1e1fb839702ae0ee40c281110032088c1e680590fce0b9c14385c3055d0b9e1fb8157079a0e5c1dc8111030a1f9c00c822305ce170e2e180f1884611b41ee855f0a2e17e418f809f173a03c22e1c7f705df170c48f88d7126619c44a2424d8aae27e456c8b17077a0932173c05905ce0c2c08442e780b2098c16582ef05ce1fa23f3c05f00b2039c5c487e704c60c2c08487e51a0e1fde0dd8cdc8fcb0d841ee855707fa103c184807b04622a1a1eec417140e30740dd882482130d845038159199e073426f84e10a3a120c3f283fd19722ca4084837107ba23f23f2c7e50fd70c742fc47e984b20d844318159197e2df4594836f18d91f9e6388bfb081d154637786710d8d0abe0ac82af199e154465c42af855e333c3f2c7f7176e135c3f1cb3f18e90b1e3fe8bc30abe2e4c5db87e50fc61fa43f386710fd50abe50382af199e24bc49588c31aee114462542af999e073442c84dd0a160bdc15741599a6636ac66782c682af0fdc221815908fe08745f081568ba717441b685d298ef1e543cc83490f41055e0ac847f07ee110c10e8b8102ae057a5a1c47f03fe06fc1b0825503c2033a0abc03504fa2d940ac805f08fe0fdc221821d1702295c1db8c77176a103418480eb01ce062403d8cab08fe055c12a8ca7168637de0f480cc82af0d840ab44a78892129c6174cab803611fc0ff81bf06c232ac12a81e9019d37d607580d498ef00d410e8df5081e06a463b84bb01ce085c10a81bf046537d601a827d16ca11fc10e8b8114ae13ac073836102ae329c12a8b4303be218c54c4157837e07fc0ab46b58d6a0dbc3594159879a056242cc86d113a21644424df387da235266ec81b06e22022558c0210095279e4f389e315622a9a5a2ca3d10c21c2c5a2891e8297044c0a5457d868e33742be88988fdf0d343f74ded82262eda6f5c0671bcf01c41184de5994a103a631c1130e0e054c3554a3d928a054c4134159806a05646318a3c9bb70d8406a4dbb9a9e30726b2c1c11ac913ae2758496947b05643bf83f71b76103a3bfc0350ae51cde39f876f068e1d32390c72107fe1c8a398c7370f091cbe39787308e4f1c9c3c2877f0f0611f451e4dbb82b200d465280669b6307fc616c0b7019d279e61689e682b30edc0ac485987da21626b2c1c3003933b64808d6511fd2e1603c859689d713ac4b945c3913e22841f68c20858f25144508d290b8505661638158914b0bdc1bc460386e223822fccd11114909460c4840f181205920acc22307ee110c0ac818904a20da424b8b8512e5094611183f702b206240d480350c06103401a827d04a2004402f80511885056601a822307ee110c0ac807b0bf10566676805f006a01446d88369016205641968353006a017c0c0860307ee36120accb3702b201f2412c3ed104936c60c080350c06017c11183f7088609f400d8165033625cc5c08d858612103a65cc82307fe20822e1c3ed05ee170a338c3ed0ce130b60a4814313c9180e11183f70c06101c0c4460387ee110c0ce85f982ca006c6168973197117de30185f906da17da6bcc0ed019e02dc5ce40ad86d22cdc00e80ad06592cd628f851d09c2159c59a4acf9af2)) (q (ReplayFast.packedGroup 6 0x6fc2528487088610fc206840712ea310a0c5c55f0a2e0c740bcc83306de20c2084c3cd0211049e0a981788213062c093810906720dfa0c5c15f024e071c39883311a1a24b40c5844b1699071e0af8127067204241398c9d038d09ce0af812707c6071c13c8273024e026c24c80b101d9126619c8053147e2e7400b80ac87c7057c0938109013632640e34127879a049a0acc35306fd049e073844307ee049c2a881590f0605b453488610f0a1c2c41384eb034a044c6068dec82b3039c093844307ee15442be8cad0932056423b885f10ba1fb4426815307fe0b241f1457d824e110c1fb85511b0e30bc2af84cd040636d439142038376080a2a8c47f043a2e02280c28912010f9e1fa861e824f049c0af816d0f060f9c3c2870b1942209a1f3c15f0f0605b453443318e16325c41342e188fa327a0c5c2e1103905b623d847d1025049e1e6815f08ee039c0b68499024e32b40acc477031611dc41186ab1022044c164815882db361c0b6418b831625c40dd83e682db11ac32e836f0661049e3f6873302da049c5db44bb87ea154a253c15117fd1296029805516c105660ac83ef0ade154c29e8b751b322edc41041598e0e056441144998e4a1ccc345877d0f0211441c783ff093216042c18587172614d42808bb71af60f021f3c6ab191a1c1a0b6c1130d7904361fb810c82d705ac5718a1902da2ae20b5c16b02d205c450a416b942605ac55742e18ee22eda128c06d00ea06d20bdc07b02f504261b482e101ce0d9c1e68251038e04221eec1a5029d0b861b3815e82f701cc0da40e781360fdc073836702f5039e04d80e707ee0da40bdc443044203ce079849681cf039c04d82e102f608841fb81af031a047c341417b90c60b841e6817a85d7005c60c42e181ce088404d83f702be06bc664818d048e2eb410680ed013e0324431822501ce04441708157079a353c233855f0a2e0bbc211831f03721eca170c09b04420fdc0d7818d044a0544073811105d60f341db82e107ba101468242e1925e1f4c0dc82e087bb15441b7891b122e1f241ff813115c10bae2248c2f0abe157428b8b3f09320f34177842303720c7c3d683ff0f5d0b9e4438269117503ce4bd80f284a7277469041d983b21fd41a587fe83b30d243f741cb859a0e5c12983b8838f07640e3873706de15f445c417b82f60426084876d14d624bc40d81cb0edd039e43180e683b31db46908737125e206c0e5cd77125624240a981bb03b1071e1a4874b1a41039e04d80e707ee0884071817b940e1e0c534815791ae0b9c499410d8012006c6c140e787ee026c11080e301ce042419884a502ad04260848c3d14d5042623b8de106de2044086891a81cf0fdc04d822102be038e0d781908137026c07180e719920422073c0e301360fdc2218c9501ce3634110817b038e09041e6836908fe2e040af8061031208240e5827d08c60952173c945114219c448f42e19aee24ac48481d985920f9a0e5c09b0442038c22183f7192a039c0bd81c708fe2e040af805f079a03ac1b48a5700a20ee41c3839706c2281c6c680cf10c60a4c54582e10396341c6a784670aba138c0ec8a328397218c1ee8a071a9e30bc2fc855d1466072c253849d061e0c343da42e190c60ff417582e71a0e0b8425d8ce71a0512ee46187d31aee22340dc8c4685cf155c6a784670aba138c5198a8b03b3072c24e81d90f820c443e541c787ee084c123843b035e020460783b882f7038c04d83f7088632540738d8d01d60da4110847f1702295c5ed8b6115e2071c05c40e3813608841fb844301c60da425d40e3813608841fb80e3079a0b9c1b380eb01ce05ec01a827d00361c841fb877f050e303a0bdc3f7079a295c1dc83990e4205ec6ed4721835e1a860c48683848e18660cd816482f7295c02c816302f609040b1843b0d06103c041830900f61862341c1a10c3307dc30c417b870e091c206817b15e1154636b85510e0d12963b781130df10cc63b68a6a82f707dc0d180c3066212945678683195a20bc39b845503720764631817b09c91a0e5678d4f17861a842e9c55d03723692252ca7f140e174c3418cad18c6340c3a684a50e7d1a0e5038dbb0e96277466d88648ba71db46dd8c630edd0cc64318a7c85cf0fdc11080e9888612ea071c09b04420fdc22182e7079a026c11080e300be06bc12380e919920b1e0fb823483e72e4c28b8bb7100a204c0f987f882af230c4468909103609a43418bb681d301ec0d083090cf9038e1fb8033058d026e0ab80e301360da422183f708fe08745c0810900c20144074811f14a22cdc03c85d31ab503a61b483f7088630fc1dc40e381360da40ab80e901c60cc40f6c315173903a604d8b8701360da40ab83f701d2088c1988333085e10e421e831503da0ee22b9cce711c20dc4484410d837604320f6c0331bd600cc09180fd14ae15cc06681ed017115ce2b981fe8d4335841a68c768c070694377416f905a09a4419409b813611fc1fb8443043a2e04431816e89b7136c0e6416f813611fc1fb8443043a2e040b78bb506c2039c075821d14ae37d40ff80cf037e0774109416f8136055c084847f07ee110c10e8b81079a05bc1dc843b072e0e641b0806114ae01443018d45003a035c10b818103321a8463989e70d8d1a860548db08c07018452b860301aa03ac615460394ae) (q (ReplayFast.packedGroup 6 0x61467189808e5f1cbc4de47e393720a7c3f241858fd206144bf898902fe1f8c2218445050700ec1414039807202d20c2c18512fd1fa620681a9035e25fc4c68bd705ba257a3f3c0c313091c96172871f88861104392871f067e249408b86f88e4b110c220844506760d0c39247e584f626d23f1c01b001612aa3dac27b12c515c601a85708133026406d47818a4a1ada3bfc45315c91df60fd81ea8ee302143b5c02f009d17ce004801b05010e561f683948bd30d9c37445e58bca0cfc1a485f28bcb17941a185e88b5f02945bf405382a6014402a80530b5d1da6028805518091d8602a8053037e085a3abcbcb03a1072600d801903911cfe1fc84b28e6f0fac6de427987f609e467847318102019224dc49b04751cbe15189ba8e57158450544d989b210841d547259196045c36b4685889e2d346d64671828e260232ec68513821da2303c1170c250b9639280a505ca182c338865d097f045c39442e58e4a0c6c221844105ca0d2437288f3022e0fc44a38b5e85cb027c24683390e4a0c6c221844105ca12fc30387250636045c1f88d930dc512fe25f86dc85cb123c24680f700b21cac19c848d08861104172860791e60d2c5dd887485cb0ce4246838505ea0fc41728607075d1cae221844111ca23ac394c3f102651c9e21081cc8e4b110c2208445115a229c392813307d622aa392c443088a1b2c08b88a68e3f110c22288bd022e1b3a2fdc3f30bf51a0e1c48c928cbb110c32e467b87d6364a338c441088a22b405286548cdb199c05288c28ae3110c22285708cbb02943274627814a183230fc27b12a90c0e2468303070917fe22c8db282972f340a5405f80be06422fec44504462f822fdc119026517e60048b408bef045c09943e386d20f8a033c02900cd17be38f81170cf517ae0ce81648427116409882128bab0ba414a459d8016013a025c11702261c52011c0230095007e00f804a8b27113c22687968b0f0d940ac457d86ca30a22b6c007003209fa278c01b0032354a275ca9b15391266313860d0262198a243c921118e0d2449b43c5878a31f41dc425f91aa0d4c49840ef87f203ba099c25f082604ca12fc25f08d10d3e1b28301069d0f8e59b832a87bf07dc12443ad843e2f7a157c455055d0a2e1f8893a849f093c145439b977229ec62c4331808200fc06942ef813e3382173c0790ba10b661b48c2684fb02942c4427386d202c43b5426383c217dc1b8836f0bdd024669b809116d5096e21d842d03e1093623e81bb093908fe4f283bd13d907862ce81e10bfe01e41ec85d4842706f40eb41f387d614cc0968c5b03e606b20f0c0790baa0f5c0f085fa83e704440a8818883c307842fe838908960fc45fa41e180f20f4c2ea41df93a60ee20ecc23f0bd60cec2ff41c787d60f7a0d6c3eb1b81062e1f58c3882db11dc0b6417588be07ec2c9402585520094025416f8aa2057a086c10d02af12040ba8c7b17f90436281855309f62dd41cd823c8213157c28b84ca81e702945dc40f196e60eb4249840e81d315a46dc40d7832e3552057cd3110d60d3446040a980be06b204dc1df087d01fe05b81f080cf01fc033407580ea33da008c09b0212088c0088369193100461e681090446026c1fb844301e60d9c008857302ad004608482230022015e1fb80e880230424111816701360fdc06f83670022015c1b08863144202a408f80af16a627c42b683b7081a31ca054c3f701ae02a2073c3990219015e00883670136039c02b836110c6288458582d71605039e084801106ce088c04d83f701be0d8443183b701af059c0c78191033230444f88ac11afe051456b401186ce0424111809b038e0044054811101ae2f0c2af8b9301ce2edc0ec40e781ce0d9c008809b0212088c0e380a90222035c1fb8bc30abe145c08f81ff06c202bc5a985f91af2027c18f842305dd035e56781f2815f06340b2807100f606746c240a987ee063c0c883b903520e640b24011838e0d9c04d83f7140e004456780a9072e0ee40888361059a33b459a8c1d025603c4057836d05cd02be51482d9164102a607380111a8e07fc0e3810901360fdc05480ae8023042411180e703fe06fc25281c706ce026c1fb844301ae00441cb83b906c2218c599812b0abe098c28b830b085e096c0b7818d0316027c18f85f883170d9c599855f0a2e1fac0cc80ed037e08340fa80bf049905be206840705e62faa06bc16f0892042407381ff037e071c1b3848701360fdc221818b06c207841d9843f062e2d5c06b80ec83c306fc11181e103be084c07280d7019e00fc057418b844606440d1866c82df042407381ff038e0d9c111809b07ee110c41485c5185e02a40578397077204ac131830b031630cc0b74263890e06fc21f826303be0a5417882e9186a0842057c223037e129427880ae8153035c05480ec815f088c0df84a5031e0ee40ae8199087210b4057801d01ae02a404e40af837e02bc01e80bf1bde03b20f9c1f31a3d071e0e381090446026c1fb827d00360edc139427d838e0424111809b0661071e5b280e702120fdc221827d038d0b364e68c2484fb07fc0df8367090e088c005825503be084c0728b43057a013c0d88de4838f09f4166800302420ec418b81c686630fdc13e8009024209ce0c78191035205920e3c10901360fdc11181910362063c0ad80e703fe) (ReplayFast.packedGroup 6 0xc3a7458d80063592198c0031a7d0bee0018bea80fb000c03e42ef80060bea00ec00300390b9e0018b36851b0fb4449420b87e604641054263867632020f0ca4119fe01a20ecc5a51901073e08b838903723744689412386923082084c21f049501e619f887c808321b41378894801b11e44414003800600340fe85ce801b098c006804100f20cc419c85e30b9a166c2cc8597089a04242334079800607dc5c285b50b220bbc09140438822106c6184041801a168201fc221049500360218d45007e176402185c9000601e465785d11396157c5c9804106623314006809f0bce2ee42dc8225039e06e42d940419396157c28b8b9300f2000c06e81f70b66360448a858d0b5208841b3828d0e26175a01fc5d90086010401f81e105ce07641b0885f195e157c1868517172e0c7a173c04305cd17662c38262884b0294679412386b6326a03bc29f154501be1868424808b0fc41d440038006010e131834f0e81003e1118188800701e42cb8003022e175c1e685cf008607ec03c85d90bc220cc1ff85da8007173c02181fb00f2000c00783cd0bae35642ed400f87f201e46a280dd0bb20f6c6dc855f1726074c5db85b90436004466388e104c5000e03c80450ece01bc03b81b5001e000c0918597034a010452f4043942601e44c685df0b66000c0078cb100f2165c021804107aa0f442eb85d9022e04c452e4a1588f6154a3a0c35b06020f5c3a04a1397e6173a4c6c98d0b9d282e1f886828bc70d6c19845cf8082294a2e6c041007e0d4c06945cb86a6313a2e4c5c906960d142f145c98ba20cfc2e745c788ba11d22e2cabd154e0ef456145958602103a022c5cd0b96157c29985c504c60c041ad85c5008a00fc16283d707a609942ca85c7075617222e5c5c507b22f0c2e545b5889a113c2da410b8336042a502cd6b039e10742118d1894070da419941c79892071a500c0ed02be2e724f2c02d13ca013c0388c7901fa2f9a4f2c3d713c927fe055832e93fb0cfc1a486dc93f700b409449e5805a2fc22dec1fb08be16f24efc03302512776183840e93b711dc23e8826841702944e44099841602621d5c389022e0eaa4e9c36f06da21f204dcd65013527365d480ec82fb0fcc0d2811502f924ee6f8877707de24ea2a5c2230cbe19541b98678813b070c04e44c1898208ea109c54b1912084a06bc0d70461270609d8199032a061a4ddc3f11119263623281fe833f1ea40cf87e480732d9401c4987887622c2319c26d0745128e2518202886318cc052880083a329ec0e8410b886210ac21b843d0215025604a80b881671f2448d89110e6e1bba055c0ab01660072093c3ef024d02a611080a88a8311dc2a0491d86ca24724afc42912bd1fbe04287ee81df06bc077430386b60c0a166c4650599038e1fc80e29303020c60b472187f21c824bdc3f118dd21fe2268dd482b30d9c0ac42cd88920b32071c21f01c50e761f58d4c838307041ce487190e2221c1b8887e92eb00dc5c547e5885e290a1e7c3cf0fca0a94150829d13f90f3e1e7897505560a9c5004975963a0ab44fd43cf879e2c7a4b0cccb1609257e216843b086620a24a3c19f027d217642e81908a1b143459845fd87f217f24a2c45b05120e2409883c2926f0e24525492b84422ef248ec3510659025e04b8c03065924161b38384851b110c14648eb87120fc45ae8a4a91c3111462848c38a7e14cc52543cf879e2c9a223c21f088d07260e4825c917713845b748b183de07c40cf810689f30e245cf44c189f2075a0a6c4c10299223608b87268a6b14d42ff486595a60a7456845558a2e296c2aa47278ab2120c29b84e10e4e0ea242fc34313952176092812907f2142242cc30d089a30c2419c0791a8a155c2f048318376277a417c3eb14c51b1612e828e8d7f1afc41782690d8920be13786be856f0adc5fd482d8aa610641d344f384de36a21f0c3e109e60812412c3f107da24f2046c08d01b1208e411882506b22402414c25d052520964118365104a0d641b6891e904b0d644994823904624741b28bc89047281c1f6833914d120861fa83f10ebd20761fa87648fff045c3ff81d282fb05f41d4481388322d223ffc59f07551ff608b86f08ff70d941c247f791ba0dc44824245843209123d4c42f087a07ba223c1af04850f3e3f282a914050e8e0528cb7064509ce1d1842f079e1ea4617855d09c609cc2238c368f530ce416c45b196b624521e7c3a31786157c28b87a90b620dcc48183cf1162132c43f47a98b620f3447245b1888e16c41d184771bd109ce23087f70f9a0e8c5e1855f0a2e1edc13987a90e270cfc6b14273885e09cc23087f70f9a111c3cc87130fa11fde22e83cf00210e8e21788ed0fee11843ea8447121611ec18887fb0abe15745c98517037212741e689271b5a0e8c51888c5085e307c48588ed0ff610bc3fb855f0a2e2e4c1328a31118a11743fe892704ea00423fec4610faa36b408b86fa8ff723b423087d5085e2ce43fbc339067e0b64462459d8442091a083c10702750ae604382b88217042c0b242b5856a175215cc2b90b3a2d423f7cdd9009d1fae4b88c6116c51fa619682d918991f963f289ff05462c8a3f2c29b053e281231ec99b13320b744b041db9076029431e4185830a253c05fc985017e25ba0eac38106c106164c281af088207fc4c381db03aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc6fb824883cb034c0298a19049612540f281ed150905ae42f89d282c7031c38c405388ca0044069805307f6087c0c481f701ce111c035c2250c31014e23280d314320794029836100d6110c3838439086610ec21688b1182a29da035c46501a628640f280e702c6014c1b0806b02d61c8c13282cd0ec6119a0f2c219044a090a05bc2bd139d01a611283ac80a711944e583f703ca034c1dc839903d2014c10f86a080a7110c06981e5077210ec21684330872286445880b703ca0ee4219842d088610e4069843b143222c4695839903d20e5c1ef824b052608a424a80690f36014c01e80bd06fd014e02780c1000a0d5c1c2403d807a00742e9805283d308646b741e588ca272c01c83f701a61e6c3b580dd03ee2d942218249019a07940f483b104a91d8e2af85170ec528761a288ec943307dc0694a1387da1e7a30dc3ed0c3501e669080789417029468e44ef8eda13bc42f49ff881a15f20a4cac113e2052457549fd88fa1ab24f7ca6f182a03324f0c4950321274e0068a6893a3044c34248199032140a0fac1f5194d273e6088de50ed501a60348ca503c11d8e60e83f50e9628c41f68762937f217c1a5874a92c306644f3493f889211dc6928bd090e3112423b8bd107e20fd434347df880a0f3a345c7df1195016e309805b0d151f7e6ac87de835b06b466c439f82060e7a323c81b10060cec404405f87f2017a145c3ed0515191643886450622191a469c74d0eb20cec3b748cb9a7a232a438c30f061a192a417c26f1415204e02d87588fef34bc46047df91fa24bc19d88d28bdb174437c86e506761b5a280c501114101062f680408f8f1d3402d864884ab0954515432987e20ca23d7c38907811e6e65289dc86530fd43bc407786522a7c1548076828301ec0a0473b80f608ca1dfc389077e315c1d4471980ce03da300c73b0e3117d613587aa8bdb09ac13488ca8b5b16b460e45e58bca17b4300833b0be91e2e18784f28e771fdc48c836d11f51c663fb892c8ae715cc683470787ee0ee22c9c5930e0d177611386188ba729d44ea829f14e516ee1fb83990771163e4e785d30b1d16ae5d28c7d0485163e4df89d089ab002c149424797a631ac12340538bba16ec2d580530b1d069e15582a515f901260a381a709aa0122315ca6511fa234c19e889c8c4705fc39d45b58b6a21c44e9888e838f071c66c45d385520a7c53345af91e624441b9893e883f258420f8cd313dd164e16486ee8ac3054c40944cb88a633f220fccc3053627aa20bc07b04690d4e2ac853704da0e9c20f8c8084c3345c4f040d386a609841f485d301a6105c31587df1786157c26682030f1611fc26583f50e32086c47087af1b020d2c1eb879e8997174c06984cb0fb113be1a688a516da2cea265c3f104c3034c2e982611a362f4220bc0d30ba60d4c3ef87bd02b21ebc19f8c2f0abe145c26585e90f3d0d4e06985d30f7a1f441b687c681a7034c23c83ed17a20f346a740d38ba6158406983ed08f20d4c2778bd1089a105c31185af0f490d4e2f483ed08f22f44534879b089a164c41787a481a715841a983ed06ca11e468e809f0666099406945618ba60fb423c85530ac211a45348d4f07a62cba416c4690abe1584299882c8ba7113c2e984688643107c19049df82221a122ffc38f07fe17fa4e5c5e9002103ee16480fa931b2c342068aea80bf1da417d805f00f925d6466833f11e903ee07d8c1a83bf125424981de838b0f5c43140ab8162086c25281c501550b8e16482e2838b07140ae8923811a2d82445cd5f0abd1fa608b8dac8b670f5c00844ef88f229a20ecc3f504d20762087c15d021d121623f85b2841310443f4410b8412042a04ac1e50129063e2448485032213bc0c7481388f2308a279c3f109e51c8610f87208fd3120440941ed83da1fa22cbcd3b0b2d220e13484cb1462236a3b3c8ab06e622da297c3f911c1010e53480431b1101e603c8345069622ba069c55317a214bc209844d089e0e9c3dc408b81a6022c05c46238c460cfc312471388ee1d9a045c0d50116034a167c349059d153e38983490a9d21ce1f6892290df367c6a047f78fee0dbc68446278c4e0622436c0a518d1217e1fa83ed0e79076640c81d89067135c2718b6a9033106c18e479b8f360d2c3d5472388fa11e4391474f83321d3a3d4c36716e11d9e23c87088e9f04ec0ca81888ba327f42e84357860e0bfc605427584ea0d5a3a0c3ed116d1c4e4628343115d1b3e46a86c59b0219da313c57f0319179e1b6892c84e30fb41648da0815b09c405645e384423262083c7a9020d178631386ce87cb0f9444545df8cde016c3bc45db819e077406a45d987da20622ebc2fd060a01f22e8c6cb06861b3a2e7c22b00f917360c489df03190ba617486c485df06fc1128d2d1b190916177838483870894122407f838601fa2e4c4770951074618680a503a20c7a2dcc1b9159101e603c886e8b6b21c41b7837310e507d669581f48b6717f40af428d87e20a320d6c5310a7a06b216bc36901ed0b4e16b85b305a60b4450d45b395fe0b7450e42d7943e2c2416b8b008b530994501458d8b1a07c22d2c44d17a1168604080688b37045452781a51bb9000e00189fe8b33000c4ba40ab800602aa04dc00301350f8e00183e28b2f000c69c40f1800603c2113c003044d02b600180ac8b23) (ReplayFast.packedGroup 6 0xb3a02ec05d074d0b3e08c8d5680bb106c02e8538815f09bc05742738a02250a133c4770232099a02ec51d00b902b605683e2805f00bc1404271859e1fda133c553190a355a12fc5f70ba1096e00d8d0084ab0494021424d86e2192a11ac01901b1082622785b903eb08d40fa85a5041108d605080391b6d08260fa8d21014200e447a41f587da00e441280390086028435a88568237207c2af84cd040503ee05281d3074a35a2050c1f507e2348410085fb026602a409c811b04ce281c5e8856f089a14f432b88ff11c6028407d41f587e217dc0b68bd1082a113437183950db504e641684130822324a057c26b10d102a668e8411083a2f1a02fc47904e1014e19c85a88087010c054803900a61c4c37d88250271014e01c8053104a17da029cdb7124e209405740438086017c029404380a607d402180a9097e18540cdc6d90e1202946be84f3117614ea021c0a900a6066c0ac8053015200e40cd8825119a010c2f48896833700e4412866f03ea36dc50588cc8273285c37340af942e23d2054c0a90412014c07781af02d60eb40cd82348153093402980ef04120fe4054805f007205740ad848507f2162c0d78bc30abe14cc224846502d60fc42ab83fd081e175c5fd83db04aa0e1c1c58139015e09cc6888a090b6909565fa86bf074d0936104805300be0932104c44908ee35c4104824d889211dc5e8803910e60fb46e3420980a6038c2c581af07f20eb42ab83fd081e277417f8065044e002439041f5843e07a61fc80dd11c1017e07781af043e16740cd805f05fe29b2091c21f035e2eaa029c03900a6048c19485fb0bee1a32091cd7500a707a401c81f506521c043bc81130412048c610833900a5048e46681f7132a26441268123124d09361108bab08161ea2104c03903ea1de43808113065208244938c21068623d2104c03903d207d410485df0ef21c04089824d03ee2832126ca410af9082633788cd12ea36020f4c209007221c40f4422b8b3e3332104c1f5045600e42fd811704120ca4293871c845707d401c87db13a21de20fac039127d07b613783ae83d31a342fd870081e30af4062833280870d2c134804280730f341eb80f10071079623d84791aa2366a0ecc3ed025900e60ec803907ae0b340d5847719be04b66a483e480730f5c16684670ace14b40f28039025a281c5e883ed05b60de4498412d859a119c2b3852d025a1594285875d1282227c59889308073079401c83d703d207b40b68a6904ca0dd416684670aca142c18c83ed11fe250444f8b2b05ea097c3fd41ed87ee0ee421c85ca83d3079401c836508862c943c182cd140e2f420f2c1d9059a119c1eb8a6b0ace14b41f68bed06e621e445288e883b3161c01c412d91da229443e40e788ee11e447f40438086157c23384111a29010e28b881880730b3401c84690abe010c2a78d21025a039c1a18d96825b0d2419f83ed11d1010e166803908d2157c02181e501ce37cc1f683711181039e6af88aa80870b3401c81e50086039c6c083ed0ced039e1f68d8106e21992021c3ed1b02194a01cc03908ca0f5c0f483ed0c5500e60ec82cd07f600e410d80e70086119c2af851704b604b413283b9070e119c2ae8d810c8a0932073c1e501ce128c6f9412d84aa21641f6843081cf0fb44004039859a119c2ae81d901ce0fec3a78a0700860c9c1dc8387025a00e43a08325100a22bc188824c807300e4073804303da119c2af851704b60fec1dc842d087607d40d1849e83eb0fec0e580d3031218642e182d5163104b60ec83fb064e0ee4216843b070e0f5c01c80d3059a119c2af812d008607b4073874f03ea08ac2c8849f03460624207815107fa11ac1ab8741169623521abc3571b0219cc43f864286af360432b4327859a119c2af8043140e145c132825b0e8237cc192c3731152228c13888aa84b728c45b38d810c9509566c0863083db0fb431d8d81107107661eb846503b226fc315847917a211342258877069622a20ecc1d90087010c534847b08f2342c6c441d98e96217c2368d810abe186c28b81d883d3281c5e88449089619cc50588d083cb307453584790d8a36220efc07b0461041621c8433130d00f662f8d8d033200f205bc3ff071e158201cc3d70071019e0fb8446807302dc0d7803903be019c4ff80b680cf00e44df80790071014e0fb80b100a6019c06a40b781a602dc01c81050b0e077e0d581931a4106ae6868a1d111d064e3b6834d10bd05ae1108baa820b119401c886301a600e419c8bab092a0dfa01cc03901e31194008405386d2178a01cc3cd00a606bc0698053007207dc1fb810502da05ac1dc840d080e257c166877505e616b4078416b83ee04140d981a30ed62e8c0b5832713dd05ae58389f102d60a8c4c64105844a317c6c68105007b34ac0f5403980a606bc0c9803d143200e402980d308ca0fdc07381ab077204ec12d8c1506c229da01eca190072064c02985a101a60fdc07381ab077204ec206843b085a0e5c03f81f10526036c1c180bd018200f201cca190072064c02981b30ed627ba0c9c05301a6317c0c98da30b75014e1e68052816f07dc084405380a6034c1fb8a190496079424481e90492077c05b81ec83bf1224221870703be10e421d80bd116107b62218327064a03341d88c0083d3014c06983f7143207942168707064e)) (q (ReplayFast.packedGroup 6 0x7c0fa811107ae064e0c9815485af03d40f2813303ea04440aa8bb704ea13842b48469079a0d2a07ac1e501ea0b5c69285a500a6055436f82e382261d5216bc0f50672280c13281e504460b5c02c82d90ab21694029850f11e20b8c46d42d983260d0c13ac3f110e5064e1f683f111e103d619c82d906d2079401c8275022205540c9822301ea0c5418983548a6312a41a685268a53237c19f88b68a4f271c254451b977204ca261c4c316590ac6158851a8a4314843cc83af84d60fc41d7853b09c20734210841d0af114961fc81248a43034c1ec87d2898b088c24884c4859f0e2416744f587121fa408b85a689b3096c14944a7814a0c8608b81d30ffe0c8426f4189969e0b8424181a3022213d42538188885b14cc08b84d8880311ec200406184460182082c42d020903c606580f0820b10a408242df87da0b7a28bc35d06fd13e60b881730971053e364814f0d8513de4508373110913a63d184a907aa1e840068a1319d112a644b84e911221144146889307fe225c00684a889d30f4444a88931b6a225a233ccc90249112e0d780e301de295c4b0441199761f4a0ebc41107aa0f343e986f9078211640dc813103ae13a42a189330bfe24ba223c3b7182e038a208c3cd0822010c08886850faa155c1ff87d088231f3c4ef80388353111c4a38a8c82b7086c0d4815a835b02941f04133835a04cc1ec881a826706b41e98817089611a42af853302660f842088111007213da208c4690abe2e4c0e6841d0bb22f42099c1ad07b2206c0998411102a13e40d68db907a6205a208c3d7035904ce0d6813307ae2052099c1ad07b2206c04f880b07e211ec0998053066f04440fa41ad8822149440d81ad0fea149440d85170a4e205c22584670aba14842af8b93039a108c225880705120cda293c3cd082114961ea84108a2f104428b83d51035145e3fa8345100d13e62af84f919a91046208881b0fea205413583f10a2e1aa408b83af0a7214742de880716d20f8228bc7f5102a1e24354850d84d60fc408b8ce50fd1104640a83f1082113e608b86a889ef13e440a44f197261fa21f2c8130ca90b2608c82e084e713c4513425999f234d449b42038406120a049c74d064e281203ccda70b0e024c100807900720444532846d09ee157c5c98517039a108c3678b8f0ecd01e6049807908f22e6401c40798126161c6d383ed00f108061ea85b28127161c1e683d51b4e0f0413985b3012619d432086490cbe0b2413483e50a92153428c851104b1024e6d383d5079a161c04982730782080444e828911f908061f683c100be080445c850b814a2812139c3d501260f346d3827284b30fb416f8a3105ea370a049c0930a16103453683cd1b4e09641498ba300161cc416983cd1b4e024c285840d07060a4c536801901860364524450b8a16369c1e683f70baa103a285cda70789024e1fb844314ea29640498b9d0aa234aa283c885029e2282164c6750592197a280c0db14dd13de532886b1b0218fa279cb5905a513362288b768993373438081130ef112be0e18990894708645d34355838200e2141c131151900ee01d827f06aa0a0a24ac0a50cc112261ec804f000e00ac235c0b901a10186030818c889f27cc0a38aec847f08fc4f943e1889e0f8445e444f889e0f64440444f9102219c1e888bf118a11dc47543e187aa22020a9c38f07fe054a159cc5b0a7613840e6841d0e4d06f61598ba2824f1be4429892f0ede049c40d415387de054c0de83e0877f112c1df443b841a1862218c30908370d9413d4415837220cc2c4441387aa09ea208c5f70d51100618780a50af5003e23e848309ea0b840888b4f17fe068c0a8800e8783245c4a1837311f1056e0ad818c8643147419043bf88b211443f043a990be2f3a127c62d014a1ec2100c8b904d22212007c3f9001d071e5618aed02e2288a01ec22503ee00f20e1ccef0dfe044c3bb41ad822200e20bec3cd19490556241840117a1053e1b9801e829707e40e1412f826224540d2814a81f7145c5c980fb0a05007e43c801f10ea104443b800d07aa21ec2258cde824f0694093401f803e045c360401f803e1fc4208887707122edc26e85370089007e100841110fa1dfc43b838910f20ffc1f586c1022e0ea40d681c7077e14c429d8151049e14a4263850709ee17fc1e084c9095e1e5c0978c5f02aa20ac0d2817d003e053a208c6c1079a21d443c838b07d6045c43e8cc107a221ea093c113024e2fdc6f643e587da3662101c4f504050f8e3f9836f0ff1072e0698a5503960f5c2b583b7079a09641ea877503fe2fa420f87a10d8e2b5444c41cb87ee072a0e0c121023e007209cc5250f02044c39641379bbe1d1a087c47f038204dc08740538272014c534416182be05821efc22f12e50f0e1c483c2878b0f1c63843b195be050c56543a78ed209421d2c0d90e710e660388c0885cf0b9c197439785262c1a1c3cb4d03a50de65398a77053a29d21abc3fb033204ec1e280710c4d08460cc855b04210d461fd8399023e0ee213cc43904f20b9a0e8c11303a10d2e226844b11cd0d2601680c10b190bbe33780a5119900f601e846105dd0ca605286d6864f1d34052861c84cf0fcc1334325973e34d46b941eb88ee27f2083c45f0882041c0f5406b831a064407f806a85b70d445c642d584d6143449b42cf87e6) (q (ReplayFast.packedGroup 6 0x8540ce8201043e162c2218bef0216105c5d9815d003e0ecc21f827900ad007e00f803909ed08560d7821f07f603bc0c683cd040215fc2bb8286802306bc1fd801112e608542a3405780f20dac02b4325825a0f040ec855f1abe23da096c12d07aa23ba096c12d064a05d4300432587e223743dd8a1516ea1fa4370412d878207642af85330dc2045c66c88f681a304b4068431b863613ec11d81788637362428183ed0ece23520bcc83d02f201163578079106a045c192883b03b2157c2998079106a0c6c41b838900890c9603c88350d5e0c6c0ba88370f1e116427884e516f50c6e41c883d07da0f3441a838b07a20c6c660883a8637045c357431396fe108c64141c186262fe204ec09d03810c560ec855f0a06348423d824280bb0d1c02e835285c72dd4395407580ea04ea0c0c18118fd0b66137832085af01e42b942d5879a0f02169c35901150a161b78dd685070fcc08c8dbe84ef09f40528d2684eb050c574405d84da1064240805c84e3244448d8d290dde099e1f5888c84bf2d3c42642598f8a243414186ea849311a42af8b93176e357c40742438492247c12183d9110d0926124891304860f5c44342498ffa1ca2121c6f10492247c12184bf1225090e124891f048611b42b3852d00f22294485424987a224641ea891304921f2c0ba890b05aa238a124c6f107aa244c48c84f10a7e09220a6c13109e2045c0a64249928a238a121c243123e0d1447142438de2090c3e582491226238c1e88919128a13c429f424991c60d0403c890a848705d4485834111c508d60c889fa8457248437981310f9908a603c828a844b17fc2a18585197908562bf8577079a0a1a0f2c22518be08643118d6c83b3014c23641ad86ba022a0d4c22900f9069e23f83de8327165c11a8214832314240c8414183fe0b4a087c4770b61040606c810081f7044c08b865d0bde0e6c3a340e7845636ba058c3b50a4902b608b82e2811707f404540a983560a0a045c3d5015a022c05487010dbe0dc437940a987aa022c05680fb171a064c073408b815a0f6407d80a90b8e2e34058808b021e1b9c16a86fa821f022c5c685c7015203ec1ec80ad01620e2408786dd0dee230c265410f84ce33241b8868081172e342e380a901f60f64056808b0162045c08785211ab20b543de410f822e06e4098810f151a1d5c0a081a68163053c058879f113e04c413381a90e7902c608b83eb19b214ec29b84e11a860a143d1408b971a02c404540e78f72039c3ed4155843e1cfa0a9c221178902c660880b1057e128c124414185260a5400d814081f70f5405485c7171a054c0b3812501f61f7449c84c903720fcc4c98b7e81f711dc0b382670fae1bf407d85b082a7171c0a98cc90d11054e05685c7171a054c3dd87dd06e21f3a0a9c0ad0152171c0a981171a86137429b8cd91252054c08b80a91a86137429b8cd90b8e25040a981170152350c26e853719b20dc42e388f682a702b42e3892111de046e1b8893881f70fc41fa83d50ee5034647d87dd11a2226c186833d1b9102b61bf8383081a31fa054c0d1015a171c05480fb025902a608d80d1015202b42e380fb06e20352096c673014a234206ac1ad0cc502a6056809f0b8e035405488a881ab171c05680a501f61942068c09f015102c6608824a815b027c05480b1015a171c5c680d102aa1b62068c12d013e2e3406880d4825b02b40588b8d0b8e04b454681310432087c351867f02a61b520d5c947149a090a058c0a5016202b40c980fb0c29064e2e38b8d02ab04c4546812d928e293412440b18162046e04f8b8d01aa145c63f89c5091102c605280b107b2007c08d834701f6193208dc0ad023603ec1ea864e8237171c5c6810f01f6182a087c131022e2a345228ac081f72e3407d40b1814a02b41868b8d07aa0dc405880fb8442022c068c24b010a1222058c4770cc2073c30640ad813e02b4054c3d508ea10bc1ec832f0ada02a2056c3d5171a02c43d583d90f2a09ec13580ad05da29ca058c3d507b22e3413d80b1003e1a4407a87b881630f541ec80b10b8e2e3406886990f3a1f5c07ac117075d034605280d10c4213a46298389064a1e62068c0a501a218a462980e786e21f32068c33d04da2c0a058c475013e10bc2e38b8d0f821f741ec83d50f461f6c05882590f6502c634f8117123a0b5429040ad813e0342054cb8d08d5014e02980a9015a039c03c815901ea07d2056c0ad140e1692056c44d08d20fb402980a906ca11141f880791a4a2c9408d40a981520cfc6c480ad07e21692056c0a9067e362405688c907da1692054c465016202b402980a911e218ac47f88ab1786157c2f480fb0ca502a66da8975115e0fac33d831b015102c623d84790a5102b603c805380a609c4056812d10dd02b6029827107d6097a029c0d300a6027c05880ad02aa064c19b810e8327027c05483f107ae23c20aac053013e0fb4054412d88f200e408883ed02a9043e2268386815b014c04f812d01520fac29880390222074c2708569178606aa029c1e5021e064c0ec8111015a04b429383eb00a607d20ecc193021e079413a81548327079401c811102aa0f5c0ec410f869a0d0c00f83d706860d3400f81e5015a03d60888192815b03d419c81e5088a07d40af8a030ec209dc05682d9021e014c5bc40f583ca03d416b834d0686) (ReplayFast.packedGroup 6 0x51c4cf8199002a265a021c9b1006b008c17e8301060a261401a83d3008625e40ee80aa808711142218441013a1794069826f07e20f8417080430686191c2e7822703fd010e2208445064a374c4564035804626144a780350602004c2208445057617b406989a7028e26645d689a0806b0aec4db402392de1f9c02180350532008c4de89af01762ec44b682f917ca2ac2021c02300a500d601180130916103c2468441088a0f1401a81d512b900d6006848d088211140ea872e804b0f1c1ed40238046123419c837d0026122c2078443088211144bb802512d60b9419a886313720f4c17882970e4a096c4cd4025817626b2011c48d06720df41bb80350a2612b44a782ad001a0f4c156844507c2110c220804d0046009455881d30642138449280e9090d00d61bb8443088a0be414c82ad054e187a00ac0130886123c24580fd0b9a0492009c4070026110c22083db006a005400984430852109c2208445081a06140928043079601444a881c30e6a014e4ae895301862532028c443024a004c22080850ee2295c027800b051e18f40bd82550385010e0098443030a10340ca83c9008602143f781b504aa07dc0544043888600d4009800d088a256c4ab829b0c3d00d62068013002a00342218441088a06140928035008609ec692863d038607d426480df08ee12c45ca80ac802b110c0b38125002a059c009800d091a110c2478441088a10340288c1114ae258c4b28041054e07d40b1896680a3059c00a840d0086004c2218441080e0f6c2148427129625440e180510796065412a8bd880a3256c0098b590ae2256416889548087004c0068443088a00d44b282a90f6900d600984430882101c1ed8445006a266c02183c90ae2268c4da81450d7d010e009800d088611143f140358102004c00684430852109c247844505460aa4156804313660f2c0318035032a0a045ec801b1356090449582468087004c2208445091615c44db81e114da0d8200ac40d002a059c009848d08861104222838510c625244ce817714d2070a00ac44302ce016402180a9002a2642021c013088211142468443091e032407b827b03ea070c0208998802b05dc69084c88027014c247842b094a01440028055002a12ac128801303ee001402a801500a212ac12884431922010c054405380a6110c0c281250086032a04ec86f1195014e2468053032a02741ad8244813b11040d18443030a049404e4053830a014c22081a3088604940da8303013b25fc0698139093e070a029c48d0886109c2158441088a065c04e85c30dd2263c06980530d15034e2218441088a17b438f811710de23ca065c443088204940e1897e8157110406985728153110c2208125095d027622081ff0dda26a203ec3bb0151003603e84a9001a26ec0a7409b822e0aba046c50309ca0d8a03ec3d50a0e01f400683a903b101f603e801f095101f628381d90abe0e84006828d0a0501de1ea88a680db0e4c1c8811d000101ae1c4820680d3073c24084f480cf0fb43ec4065834a130c4b8403981960d2200fc039003e01e41ea811107ae0f342b98053059a0b8c559852b00ce04ca00fc3cd00720edc08f820104360d5c1ea80110242007c038807303620b2c03481ff01a608cc5468193030605045d7806480d3007c038806d043611fc100801100720ecc09083d7088606fc034806b0306295c4918217180e34ac59e801901360332035c069003e01cc1e683d7007211fc0368443052a0b2c03c81b1076e080410d801107aa0fec0c6820d00d601f418d886306d62ed403b407d8072047c1db82790382000a035c1bf023e0d8413c81c101560272034c03908fe110c03c820104360f54654808d01b201a45d78bb5185a01ac1b54069803e06c4034407798ce16d200fc3fb007208042bf815b07ae15ac1e683b7023e086c1ab83d50022048400f81ff01a608cc5468193039605fc032c9d9151e051c032401f87f600e4100857f02b6007c10d83d7079a00443b0807d025601dc0bf840d180e0bcc00c829280ef00e403c847f0ec2110c08f812b04020edc10d8069056e2ed41b582790382000c03c820106d60f54035c8230ae6281c0ec855f0a060fb430b8bec80d30fec207801f879a329400f406787c60d34452403980720f5416b40658b262bda00fc07904020f5400f81f50ae5007e20283d70ad60edc03c83c500ee16d2008c58b0022019400f81a900cd007e1fd81af003e05f4207406587f606bc00f840f002201a4100821f00e6189c2f58031801201940c8401f80220f5c0348201035e087c03c83fb02ba0d441cc801f00e60594313401f87ae00440d7821f00f20fec18483ad010601aa008c3d707aa00c400883ad042a08041fd8443043e125c00f867d00620ecc0ae8351079a0f5403c858b02160dac13c8d0e8063007c33e815d04020f541e6807903ae087c1fd844301c60ee421c8433092e00c41b581f5065e0f04411836f0f921bbc112891a82bb08041db898101c5007e00f83b701c6101410083cd07f60a1c223401f87ae33241fd81af042a0674100821f0b1601e42218351003e032c0628a5701c61414090849705ce0daa00fc3d71992007c1e6840518e21f7c061858e80af295c071401f87fa08541e6819907aa0f5c1d0814f09d2007c54681310782155c44d401f875a0f541e6846307ae)))) (q (q (ReplayFast.packedGroup 6 0x7a610f81e9047107ce0bb81f307f206bc2ca823883e70f4c12e8c13035e04240fb801104a60ff410f83f9047a07cc29f83bf0f5e0964123425d85fa100c1d6425986ea08e210ac171003e0852021c0430c0d0956021866c84a7010c2d7409d80860272128c04311a508a60218228849f010c66e424d80861f1a124c0430651091e0218410848b010c1f241278086049a049c0430125090e02183268483010c127423d80860f020e1c0430385016e021805a8083010c0204239808615ca11ac04313b5089e021893a844b010c2a541db8086076a10bc0431a5108560218cac8427010c673420d80861efa104c0431011081e02187ec840b010c42941ff8086184a0fcc0430ccd07d602187b083db010c37c41e180861c2a0eec0430e990766021876e83af010c39941d580861e120e7c0430fa5072e02188608393010c41341c1808624020dbc043126506d602187e08363010c46b41ab80861e320d1c04310050676021871a8333010c31a419780861aaa0cac0430cf1064e02187588323010c372418580861af20c0c0430d3905fe021865482fb010c36b417780862efa0b8c043051505be021807904de16ba01cc9e5007102a623f81bf015105b652b8b53046905a632780a5114d059609b80a50c11010e021801f062a05941eb84ee82cb01e4021c165008636d45e04165808607642af8db71aba24f20b1c3f103d905761ea892081db063421d80ec821b0cf400640e181c2043425c415b816604a20abc2f7001903860ab80e1096a12dc5ba84ff03a613e411e40f581ea00320aac3990275053e134800c828f09a42fa406b8622115c035414184d6003209acac502e22892095c3cf058a0032091c49113c1048620d8384823f210c08f884108f226ec358408184d6020208fc3d5108a07642af8d5f1085004e00981c8823b004c139410b80260ba2081c013073d03fe009882881d3004c3d440e3802617c2069c0130b31032e009816e8187004c2a8408f8026023a05fc01304b902de0098bb48167004c08140a9802610fa04ec1bb104d016611c81690409000609a8000807b00f43e64053802603742f8403d86de00d602980a9107e00f4121803506e231544234053813a00f402c82d307c2014c4514059816600341348319007a00d411080b703fa092c02c827b035e0f4409281ab04b22d1c55d40bb883e003205bc03d07aa00f405b814b01762034353811707e205b439340bb807a02cc05b808b0672003405f80bb176e137c28e80c3110622ca061c0b7007a090c16d8aa1120502ee375803d016e03740fc8111022602ec3af40bf807a02cc05b80dd03f200341f8826b106204445a380bb81de038c0c08154816f02a401e8175109e211a059c3d9007902ae23b882e8153090c02883f1007a0f5404e8dc51205027601e8c55006902360dc84da81030f64006405987aa00f612180591b6a00f202cc059006a16cc48740599aea00f601e8270809b0fc423b8b5e807b007c009803507ee05bc16a87651022207412180b7123500d6121803500f200f4026891102ea0d741e886eb18ba02a2026c035009a00f402c86ef02ea1a4c1218713011901661218477111a01360268821009a0f5401e80350eca0fcc02c404d807a00d404e8013006a01341f48c2b06ca05d41ea824301020f441f880a98cb61f14459890d014a02860988414809b00f40268035013b0fc402c404d87aa01341e883f112190136121804d01030fc4375404d806a05d4026878701362032026c03502ea084c1f8804c80c709b4006403d848600f40218db5121d016603c891080ab004c592403d80f200d601e83d5006a0dea029c371048500d61f880350486014623b8256806b00f41ea80350c6e211c424824308ee212c1f585530a3201440bc80a518b220fa028c035007a0f54424824308ee212c1f5848309c216f435987e90f2100f601a803d109a00d4028884a807b00f4484890700a3222c0ec403d80a600f401a8d291236007c3b283ef00a1014e01e8d291222246c1f5825680a3180c12f403d807a007c1298242807b281c0ec855f0a06090c6a583eb17d900d60298051006a00f40ec855f1726090c22481f50222073412481b70432317c07f82eb0749010e1f88314806b016416983d9001a014404583390296018c1218d1100a2052c045833905a60f64006803504860164031826d049a0e8c25386a6806b01440a5808b0672016416983d9001a018c02a803501020e6c052804281030f5440640638cb20f8409983d50c66240a02cc17500a100f601e80538246014201ec051007a20443b286ef02262074170405180a6014405082090f89014602980510165014e02980510f9200443b2881d1a5216c43774053848607d408880110d0a01e43e187111b0e0d341eb800c80a3022c1ae83d500a2014c02a88db0f8a109432d405585a60f54459405385a607f402987a7048611dc1e888b5059e1d1410f807d0d99014e028824307b20034045833904da0934659886d022e06e4349405185a60f6400686590f860f8413b88d8809b0f543e2404387aa196a01ac3d511b5008e08a83dc802702fc0094015854e0032009c0150886111413d8015129e2624006801313060a7c4c58443088211141ed86bf079219c200ac0230582008c180894f00261104222803500860f4c2f680d3134a) (q (ReplayFast.packedGroup 6 0x72c23b8179001e0854018811f061a038403c8263040903860eb8477042a1844129400f801e03840eb812702f1038600781cb08ee0854070815d02de081c5ad8ded030903860078167039611dc0bc821503b615d428e811f18b2081403c809d83862722007c0e102ba05bc04e81a30376003c09a81dc801f085400741358fd605f204ec09d024f09bc00f8252813b03840ae816f042a0274093825300c617a410a8134824f05740b78079024d05be10e8228813b0dd40a38235026616fc170809d06e20822099c2010385038610a8133044a05bc0e2823102fe07444e480e1022607fa0e8c477083a082c0f08195067607420bfc13908ee08340bf8371032905be0b78224841711dc0e041c5836e11dc0fc81d9042a09541058313038a094a112c13303ba0854101c1b108ee140c27d897102f904ce10a8031046a04cc0e9c203034504ce0188235042a04cc2a98519031205ac62c8208831308546438031046a0fe410a8188826700c411a83f9042a04cc6438189814a08940c44133846a08540b581330aa601e45ba825303a6065e08b8196846307541b88192845311fc668814c84270c7c53d851a841b029407041f3976e05ac0e941c799d608320dac32506e6179a09dc13b147106ae1b8817e833b32f411e410f83ba06c4087817c830309040da8477033a12ec5ba818103a504e609c81b0834306e422a84c0833f2bcc0768af4831f094c33d8176830306740898180831b19741b784c8830701144f6410d86da00d2037c10d00dd05ae0cc80a5034505761b38238829b051c0ae8253029a04640bb897b02b206c20aec03504a605dc23b814d097604645ba81cd08460e520a6c147006205dc03c8253038625ec0ac81dc828f00c40af413b938603b451d4139814a0652073cda701cd04b612481fe81cf01e40d68011024a04b42c382430386094c13d80411576039c0fb8240825b0d9c1c08221016f037405b4129822e094a08dc213036e0db40e0400d8536003208ac2a1001903b614f800c815f0a8c00640a9854a003202ec2a90019012e155800c808f0a740064045855a0032015c2890019008e1ea8128800b093c0e4400385ea0af4014802b07a20ae4202840d05862d545d7800d00120014005811b0046283c0018b3d06f1008e17a82bd005200ac1e882b9080a10341618baf16aa002408d808b027a295c00683d5008e008c022804b00ba2a4404580a9015e069428a826d10a902be3b98b9b04da2b1a054c179034a1d2202ec00d07aa0cf405481788097022c144804b07620cf40bc81a500b9012e1448dcf00962ada02ec70d029a1d1a022c00d008a0a2402e833d0cfe1afc076405d8d7e2c7a022c6fd0d121b4c136833d0a29008e014802b07a20b0c00683d50046060c1ea80450dbe02ac373404587aa19fc34786d107120a0a011c3d5005200ac1e88405081a0bd415e82b905862ebc5aa8009023601740458023008a05ac054c749118e04540d280af1569008e1ea802900560f44202840d05ea0af415c82c3175e2d54004811b011604f452b800d004604e409d8131025a0574054413b828e012c563413984d22b72011c3d5005200ac1e88405081a0bd415e82b905862ebc5aa80090236022c09e8023025a1d5400682bd0f7204c443281a5027209a4554412d8ee624e442a847707cd008e17a82bd005200ac1e882b9080a10341618baf16aa002408d808b001a09b4096804702760fc466b853b098e047c011870e8277011c0a6405d81162d54004813d0586003409d805d064a047c0b5834711ca1edc2cd875282d7229c3a1859b0f490176161800d0d021b2c36f86dd07e6017209dc2c314ae00345d782bd02761a0436586df02bb09b428a413b975e0ae419280ad15962b341de8aaa823704f452b800d07aa011c19c847306b20d7409d8a8d02360c942e2813102861e943dc826d15cd046e546811b0b8a0a2413a411b87aa05ac08d815c82d705ac468818786e20f820b5ccf904da0ac209dc13d001a0f54546813b02d61c141b886f482d7003414486bf15f904ee19286810d961b7c0e3826d077a2bf2091c3250d020b3c36f40a98e2e14343b9402b805210341618b55175e295c02b8009000e048c0c78055188a08bc06d8a708053117c1e8840d05862d540148baf14ae00240fd8123030e270423a8055018218643be402988be0f44206817503f611d409d80c1020a067c054802b0052001c5008500827707ec22f84750182001c004813b0efa07c40df823102d614020c5c2530712070c6ab41838d121a6437e86d304da039a084c1770212094a0b6c6290c1e04c43344151952a11cc552413582661974170412987b217e2084c1c31ab10406009829081df06ec0dc81aa81db04d457740c3822e0612029c25702f1010e0c18129006e03b2018c23907f2086c01a80c300f2094c23f852f02ee11ec0188043022e05f4124878a806308a4393402587f22172008c3ad002207cc0f48041004a014c1fc821f035e00c420781a102120544077818d006604a45238101058d05460d783f9081e0ff4008825302a20e740bb4031804a014c10f858b035e0fe417f83070c4e00c42ee402583e6009417a81e90022010401a825302ee062c29c851105bd00960d783f903e600440f4827b00ae0d840124057843e00441fc816d00ad009620780250255) (ReplayFast.packedGroup 6 0x3c38083f100d601bc0ac86d880df0014007870102821c241c581750d3e06e4373845b00dd01fe1ae800480d718540cd80050b7a1a7c373803500d60f44382402b800a0f544938141000a01fc47683d5124e16f41e886fb0faa24b42168de3005604c429f83c280ff00141ea892707c2018c37d811702c614e429d851d09c236b40e687d50846117c0fd8cf50639008604580210db101ae23d806a8043001403f808b0f6600841ea83d1119a234403483110069022e02c802080ff0014010807f0db205d40c3407f800a01fc0ba83e080ff001401083d1000a0f541b888cd11a201de08b83f10565008601080770009012600283d50da1008645786cb115611dc133401f800a07f4002802100921b9c23b805b064a0f641ea801f0dbd0126002802101c2016c02486d30db211dc1ea810880930014024802107b201fc04583d501b5022e02480f3004201fc28f84e104fa0dc430a4049800a03cc01080e1035a022c19c80e7009103ce002802101c206b4045833901f603cc07383e10d2a0c340a5821281e703ec01080f306e21a7a079c00507aa001408c8021029601fc08983710c2a03cc3564113800a016c010814b03d603840894119800a01fc010814b03d603841ec805b09be147400780db02271b4c084c6d119920b3c33f40db800a022c19c80da81f7001401080e107b201fc04583390c161b2c348814b0d4a0e8c0318081801e1b7a024cdcb07c1008600283d5000a00841ec807f08ce046402484671511012600281ad01c2044c32e80ad026e012467980fb02961c5202bc109157501260708164804300141ec805b00fe038411b8081023604945238c41043e015c0d78a2d147227ac2d58ae700420124546411b800a045c1ec808101c209ec55d408181020012084c26513c6042402e82b5157d046602d844a8223018c190410f892a0f82073c0e700fe03842f040db96ce33ec031860e8007000c0024007800e002c06d84bd14e629d407689d482132af455d80ed13c503be0318c6881d30a4405d407f999200140d6815f000a0884125840d0816054c1ea808b08de0384018827b07a203a406e84b301de044403f8b9d021202ec07f8095021d04460f18c6501fe02ea087c07f173a042406680bb01d613ca084ca571b1503be0028221049606cc0a9803107a2022c14a81a90176031c2db40e9800a08841258bdd02a50386169800480fb01f454040c9852602ea061cba30baa2bcc02e8af8816f02dc06189f700962c5a061c04701da27e205bcb1313ea02a4587409d93d22bec054804b15ea2e8c57940938826001203ec9d701da2a0a03cc00507a20a52008c00507b201e401a83650022001203cc365006a00141e883d5036a128423d801e80230f441ea836f0021016e1e88004807f1adc691869680630f64002401188f606d41b6801f11e9003e1ea8005806a0044002803506e600c4007814d02e2094c0c982c90411003e01a800506e6003c002803104a605c423b848309a6064c12285c1032100c6018805a800b001403c81b6800b00fc1a7800480f304340e0401f87e2007a02dc235001e094c1f88256801f003c0e5800f023e01661b98034808327c458180ed160d00fe1298141031d003e007800503d20422007c3cd001d007e0a08682801f00d4007801180f2046a007c00503d208f41138217000a07a40c54005803e00fc0a38005001e07dc0778235002208542a98b750266073201fc00f000a01040fb800f0022085401f805b00b2043c0fa405b8416071a02ccc590676147c6b384e108ee10740ea8b6303c100fe00f800f002207b40db81d9007e073a020c00f00220014121813903ee0904096803f88ee08542d8401f803e003c03c8011024a070c073803f12d203a42048a6c807f007c00280c9001e0d9c11080b71209007e6d38079001e004409281c304a6039c020827b146e158c508824d0642016a002c00f00220014092803f000a044410a801f001e0044002803f043201640f2818100fa0f3411e403f800a003c00882010249001601f8059001e0044002811304620762002c005001e004402c8993042a154c28189c916ea1604049824302722454120854502ee11840ce4005807e08540a382e10009024e10a82e102d500fe01f805900f2003c07382d904a500fe02c80790252003c0738a350022094c10a81dd1b3a13742688177119e01041808abf01260b742d1803e8127003c0088563049a283202cc00f0022078423b821500b201e4073809c80b306440f0837103d9014e23b830d08a6127200fc235090613840f9400f803e030c0498053001e085423e856f09da323c27d81bb05c2038402c81dc81c30854170847d0aea14742b784ed191e13ec0dd80e116ce016412840e180b2064a049c0c3012605740b780048127014c00f80c3001e085404982030a1606540d581f880a7030c02980310009014e0298189003d014e0188235042a014a061c215018606c423b80e103ba00c40e940e1818606c423b807904a6003c10a86108187007c061847d042a095a061c07904a6003c10a80c301c201e40a6847704a605dc1c581970af1038623b800f042a142c5af8199023200c404940c38392142c0a68194803f038410381cb08ee085424184e1003e094c0618bb6803f038410a81cb08ee120c2708207030a37b400f81d681c3))) (q (ReplayFast.packedGroup 6 0x16005806f000604dc0608105000a06fc0a681f103de22242ad40058006002c0608075026e00240ae81ef18ca10dc14a810700e21dac002800d152d00260048153001601d40ba830901ad0026005807514ae000c0608153009e002409b855b03e2031c248849301ee02645374007801e005c005806f00ea000c09b8c41024a096c6488293007202ec00980b1017a103409d801d0012001c0df821b04220052003c0030016096c09b8c91007201d40378c41052602ec00980bd003a002420680b10032001a00ac009002a006a00ec00b0006096c09b80dd148e01bc18b815a80370bbc087837102d1005e005806f0742291c12d8317002d0066004800b00ea055405d401780160e84001825b026e324401c807500de310414980bb01ba02cc0aa80030742096c0058137192200e406e807500de310414980bb081a056c00b80b3002602f40588007802a001a00bc137037e040a00ac033024a000c09b822300c2273402184ce8027000c005825b026e324401c80dd148e03340018105026e034c01b87e48007002c03a800b00060bb4060806f00b6004c049807c80270a4c00c80b8801b2bd40068af28007016c00580750006007c00b800f002601ac23b80230036009400a86bf157619741b88122802b121408f801d0029009600780e10015006e00780dd01be059c2fe816504f61afc4f580cd01d6006a011c013003e003c06e800b024a096c2fe803b0d7e298200dc4b11435004e00f8003001e0374009812504b60594005800f0076032425e807d01ca0332009c00f0016038400b801f0006003c00d89e7081a002c09c840b02de2a3406e80bb004605640b282930016004c05f8057028a275c10784c48047040417d80ca803704fc09e807b0732006c2fc80e88007002c037801700ea003c13d800307c2008c0388151027e2a34115826f15e5008e005806f002e01d4007827b00060f840278009027a2a34115826f14c1000e0018157152d007e005806f001e005c02d8025005a007c017802100160ce40dc804119e603bc0114041807e044447a403f81420c92017c01f00160ce401081110fb6044401183710f71007e0058339004201ac00f847700c630ec19183eb0a3e13842c4869a805b009402d8017013e00b4546802f004202943058be3093100be546802f0042029424c862506e218ba017c131064a03541b880d0805b04fc09e80710012328a012c0750015008e3e68dcb11c9007606189e8802f01fc0054015833e27a2005c031005e002c02d85d5001e000c17f8307004610c41bf400b80b6003c54b8031005e002c02387fb0d7e09ec5798b0302d6045414a8afc80172a5c018803f004a005c00a800b001e016405640178ad618145d082eb005a005c00e40159582045400a8abd17462aea01fc0470062011402d8025152e1754011800f081a0fe4202802f13ba0bfc2188055023e0272011c0230081002e018804b007e03b409a800a809700fc025840d152d012e02d803f002a045401280850ee2013c26a8afc807f00fc09a80ec807f003c01f806b127203b409b87dd0e6e250201fc03f009601ec038806b001e00c403c80ed026e04f452285f90012013c0118148809700fc09f8047826e03b201fc03f006201160018383005d00fe01f8031080a009454b403f80d6279c01f800f0062136201fca8d089e08fc1de8cb4805f00bc54c8003152e00fc08a801501da04dc57e807902d62bca01fca99005e000c54b811501da04dc02d82bf037a054457a402f80b603b40128137152e0e64089809c801700c42068a97004a02143b8804f1606002c0068396804b00bc01281bd03062c1a017c02f002a01144f5402f960601744f8402b829e055c1f04025822a02bc4f84023804627b40258afc8047011c05489ea802f006c0398017010e003c02d8291023205440128017005603140088023066500ae00780ed085e00ac00885f9065500ae00b805b00e6021c08c815100360a440078025805e009458b8b1b001a2c4a012c025162a011c5884025802a0454587401780e6006c02d82910012005c007827f016d005e00b815f02a1005e01580170012009410e80b5007e176c0a8403f801e17cc039801b00b60a4405b402580e6006c02d8291001e17cc0958083007e02240158071002e002401281210b2e0cc40b080d8824304640a8408980e6006c02d8291011204ac00785f8805700ac08cc137028e03b201fc307024204aa015c05b00e20464039801b0522008c05b402986da0dcc015401f803e00fa002c0290009008e011800482eb007c0ef4171803e069a01dc03b000905be00f83a6820f041c002416b803e1cea0b2cc450009057e2de800481af007c06b415d8efa00120acc01f02f5054e00f8de682a3007c3a8414d8ef600120a5cc550009051e0fd8004828311c4002413988de001209bc45f000904d622e80048267007c42b412d803e1ada094c01f02f1049e00f8638823f007c117411b803e214208cc01f0459044e00f8232821b007c35d4109803e215207ec01f0f2503ee00f86b881e711cc00240ed88ea0012047c01f10b501d61af8004806f001407e8037148a01d422f808e81cf23d41b788e481c301bc13d40db803e047a045c005067211cc0a8826101da2a4a037c359000901ae373806b021a1bea035c713001e1c041f8806b0bd2) (q (ReplayFast.packedGroup 5 0x4187838d0aa9000e00187ac802b000c463401380061b4a008c00500310036018800d000a016c07a80fa801b001402d8108800b00440068005002e003c01a808f01ba038c1b7811a801b003c001800d002600140948017024e029413e84d7000606e409483bb011e00fc0118052801b001400b801e800b003c004801d0026005c0068015029618a4002808c802b003400e8017029619ba006c0090026005c0108015001a00f2010c017124e005c6c7401d8006008400b800f003a00243ed8459006a10041c7893c803b000c010801708ee00745c9850304fa00240078066803b005400780170b0234dc00480590f71004e0088017003a01ac007801300121a5a009c01502ce34dc5c185811726162401380a3006a01b4187801280470e3c0994011801200440358017001e1de4047812f0fb5004600b8451002a0044007812d0d0e002434b8adb170605cc2e44011801e008c0088015002e002438a81a50999007e007801e8047003c00b8011003f002407e401d8006012400bc3f1002e045c15940178006005c00e803500be1b5200ec01700ee000c36c401780ee02ac0354013802a15042914011802a00360988d370122160c21085348017162426b84e306c5000607c8000800700c4008800f000601542c3803500b600240c68029036a036c073800b06de0a1436e80650ea5002e06d800900d61f042cd875a80070024018806f0022002c08f84eb001a000c04b80ce801b004c0b8800d002d004e00680110016047c1958333086a10f400984eb021602da005c05b003a0c942c380db0f6e23b46f1800b093500760188587005200d200bc00f0239001e02d8015000e24d400a810907da0142003c015002e03ec0038702802f026c00b401b822e023200bc015002e006602d87d6802f005402d847713761a6200ac3ff001600244be400b802a005c005806907fe0432005c00b002e06e41ff830b003204a4008832d0656027c1328c8b0756043200ac01506c5006618680da802f0ffc00b81310342003c099401780b2020200ac4e709fa08ea001c0f10005004e0628002801b0504001400b81e6000a004c1470005001e1f58050800b000c0a381170c5206e402d816d0cd202441ff866a8007002c03f805b001601d40378093001601d40028003056a022a001c003001601d400280dd000e01bc09b8a97001200340de80ff00ae02540f38a8d001e004c0a2802b13d5004e005806f00ea1afc579400d801601d400280bb00de024a004c00b00ea001406e806f0012003414a809301750036001807b02ea041a004c003001601d400280dd00de04dc0df80ff03e207bc05d8da30ab5) (ReplayFast.packedGroup 2 0x31001e016c00680050002005400480130036000a000c0050012000449c87dd00d61fa408b84dd0a6e058a000c009001a001400380010dfa00440dc8adb1706050c04840018012001c0318001022e0132000c4770012001434c81b90016115469b8b830122029c0518581006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20913 : (runProg 6 (evenMask 217) (s20913,get4 s20913 0) p20913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h15 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h102 h107 h109 h116 h117 h120 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u16 := (R u47 (R u15 (R u7 Z714 7) 15) 47)
  have u13 := (R u47 (R u15 (R u7 Z720 7) 15) 47)
  have u11 := (R u47 (R u15 (R u7 Z723 7) 15) 47)
  have u31 := (R u47 (R u15 (R u7 Z725 7) 15) 47)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s20913 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5547 u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1447,Z6864,Z1447,Z1447⟩,(R (R (R Z2850 u23 23) u39 39) u56 56),Z4668⟩,⟨⟨(R u71 Z363 71),(R Z5681 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1762,(R (R Z7354 u13 13) u28 28),Z1762,Z1762⟩,(R u62 Z3181 62),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z5816 u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 Z2073 120),(R Z7743 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3619,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z1105,(R (R Z6298 u16 16) u80 80),Z1105,Z1105⟩,(R (R (R Z2504 u80 80) u111 111) u128 128),Z3882,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 Z1542 126),(R Z6997 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2946 57),Z4954⟩,⟨⟨(R u26 Z446 26),(R Z5707 u127 127),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1823,(R (R Z7463 u16 16) u80 80),Z1823,Z1823⟩,Z3331,(R Z5102 u84 84)⟩,⟨⟨Z909,Z5838,Z909,Z909⟩,⟨(R (R Z2161 u46 46) u58 58),Z7804,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3716,Z5230⟩,⟨⟨(R u71 Z1175 71),Z6418,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2560,(R Z4182 u84 84),Z5452⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5619 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1637,Z7148,Z1637,Z1637⟩,(R u126 (R u121 Z2992 121) 126),Z5000⟩,⟨⟨(R u76 Z581 76),(R Z5770 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u116 Z1861 116),(R Z7527 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z3509,(R (R Z5129 u84 84) u107 107)⟩,⟨⟨Z969,(R (R Z5865 u117 117) u127 127),Z969,Z969⟩,Z2247,Z3787,(R Z5257 u127 127)⟩,⟨⟨(R u121 Z1276 121),(R (R Z6733 u16 16) u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2635 u52 52),(R Z4408 u117 117),(R (R Z5480 u107 107) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5652 u127 127),Z290,Z290⟩,⟨(R u65 Z1704 65),(R (R Z7249 u11 11) u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3059 121),Z5036⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5794 u107 107) u109 109),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R u38 Z1948 38) u46 46),Z7629,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,Z3570,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R Z1073 u117 117),Z6046,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R Z2289 u107 107),Z3860,(R Z5287 u109 109)⟩,⟨⟨Z1377,(R (R Z6789 u16 16) u80 80),Z1377,Z1377⟩,Z2741,(R Z4510 u127 127),(R Z5508 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5557 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1484,(R Z6920 u13 13),Z1484,Z1484⟩,(R u120 (R u116 Z2916 116) 120),(R Z4904 u84 84)⟩,⟨⟨(R u71 Z370 71),Z5688,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1773,(R (R (R Z7401 u16 16) u28 28) u80 80),Z1773,Z1773⟩,(R u126 Z3199 126),(R Z5068 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5821 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2078 u102 102),(R Z7754 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3651,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩,⟨⟨Z1124,(R (R Z6318 u16 16) u80 80),Z1124,Z1124⟩,(R u57 Z2509 57),(R Z4052 u84 84),Z5424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5588,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1584,Z7012,Z1584,Z1584⟩,(R u121 Z2951 121),Z4960⟩,⟨⟨(R u76 Z467 76),(R Z5756 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1831,Z7493,Z1831,Z1831⟩,Z3341,(R Z5108 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5843 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2180,Z7829,Z2180,Z2180⟩,Z3756,(R Z5239 u109 109)⟩,⟨⟨(R u120 Z1212 120),(R (R Z6534 u28 28) u31 31),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2582 u52 52) u58 58),Z4206,Z5466⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5626 u109 109),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R (R Z7173 u11 11) u13 13) u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z3019 57),Z5019⟩,⟨⟨(R u76 Z588 76),(R Z5775 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u38 Z1879 38),Z7545,(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3519,(R (R Z5137 u84 84) u127 127)⟩,⟨⟨Z982,Z5939,Z982,Z982⟩,Z2254,Z3805,Z5272⟩,⟨⟨(R Z1282 u90 90),Z6743,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u116 Z2649 116),Z4450,(R Z5486 u109 109)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5667,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u38 Z1723 38),(R Z7274 u11 11),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5042⟩,⟨⟨Z695,(R (R Z5798 u107 107) u117 117),Z695,Z695⟩,⟨(R u71 Z2010 71),(R Z7690 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3577,(R (R Z5165 u84 84) u109 109)⟩,⟨⟨Z1077,Z6116,Z1077,Z1077⟩,(R u126 Z2393 126),Z3864,Z5292⟩,⟨⟨Z1386,(R (R Z6839 u28 28) u31 31),Z1386,Z1386⟩,Z2772,Z4564,Z5514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5564 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1495,Z6951,Z1495,Z1495⟩,(R u57 Z2938 57),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u65 Z422 65),Z5693,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1814,(R (R Z7440 u16 16) u80 80),Z1814,Z1814⟩,(R u126 Z3207 126),(R (R Z5093 u84 84) u107 107)⟩,⟨⟨Z864,(R Z5826 u109 109),Z864,Z864⟩,⟨(R u57 Z2095 57),(R Z7771 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3677,(R Z5214 u109 109)⟩,⟨⟨Z1128,(R Z6362 u28 28),Z1128,Z1128⟩,(R u57 Z2521 57),(R Z4130 u84 84),(R Z5435 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5609 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z7075 u16 16) u80 80),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R u121 Z2957 121),(R Z4970 u107 107)⟩,⟨⟨(R u76 Z479 76),(R Z5761 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1844 u52 52),(R Z7512 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3375,(R (R Z5118 u84 84) u107 107)⟩,⟨⟨Z926,(R (R Z5849 u117 117) u127 127),Z926,Z926⟩,Z2187,Z3775,(R Z5243 u117 117)⟩,⟨⟨(R u120 Z1224 120),(R Z6586 u31 31),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u116 Z2589 116),Z4316,Z5471⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5632,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z7191 u11 11) u16 16) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3029 57),(R Z5024 u107 107)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5782 u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u38 Z1925 38),Z7580,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3531,(R Z5151 u84 84)⟩,⟨⟨Z1023,Z5974,Z1023,Z1023⟩,Z2280,Z3830,(R (R Z5277 u107 107) u109 109)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6757 u11 11),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u120 (R u116 Z2697 116) 120),(R Z4478 u107 107),(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5672 u107 107) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1740,(R (R (R (R Z7298 u13 13) u16 16) u31 31) u80 80),Z1740,Z1740⟩,(R u116 Z3106 116),(R Z5047 u117 117)⟩,⟨⟨(R Z701 u80 80),(R (R Z5803 u107 107) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u71 Z2022 71),Z7708,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3593,(R (R (R Z5171 u84 84) u109 109) u127 127)⟩,⟨⟨Z1088,(R (R (R Z6176 u11 11) u16 16) u80 80),Z1088,Z1088⟩,(R u47 Z2407 47),Z3874,(R Z5297 u127 127)⟩,⟨⟨Z1391,(R Z6844 u28 28),Z1391,Z1391⟩,(R u62 (R u38 Z2789 38) 62),(R Z4594 u107 107),(R Z5523 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5568 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u126 Z1530 126),Z6988,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2942 57),Z4931⟩,⟨⟨(R u65 Z430 65),Z5700,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1818,(R (R (R Z7449 u16 16) u28 28) u80 80),Z1818,Z1818⟩,(R (R Z3233 u31 31) u64 64),(R Z5097 u84 84)⟩,⟨⟨(R u26 Z882 26),(R (R Z5831 u109 109) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2136,(R Z7783 u31 31),Z2136,Z2136⟩,Z3710,(R Z5218 u117 117)⟩,⟨⟨(R u71 Z1167 71),Z6370,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2542 121),(R Z4150 u84 84),Z5447⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5613 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z7129 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u121 Z2961 121),Z4985⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R Z5766 u109 109),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1851,Z7518,Z1851,Z1851⟩,Z3458,(R Z5122 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z5856 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2242,Z3782,(R Z5250 u109 109)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6634,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2611,Z4374,(R Z5475 u107 107)⟩⟩,⟨⟨⟨Z247,Z5641,Z247,Z247⟩,⟨(R u65 Z1698 65),(R (R (R Z7195 u11 11) u16 16) u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3033 57),(R Z5029 u109 109)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5789 u107 107) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u38 Z1934 38),(R Z7601 u31 31),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3564,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨Z1050,Z6006,Z1050,Z1050⟩,(R u76 Z2284 76),Z3840,(R Z5283 u107 107)⟩,⟨⟨(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z6783 u16 16) u28 28) u80 80),(R (R (R Z1364 u11 11) u28 28) u31 31),(R (R (R Z1364 u11 11) u28 28) u31 31)⟩,(R u120 (R u116 Z2709 116) 120),Z4494,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5676 u107 107) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1758,(R Z7308 u13 13),Z1758,Z1758⟩,(R u62 (R u57 Z3129 57) 62),(R Z5056 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5809 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z7736 u28 28) u31 31),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,Z3614,(R Z5176 u84 84)⟩,⟨⟨(R Z1098 u30 30),(R Z6218 u11 11),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3878,(R Z5302 u127 127)⟩,⟨⟨Z1427,(R Z6852 u31 31),Z1427,Z1427⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4646 u109 109) u127 127),(R Z5531 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5549,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),Z6865,(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,(R (R Z2877 u117 117) u127 127),(R Z4670 u127 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z5683 u109 109) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1763 u102 102),(R (R Z7355 u13 13) u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z5817 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2074,(R Z7744 u28 28),Z2074,Z2074⟩,Z3620,(R (R Z5183 u84 84) u117 117)⟩,⟨⟨Z1108,(R (R Z6306 u16 16) u80 80),Z1108,Z1108⟩,(R (R (R Z2505 u80 80) u111 111) u128 128),Z3883,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5582 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 Z1546 126),(R Z7000 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2947 57),Z4956⟩,⟨⟨(R u26 Z450 26),(R (R Z5753 u107 107) u109 109),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1825,(R (R Z7469 u16 16) u80 80),Z1825,Z1825⟩,Z3333,(R Z5105 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5839 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7808,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3733,(R Z5231 u117 117)⟩,⟨⟨Z1182,Z6430,Z1182,Z1182⟩,Z2570,(R Z4184 u84 84),(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5621 u107 107) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1654 u128 128),Z7153,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5001 u127 127)⟩,⟨⟨(R u76 Z582 76),Z5772,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u116 Z1863 116),(R Z7530 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z3510,(R (R Z5130 u84 84) u109 109)⟩,⟨⟨Z971,(R Z5868 u127 127),Z971,Z971⟩,Z2248,Z3789,(R Z5268 u107 107)⟩,⟨⟨(R u121 Z1277 121),(R Z6738 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2637 u52 52),Z4416,(R Z5481 u109 109)⟩⟩,⟨⟨⟨Z294,(R Z5663 u107 107),Z294,Z294⟩,⟨Z1706,(R Z7265 u11 11),Z1706,Z1706⟩,(R (R Z3069 u107 107) u127 127),Z5037⟩,⟨⟨Z683,(R (R (R Z5795 u107 107) u109 109) u127 127),Z683,Z683⟩,⟨(R (R u38 Z1949 38) u46 46),Z7639,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3572,(R (R (R Z5161 u84 84) u107 107) u117 117)⟩,⟨⟨(R Z1074 u117 117),Z6070,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R (R Z2320 u13 13) u46 46),Z3861,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨Z1378,(R Z6796 u28 28),Z1378,Z1378⟩,Z2743,(R Z4554 u107 107),Z5509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5559 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1485,(R Z6921 u13 13),Z1485,Z1485⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R u65 Z415 65),(R Z5689 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z7407 u16 16) u80 80),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u126 Z3204 126),(R Z5071 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5822 u109 109) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,(R Z7755 u28 28),Z2083,Z2083⟩,Z3656,(R (R Z5192 u84 84) u127 127)⟩,⟨⟨Z1125,(R (R Z6322 u16 16) u80 80),Z1125,Z1125⟩,(R u57 Z2512 57),Z4068,(R Z5427 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5589 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1590,(R Z7045 u11 11),Z1590,Z1590⟩,(R u121 Z2953 121),(R Z4962 u117 117)⟩,⟨⟨(R u76 Z470 76),(R (R Z5757 u107 107) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1833,Z7497,Z1833,Z1833⟩,Z3351,(R Z5113 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5845,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2183,Z3760,Z5240⟩,⟨⟨(R u120 Z1217 120),(R Z6542 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R (R Z2584 u52 52) u58 58),Z4208,Z5467⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5628 u109 109) u117 117),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z7178 u11 11) u13 13) u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u57 Z3020 57),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u76 Z592 76),Z5777,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z7548,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3521,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5954,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2256,Z3806,(R Z5273 u117 117)⟩,⟨⟨(R u26 Z1296 26),Z6744,(R u26 Z1296 26),(R u26 Z1296 26)⟩,Z2665,Z4462,(R (R Z5487 u109 109) u127 127)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5668 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u38 Z1724 38),(R Z7283 u11 11),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5043 u117 117)⟩,⟨⟨Z696,(R Z5800 u107 107),Z696,Z696⟩,⟨(R u71 Z2013 71),(R Z7693 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3579,(R (R Z5166 u84 84) u109 109)⟩,⟨⟨Z1079,Z6150,Z1079,Z1079⟩,(R (R Z2396 u102 102) u109 109),Z3866,Z5293⟩,⟨⟨Z1388,(R Z6840 u28 28),Z1388,Z1388⟩,(R u62 Z2777 62),Z4582,(R Z5517 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5565 u109 109) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1496,Z6955,Z1496,Z1496⟩,(R u57 Z2939 57),(R Z4919 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5694 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z7445 u16 16) u28 28) u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z3208 126),(R (R Z5094 u84 84) u109 109)⟩,⟨⟨(R u26 Z875 26),(R (R Z5827 u109 109) u127 127),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u121 Z2117 121),(R Z7772 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3691,Z5215⟩,⟨⟨(R u71 Z1158 71),(R Z6363 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2522 57),(R Z4136 u84 84),Z5437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u121 Z2958 121),(R Z4975 u117 117)⟩,⟨⟨(R u76 Z481 76),(R Z5762 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u116 Z1847 116),(R Z7513 u31 31),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3378,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5852 u127 127),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,Z2188,Z3776,Z5245⟩,⟨⟨(R u120 Z1228 120),Z6602,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u116 Z2590 116),Z4322,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5636,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z7192 u11 11) u16 16) u28 28) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3030 57),(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5784 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u38 Z1928 38),Z7581,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3534,(R Z5152 u84 84)⟩,⟨⟨Z1032,(R Z5990 u28 28),Z1032,Z1032⟩,(R u76 Z2281 76),Z3833,(R Z5278 u107 107)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6759 u11 11),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u120 (R u116 Z2698 116) 120),(R Z4482 u109 109),Z5492⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5673 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1746,(R (R (R Z7299 u13 13) u16 16) u80 80),Z1746,Z1746⟩,(R u116 Z3117 116),(R Z5050 u127 127)⟩,⟨⟨(R Z702 u80 80),(R Z5805 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z2024 u111 111),(R (R Z7733 u28 28) u31 31),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3594,(R Z5172 u84 84)⟩,⟨⟨Z1089,(R (R Z6200 u11 11) u31 31),Z1089,Z1089⟩,(R u47 Z2413 47),Z3875,Z5298⟩,⟨⟨Z1392,(R Z6847 u28 28),Z1392,Z1392⟩,(R u62 Z2790 62),(R Z4596 u107 107),(R Z5524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u126 Z1535 126),(R Z6993 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2943 57),(R Z4933 u117 117)⟩,⟨⟨(R u65 Z431 65),(R Z5701 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1819,(R (R (R Z7456 u16 16) u31 31) u80 80),Z1819,Z1819⟩,Z3321,(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u26 Z884 26),(R (R Z5833 u109 109) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2151,(R Z7787 u31 31),Z2151,Z2151⟩,Z3712,Z5220⟩,⟨⟨(R u71 Z1169 71),Z6382,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2547 121),(R (R Z4154 u84 84) u107 107),Z5448⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R Z7130 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) u64 64)⟩,(R u121 Z2962 121),(R Z4987 u117 117)⟩,⟨⟨(R u76 Z575 76),(R (R Z5767 u109 109) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u116 Z1856 116),(R Z7523 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3495,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R Z966 u84 84),(R Z5858 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2243,Z3783,Z5253⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z6638,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2613,Z4376,(R Z5476 u107 107)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5642 u127 127),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u65 Z1700 65),(R (R (R Z7197 u11 11) u16 16) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3034 57),(R Z5030 u109 109)⟩,⟨⟨(R Z650 u109 109),(R (R Z5790 u107 107) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u38 Z1936 38),Z7607,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3566,(R (R (R Z5157 u84 84) u107 107) u109 109)⟩,⟨⟨Z1051,Z6010,Z1051,Z1051⟩,(R u76 Z2286 76),Z3854,(R (R Z5284 u107 107) u127 127)⟩,⟨⟨Z1372,(R (R Z6785 u16 16) u80 80),Z1372,Z1372⟩,(R u116 (R Z2716 u84 84) 116),(R Z4498 u117 117),(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5678 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1759 u102 102),(R Z7309 u13 13),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u62 (R u57 Z3130 57) 62),(R Z5059 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5810 u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2061,(R (R Z7737 u28 28) u31 31),Z2061,Z2061⟩,Z3615,(R (R Z5177 u84 84) u127 127)⟩,⟨⟨(R Z1100 u30 30),(R (R (R Z6236 u13 13) u16 16) u80 80),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2491,Z3879,(R Z5303 u117 117)⟩,⟨⟨(R u76 Z1430 76),Z6856,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2816 126),Z4650,(R Z5542 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5550 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1472 u13 13) u30 30),Z6874,(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,(R u120 (R u116 Z2910 116) 120),Z4688⟩,⟨⟨(R u71 Z366 71),(R Z5685 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1764 u102 102),(R (R Z7358 u13 13) u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u126 Z3197 126),(R Z5066 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5818 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 Z2075 120),(R Z7749 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3642,(R (R Z5186 u84 84) u127 127)⟩,⟨⟨Z1114,(R (R (R Z6310 u16 16) u28 28) u80 80),Z1114,Z1114⟩,(R (R Z2506 u80 80) u128 128),Z3884,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5583 u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1580,Z7009,Z1580,Z1580⟩,(R (R u57 Z2948 57) u58 58),(R Z4957 u107 107)⟩,⟨⟨(R u26 Z459 26),(R Z5754 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1827,(R (R Z7470 u16 16) u80 80),Z1827,Z1827⟩,Z3337,(R (R Z5106 u84 84) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5841,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2164,Z7811,Z2164,Z2164⟩,Z3735,Z5233⟩,⟨⟨Z1193,(R Z6498 u31 31),Z1193,Z1193⟩,Z2579,Z4196,(R Z5464 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5623 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7154,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5012 u107 107)⟩,⟨⟨(R u76 Z586 76),(R Z5773 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1866,Z7539,Z1866,Z1866⟩,Z3512,(R Z5132 u84 84)⟩,⟨⟨Z973,(R (R Z5871 u117 117) u127 127),Z973,Z973⟩,Z2250,Z3801,(R Z5269 u109 109)⟩,⟨⟨(R u121 Z1279 121),Z6740,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u116 Z2643 116),Z4422,(R Z5482 u109 109)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5664 u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1712,(R Z7267 u11 11),Z1712,Z1712⟩,Z3071,(R Z5038 u117 117)⟩,⟨⟨Z685,(R Z5796 u107 107),Z685,Z685⟩,⟨(R (R u38 Z1950 38) u46 46),Z7662,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,Z3574,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R Z1075 u117 117),Z6082,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u126 Z2386 126),Z3862,(R Z5290 u109 109)⟩,⟨⟨Z1379,(R Z6808 u28 28),Z1379,Z1379⟩,Z2744,(R Z4556 u107 107),Z5511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5560 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1487,(R Z6949 u28 28),Z1487,Z1487⟩,(R u120 (R u116 Z2923 116) 120),(R Z4914 u84 84)⟩,⟨⟨(R u65 Z418 65),Z5691,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R (R Z7413 u16 16) u28 28) u80 80),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u126 Z3205 126),(R (R Z5072 u84 84) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5823 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),(R Z7759 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3658,Z5212⟩,⟨⟨Z1126,(R (R Z6330 u16 16) u80 80),Z1126,Z1126⟩,(R u57 Z2515 57),Z4074,Z5429⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1600 u79 79),(R Z7046 u11 11),(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R u121 Z2955 121),Z4964⟩,⟨⟨Z473,(R Z5759 u107 107),Z473,Z473⟩,⟨Z1836,Z7504,Z1836,Z1836⟩,Z3353,(R (R Z5114 u84 84) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5846 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2185,Z3762,Z5241⟩,⟨⟨Z1222,(R Z6550 u28 28),Z1222,Z1222⟩,(R Z2585 u58 58),(R Z4240 u117 117),Z5468⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R Z5630 u109 109),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u1 Z1663 1),(R (R (R Z7188 u11 11) u16 16) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3021 57),(R Z5022 u107 107)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5778 u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z7563,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3524,(R (R Z5149 u84 84) u109 109)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5962 u11 11),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2259,Z3808,Z5275⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z6749 u11 11) u16 16) u80 80),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u120 (R u116 Z2693 116) 120),(R Z4466 u127 127),Z5488⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5670,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1726,(R (R (R Z7294 u13 13) u16 16) u80 80),Z1726,Z1726⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5045⟩,⟨⟨(R Z699 u80 80),(R (R Z5801 u107 107) u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u71 Z2016 71),(R Z7696 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3589,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩,⟨⟨Z1082,Z6154,Z1082,Z1082⟩,(R u47 Z2402 47),Z3868,(R Z5294 u117 117)⟩,⟨⟨Z1389,(R Z6841 u28 28),Z1389,Z1389⟩,(R u62 (R u38 Z2780 38) 62),Z4584,Z5519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1497,Z6978,Z1497,Z1497⟩,(R u57 Z2940 57),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u65 Z427 65),Z5696,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1816 u107 107),(R (R (R Z7446 u16 16) u28 28) u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z3209 126),(R Z5095 u84 84)⟩,⟨⟨Z877,(R (R Z5828 u109 109) u117 117),Z877,Z877⟩,⟨(R u121 Z2119 121),(R Z7777 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3707,Z5216⟩,⟨⟨(R u71 Z1161 71),(R Z6364 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2535 121),(R Z4138 u84 84),Z5444⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5611,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z7085 u28 28),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u121 Z2959 121),Z4977⟩,⟨⟨(R Z491 u90 90),(R Z5763 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1849,Z7514,Z1849,Z1849⟩,Z3454,(R Z5120 u84 84)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5853 u117 117),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,(R u47 Z2194 47),Z3778,Z5248⟩,⟨⟨(R Z1229 u84 84),Z6610,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u116 Z2599 116),(R Z4334 u107 107),(R (R Z5473 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5638,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z7193 u11 11) u16 16) u31 31) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3031 57),(R Z5027 u107 107)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5785 u117 117) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u38 Z1930 38),(R (R Z7588 u28 28) u31 31),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3547,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5998,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,Z2282,Z3835,(R Z5279 u107 107)⟩,⟨⟨Z1341,(R (R (R Z6764 u13 13) u16 16) u80 80),Z1341,Z1341⟩,(R u120 (R u116 Z2703 116) 120),Z4486,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5674 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1752,(R (R (R Z7300 u13 13) u16 16) u80 80),Z1752,Z1752⟩,(R Z3120 u128 128),(R Z5052 u117 117)⟩,⟨⟨Z703,(R (R Z5806 u107 107) u127 127),Z703,Z703⟩,⟨Z2030,(R (R Z7734 u28 28) u31 31),Z2030,Z2030⟩,Z3596,(R Z5173 u84 84)⟩,⟨⟨Z1092,(R Z6202 u11 11),Z1092,Z1092⟩,Z2454,Z3876,(R Z5299 u117 117)⟩,⟨⟨Z1393,(R Z6848 u31 31),Z1393,Z1393⟩,(R u62 (R u38 Z2792 38) 62),(R Z4616 u107 107),Z5525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5571 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u126 Z1536 126),(R Z6995 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2944 57),Z4935⟩,⟨⟨Z436,(R Z5703 u117 117),Z436,Z436⟩,⟨Z1820,(R (R (R Z7457 u16 16) u31 31) u80 80),Z1820,Z1820⟩,Z3325,(R Z5100 u84 84)⟩,⟨⟨Z887,(R (R (R Z5834 u109 109) u117 117) u127 127),Z887,Z887⟩,⟨(R (R Z2157 u46 46) u58 58),Z7798,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3713,(R Z5221 u127 127)⟩,⟨⟨(R u71 Z1171 71),Z6386,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2548 121),(R Z4162 u84 84),Z5449⟩⟩,⟨⟨⟨Z87,(R Z5616 u127 127),Z87,Z87⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7137 u31 31),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u121 Z2963 121),Z4989⟩,⟨⟨(R u76 Z576 76),Z5768,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1857,(R Z7524 u28 28),Z1857,Z1857⟩,Z3498,(R Z5125 u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z5859 u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2244,Z3784,(R Z5254 u117 117)⟩,⟨⟨(R u57 Z1248 57),Z6674,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2632,(R Z4388 u107 107),(R (R Z5477 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5645,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u65 Z1701 65),(R Z7202 u11 11),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3046 121),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5791 u107 107) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u38 Z1937 38),Z7608,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3568,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨Z1054,Z6014,Z1054,Z1054⟩,(R u76 Z2287 76),Z3858,(R Z5285 u109 109)⟩,⟨⟨Z1373,(R (R Z6786 u16 16) u80 80),Z1373,Z1373⟩,Z2723,(R Z4500 u117 117),(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z5679 u107 107) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1760 u102 102),(R Z7316 u13 13),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u62 (R u57 Z3131 57) 62),(R Z5060 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5812 u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 Z2062 120),(R Z7741 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3616,(R Z5178 u84 84)⟩,⟨⟨(R Z1102 u30 30),(R (R Z6260 u13 13) u31 31),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R Z2501 u111 111) u128 128),Z3880,Z5305⟩,⟨⟨(R u76 Z1439 76),Z6858,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2825,Z4654,(R Z5543 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5552 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1476,(R Z6918 u13 13),Z1476,Z1476⟩,(R u120 (R u116 Z2911 116) 120),(R Z4696 u117 117)⟩,⟨⟨(R u71 Z367 71),(R (R Z5686 u109 109) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1765,(R (R Z7366 u13 13) u31 31),Z1765,Z1765⟩,(R u126 Z3198 126),(R Z5067 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5819 u109 109) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 Z2076 120),(R Z7750 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3644,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨Z1123,(R (R (R Z6314 u16 16) u31 31) u80 80),Z1123,Z1123⟩,Z2507,Z3886,(R Z5423 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5586 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1581,Z7011,Z1581,Z1581⟩,(R u121 Z2949 121),Z4959⟩,⟨⟨(R u26 Z460 26),(R Z5755 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1829,(R Z7491 u28 28),Z1829,Z1829⟩,Z3339,(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R Z913 u84 84),(R Z5842 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2177,Z7823,Z2177,Z2177⟩,Z3739,(R Z5234 u127 127)⟩,⟨⟨(R (R (R Z1207 u8 8) u23 23) u56 56),Z6502,(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,(R (R Z2581 u52 52) u58 58),Z4200,(R Z5465 u109 109)⟩⟩,⟨⟨⟨Z141,(R Z5625 u109 109),Z141,Z141⟩,⟨(R (R Z1656 u80 80) u128 128),Z7163,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z3018,(R Z5013 u109 109)⟩,⟨⟨(R u76 Z587 76),Z5774,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1871,Z7542,Z1871,Z1871⟩,Z3515,(R Z5136 u84 84)⟩,⟨⟨Z976,(R (R Z5895 u16 16) u80 80),Z976,Z976⟩,Z2253,Z3803,Z5271⟩,⟨⟨(R u121 Z1280 121),Z6741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u116 Z2645 116),Z4446,(R (R Z5484 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5665,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u38 Z1718 38),(R Z7273 u11 11),(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5040⟩,⟨⟨Z687,(R Z5797 u107 107),Z687,Z687⟩,⟨(R u71 Z2007 71),(R Z7689 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3575,(R (R (R Z5164 u84 84) u107 107) u127 127)⟩,⟨⟨Z1076,Z6086,Z1076,Z1076⟩,(R u126 Z2390 126),Z3863,(R (R Z5291 u109 109) u127 127)⟩,⟨⟨Z1381,(R Z6829 u28 28),Z1381,Z1381⟩,Z2745,Z4562,(R Z5513 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5562 u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1490,(R Z6950 u31 31),Z1490,Z1490⟩,(R (R u120 Z2928 120) u128 128),(R Z4915 u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z5692 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z7434 u16 16) u28 28) u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z3206 126),(R Z5092 u84 84)⟩,⟨⟨Z859,(R (R Z5824 u109 109) u117 117),Z859,Z859⟩,⟨(R u57 Z2089 57),(R Z7769 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3675,(R Z5213 u107 107)⟩,⟨⟨Z1127,(R (R Z6334 u16 16) u80 80),Z1127,Z1127⟩,(R u57 Z2518 57),Z4076,Z5433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z7048 u11 11),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u121 Z2956 121),(R Z4965 u127 127)⟩,⟨⟨(R u76 Z477 76),(R (R Z5760 u107 107) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1839 u52 52),Z7508,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3359,(R Z5117 u84 84)⟩,⟨⟨Z921,(R Z5848 u117 117),Z921,Z921⟩,Z2186,Z3763,Z5242⟩,⟨⟨(R u120 Z1223 120),(R Z6554 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R Z2586 u52 52) u58 58),Z4248,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5631 u109 109) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u1 Z1672 1),(R (R (R Z7189 u11 11) u16 16) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3022 57),(R Z5023 u107 107)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5781,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7578 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3528,(R Z5150 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5970 u16 16) u80 80),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2279,Z3820,(R Z5276 u127 127)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6756 u11 11),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u116 Z2695 116),Z4474,Z5489⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5671 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u38 Z1729 38),(R (R (R (R Z7297 u13 13) u16 16) u28 28) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u116 Z3105 116),(R Z5046 u127 127)⟩,⟨⟨(R Z700 u80 80),(R Z5802 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u71 Z2019 71),Z7705,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3591,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨Z1083,(R (R (R Z6174 u11 11) u16 16) u80 80),Z1083,Z1083⟩,(R u47 Z2404 47),Z3873,Z5296⟩,⟨⟨Z1390,(R Z6843 u28 28),Z1390,Z1390⟩,(R u62 Z2781 62),(R (R Z4590 u107 107) u109 109),Z5522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5567,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1498,(R Z6983 u31 31),Z1498,Z1498⟩,(R u57 Z2941 57),(R Z4929 u109 109)⟩,⟨⟨(R u65 Z428 65),(R Z5697 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z7448 u16 16) u28 28) u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u126 Z3210 126) u128 128),(R Z5096 u84 84)⟩,⟨⟨(R u26 Z879 26),(R Z5830 u109 109),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7778 u31 31),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3708,Z5217⟩,⟨⟨(R u71 Z1163 71),(R Z6366 u31 31),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2541 121),(R Z4142 u84 84),(R Z5445 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5612,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1606,Z7087,Z1606,Z1606⟩,(R u121 Z2960 121),(R Z4983 u109 109)⟩,⟨⟨(R u76 Z522 76),(R (R Z5764 u109 109) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u116 Z1850 116),Z7515,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3456,(R Z5121 u84 84)⟩,⟨⟨Z958,Z5855,Z958,Z958⟩,(R Z2213 u11 11),Z3780,(R Z5249 u107 107)⟩,⟨⟨Z1235,Z6614,Z1235,Z1235⟩,(R u116 Z2602 116),(R Z4356 u117 117),(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5639 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z7194 u11 11) u16 16) u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3032 57),(R (R Z5028 u107 107) u127 127)⟩,⟨⟨Z631,(R Z5788 u127 127),Z631,Z631⟩,⟨(R u38 Z1931 38),(R Z7593 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3563,(R Z5155 u84 84)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z6002,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R u76 Z2283 76),Z3837,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R (R Z6769 u13 13) u28 28),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u120 (R u116 Z2704 116) 120),Z4490,Z5494⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5675 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1753,(R (R (R Z7303 u13 13) u16 16) u80 80),Z1753,Z1753⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z5053 u117 117) u127 127)⟩,⟨⟨(R Z704 u80 80),(R (R Z5807 u107 107) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z2041 38),(R (R Z7735 u28 28) u31 31),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3613,(R (R Z5174 u84 84) u117 117)⟩,⟨⟨Z1095,(R Z6214 u11 11),Z1095,Z1095⟩,(R u47 Z2459 47),Z3877,Z5301⟩,⟨⟨(R u76 Z1426 76),(R Z6849 u31 31),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4618 u107 107) u127 127),Z5530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5573 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1541 126),(R Z6996 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2945 57),(R Z4936 u127 127)⟩,⟨⟨Z440,(R (R Z5704 u117 117) u127 127),Z440,Z440⟩,⟨Z1822,(R (R Z7461 u16 16) u80 80),Z1822,Z1822⟩,Z3326,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨Z897,(R (R Z5837 u109 109) u127 127),Z897,Z897⟩,⟨(R (R Z2159 u46 46) u58 58),Z7799,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3715,Z5229⟩,⟨⟨(R u71 Z1172 71),(R Z6414 u31 31),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2556 u117 117),(R (R Z4176 u84 84) u117 117),(R Z5450 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5617 u107 107) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1633,Z7145,Z1633,Z1633⟩,(R u121 Z2964 121),(R Z4998 u117 117)⟩,⟨⟨(R u76 Z580 76),Z5769,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u116 Z1860 116),(R Z7526 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3505,(R Z5128 u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5862 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2245,Z3786,Z5256⟩,⟨⟨(R u121 Z1274 121),(R Z6731 u11 11),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2634 u52 52),Z4396,(R Z5479 u107 107)⟩⟩,⟨⟨⟨Z287,(R Z5648 u117 117),Z287,Z287⟩,⟨(R u65 Z1703 65),(R Z7204 u11 11),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3048 121),(R Z5034 u109 109)⟩,⟨⟨Z652,(R (R (R Z5792 u107 107) u109 109) u117 117),Z652,Z652⟩,⟨(R (R u38 Z1945 38) u46 46),Z7614,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z3569,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R Z1072 u117 117),(R (R Z6042 u16 16) u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u76 Z2288 76),Z3859,(R Z5286 u109 109)⟩,⟨⟨Z1374,(R (R Z6788 u16 16) u80 80),Z1374,Z1374⟩,Z2740,Z4506,(R (R Z5505 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5680 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1761 u102 102),(R Z7339 u13 13),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5063 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z2064 120),(R Z7742 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3618,(R Z5181 u84 84)⟩,⟨⟨Z1103,(R (R Z6294 u16 16) u80 80),Z1103,Z1103⟩,(R (R (R Z2503 u80 80) u111 111) u128 128),Z3881,(R Z5306 u127 127)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),Z6859,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2836,Z4666,Z5544⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20913 ok20913)
