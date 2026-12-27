import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469212171) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 16643981398) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 8486511190180933402696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958125) (lf 1130514570298343492) (lf 1958125) (lf 1958125))) (node (node (lf 1946296333) (lf 954868679756480523) (lf 1946296333) (lf 1946296333)) (node (lf 95119232770189) (lf 1026915279752052780) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1130491476527284232) (lf 7449731143) (lf 7449731143)) (node (lf 958573) (lf 8781623031379431981064) (lf 958573) (lf 958573))) (node (node (lf 46731190509573) (lf 1026906483658752028) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387172460461703204) (lf 7822257256844736544822) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103972048137830297584173128) (lf 1103492969312894996) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3309861) (lf 720658410730946582) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 126455380754476) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 1008908577555529786) (lf 106115691405495) (lf 106115691405495)) (node (lf 107598678076771388835266596) (lf 1130514568150859812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 7969885249331675054128) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 12482723851) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 837764092583641132) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177416278150) (lf 9150566961834990714964) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007251) (lf 1103512765085892696) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 1026937269984591883) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 954863182198259764) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1103492968507588616) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 6272568601973985820684) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 837755299711893532) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505339063) (lf 9150449851752004452406) (lf 135802505339063) (lf 135802505339063)) (node (lf 6107586635) (lf 134702523662358) (lf 6107586635) (lf 6107586635)) (node (lf 3522861) (lf 828753601639006240) (lf 3522861) (lf 3522861))) (node (node (lf 103914654638221) (lf 105565330604086) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 8265042170506912530496) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1103500667102363686) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 108864000032838) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 868363) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 9150404810258172526636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 1035951066443415638) (lf 119310502125765) (lf 119310502125765)) (node (lf 958549) (lf 7231799291609604079624) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 123152416636939) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 105560230330420) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623764) (lf 1103473177566429196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326217) (lf 7305676342096147333132) (lf 3326217) (lf 3326217))) (node (node (lf 14564139159) (lf 8412670146501176623132) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 1008906378532274230) (lf 12953526455) (lf 12953526455)) (node (lf 745559) (lf 1130493677161185312) (lf 745559) (lf 745559)) (node (lf 3522871) (lf 891802893152731172) (lf 3522871) (lf 3522871))) (node (node (lf 1564831) (lf 126456320278586) (lf 1564831) (lf 1564831)) (node (lf 1597507) (lf 105560230510656) (lf 1597507) (lf 1597507)) (node (lf 1621353597059760200) (lf 134702523875376) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506539) (lf 7453376426261984362564) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122439) (lf 119852807651339) (lf 1122439) (lf 1122439)) (node (lf 102266125508770) (lf 8486367059599694495788) (lf 102266125508770) (lf 102266125508770)) (node (lf 13826089154) (lf 8486529217773582450784) (lf 13826089154) (lf 13826089154)) (node (lf 16712130791) (lf 972878683709308936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 123151745466420) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 1103464382010146836) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 8781541968785162420236) (lf 3227927) (lf 3227927))) (node (node (lf 972878685320413320) (lf 8486529180390187106332) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953559227) (lf 8043645209526441345082) (lf 12953559227) (lf 12953559227)) (node (lf 6913024067) (lf 1103500666699710496) (lf 6913024067) (lf 6913024067)) (node (lf 3195205) (lf 7969885243834116915238) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899512387) (lf 8043735289215570313288) (lf 4899512387) (lf 4899512387)) (node (lf 7315693613) (lf 138003206307928) (lf 7315693613) (lf 7315693613)) (lf 3539321)))) (node (node (node (node (lf 548869) (lf 864776894657298443) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 14630600794) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 9150611991234194735176) (lf 56630687899719) (lf 56630687899719)) (node (lf 958563) (lf 1130534361507938372) (lf 958563) (lf 958563))) (node (node (lf 95118293082253) (lf 1026926274868150283) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 8412697176895033917484) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 1130494775062216712) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 6051198665889813790732) (lf 2056381) (lf 2056381))) (node (node (lf 10182981046450943836164) (lf 6863008536317934354460) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 8412553067204515938358) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 137998642249748) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260711) (lf 972878684648833046) (lf 3260711) (lf 3260711))) (node (node (lf 156132597465100) (lf 12482723892) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691372703) (lf 8412697184591615311930) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820260036) (lf 1130534359360454692) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178841) (lf 891817192172601406) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 13422362635) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 94563771777068) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 9150593983432754987092) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 123154362794070) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 954865381221548084) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 134699302060040) (lf 5704933395) (lf 5704933395)) (node (lf 3285391) (lf 7305631306099873546252) (lf 3285391) (lf 3285391))) (node (node (lf 12282224791) (lf 8486367050803601473564) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841255) (lf 8265042165009354391606) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020867820241098) (lf 1103489670912180246) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260721) (lf 891813892027105312) (lf 3260721) (lf 3260721))) (node (node (lf 8117414157133615890572) (lf 119858981978166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691421873) (lf 9150485886046581620800) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805189808295) (lf 1130500274902138922) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 118759604682840) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000375941) (lf 837764092583575563) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 837764094462738476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 125351439925334) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007253) (lf 8781325793804024987656) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 126452897759334) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 1008916274136809524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 1130500272888872972) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260685) (lf 7305703363693911605260) (lf 3260685) (lf 3260685))) (node (node (lf 12416360585) (lf 981870486714236956) (lf 12416360585) (lf 12416360585)) (node (lf 136352328261814) (lf 8265123229802647207990) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1130496975696117792) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 828759099599880230) (lf 3473723) (lf 3473723))) (node (node (lf 53328528793629) (lf 116561118134336) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 8486484164185122619456) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130512369932877872) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 909834883848290372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 136348502523956) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8412616112101741101100) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315480645) (lf 9150621011627589025888) (lf 7315480645) (lf 7315480645)) (node (lf 2039929) (lf 7969849198544423469064) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 1008926169741606964) (lf 1466419) (lf 1466419)) (node (lf 7986667543) (lf 1103472078591655956) (lf 7986667543) (lf 7986667543)) (node (lf 3391773) (lf 972854492306014220) (lf 3391773) (lf 3391773))) (node (node (lf 12550643859) (lf 9150620974244193681436) (lf 12550643859) (lf 12550643859)) (node (lf 12953559197) (lf 9150449853951027707962) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1130534359092019232) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 972868785957175334) (lf 3260743) (lf 3260743))) (node (node (lf 106113677893777) (lf 14227783764) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778691653) (lf 954873079279550536) (lf 6778691653) (lf 6778691653)) (node (lf 15906676909) (lf 138004682702958) (lf 15906676909) (lf 15906676909)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 1026906483658555403) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 15033253984) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1026937269984608340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974899) (lf 1103512763877933126) (lf 974899) (lf 974899))) (node (node (lf 94567664820356) (lf 109960223178824) (lf 94567664820356) (lf 94567664820356)) (node (lf 130303739076749) (lf 8412724198492798189612) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190345) (lf 134702523547656) (lf 15101190345) (lf 15101190345)) (node (lf 1941725) (lf 828743704692031500) (lf 1941725) (lf 1941725))) (node (node (lf 10537312389) (lf 8412535038512355262492) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 7379562420672666271798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 1130491477466808342) (lf 14564368585) (lf 14564368585)) (node (lf 3195179) (lf 855766399552307222) (lf 3195179) (lf 3195179))) (node (node (lf 12684894365) (lf 704564) (lf 12684894365) (lf 12684894365)) (node (lf 864796144299327662) (lf 9150593969139103825978) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1099008066820014244) (lf 101166210785318) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359067) (lf 1071961177267748926) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 1106006) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 94565113954348) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729259986953) (lf 9150621005030519259220) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056371) (lf 7231790284410349322248) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 136348502523990) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1116994970222805044) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 738667311682322444) (lf 3514795) (lf 3514795))) (node (node (lf 10134659209) (lf 900805693153017884) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 954863182332723254) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 7305793446681575456800) (lf 3424565) (lf 3424565))) (node (node (lf 270367) (lf 12214681654) (lf 270367) (lf 270367)) (node (lf 106115557171377) (lf 8412670166292385923136) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108012517094375590) (lf 1103490771766001706) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539303) (lf 7969876249829001691198) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221666949) (lf 94565113888779) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 837764095804915756) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270217) (lf 8412724223781565628506) (lf 14564270217) (lf 14564270217)) (node (lf 8121147479) (lf 7305658325498614562824) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 116554004594740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406036) (lf 1103489670241091596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260687) (lf 972878683977744396) (lf 3260687) (lf 3260687))) (node (node (lf 14563942537) (lf 1116978477548617756) (lf 14563942537) (lf 14563942537)) (node (lf 172627486793778) (lf 8412724203990356328502) (lf 172627486793778) (lf 172627486793778)) (node (lf 15101304993) (lf 1103486373048336416) (lf 15101304993) (lf 15101304993)) (node (lf 3309887) (lf 909828290939273254) (lf 3309887) (lf 3309887))) (node (node (lf 10625612834976808796176) (lf 125357211287616) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 8486511185782886891584) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535279146) (lf 134701986414640) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506547) (lf 7969903275824812474438) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1188989884648439812) (lf 981884780365135883) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926672416781) (lf 8043735273822407524396) (lf 59926672416781) (lf 59926672416781)) (node (lf 182526178574348) (lf 137997837049864) (lf 182526178574348) (lf 182526178574348)) (node (lf 1693419988130267224) (lf 7969876220142187741192) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1237139) (lf 774704903586414620) (lf 1237139) (lf 1237139)) (node (lf 3959873587) (lf 123152416636980) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1130496974890811412) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845))) (node (node (lf 14698143891) (lf 102266124582956) (lf 14698143891) (lf 14698143891)) (node (lf 35738356244535) (lf 8412616119798322495546) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264549) (lf 134702523777060) (lf 57731139264549) (lf 57731139264549)) (node (lf 3490121) (lf 882798992432857130) (lf 3490121) (lf 3490121))) (node (node (lf 15101075617) (lf 126458065109076) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 1026930672914841672) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960527) (lf 909831586185822270) (lf 7449960527) (lf 7449960527)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 425991) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 136354743648356) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486173379) (lf 8265123246295321624660) (lf 127007486173379) (lf 127007486173379)) (node (lf 13651122103079349665842) (lf 134703731245130) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385041) (lf 1117002667811340360) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 1026915280154820652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101141137) (lf 1103489669972656136) (lf 15101141137) (lf 15101141137)) (node (lf 974959) (lf 7453151215494289850380) (lf 974959) (lf 974959))) (node (node (lf 954848892909928580) (lf 7084387479601361141788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 1103475377260806166) (lf 16711950553) (lf 16711950553)) (node (lf 3375405) (lf 8781541974282720559126) (lf 3375405) (lf 3375405))) (node (node (lf 14832345237) (lf 15435874356) (lf 14832345237) (lf 14832345237)) (node (lf 860289795624386718) (lf 9150620990736868098106) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731273252903) (lf 1103490771497566246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 107764488405060) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 819749695953223724) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 1035947767908483158) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056518695862450) (lf 5903633718300100444168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 119853881704459) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 981890277923356724) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1103469879031496716) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 7453232280287582666764) (lf 3211529) (lf 3211529))) (node (node (lf 12416458903) (lf 900805694495195164) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925142) (lf 8486457137089800208438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510305367) (lf 137998776467478) (lf 6510305367) (lf 6510305367)) (node (lf 3359031) (lf 855785095276511268) (lf 3359031) (lf 3359031))) (node (node (lf 1319071) (lf 116560715481146) (lf 1319071) (lf 1319071)) (node (lf 869299194305118368) (lf 981890277923536960) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273498697) (lf 1103500667370799146) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359083) (lf 8781541996272953114686) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 105557411659787) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 864785692227010604) (lf 102815948431523) (lf 102815948431523)) (node (lf 7181393995) (lf 1026940568922259546) (lf 7181393995) (lf 7181393995)) (node (lf 974903) (lf 7305703361494888349704) (lf 974903) (lf 974903))) (node (node (lf 1187977) (lf 116558702215196) (lf 1187977) (lf 1187977)) (node (lf 106114751783085) (lf 1035944469373550644) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106587207) (lf 1103500665357533196) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195157) (lf 8781505939988143390732) (lf 3195157) (lf 3195157))) (node (node (lf 972865490509791368) (lf 9150566931048665137180) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12685107371) (lf 1026920777712959542) (lf 12685107371) (lf 12685107371)) (node (lf 6913040483) (lf 1103490771094913056) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 7305766428382346068006) (lf 3440961) (lf 3440961))) (node (node (lf 106113677910173) (lf 116561655005256) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 9150611986836148224064) (lf 14161633475) (lf 14161633475)) (node (lf 7315742821) (lf 134703329247300) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 8781623065464292442182) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 981886979388424203) (lf 106507) (lf 106507)) (node (lf 11068532859376786243596) (lf 954857686116761644) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 1130484879457419272) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 891787499989942280) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 1117018059967332404) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1103486372243030036) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277089) (lf 882786897804951572) (lf 3277089) (lf 3277089))) (node (node (lf 119857371906194) (lf 11543429164) (lf 119857371906194) (lf 119857371906194)) (node (lf 4362592303) (lf 8412670162993851039802) (lf 4362592303) (lf 4362592303)) (node (lf 57731139018789) (lf 1130511269615927332) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490125) (lf 882806693846089776) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 15033172054) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503516619794991923246) (lf 134702925938750) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 85770967089180) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 123159932829786) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1008916274808094792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958065) (lf 1103500669115629636) (lf 1958065) (lf 1958065))) (node (node (lf 1946263557) (lf 105558888153099) (lf 1946263557) (lf 1946263557)) (node (lf 130303739125901) (lf 94565114232876) (lf 130303739125901) (lf 130303739125901)) (node (lf 909391) (lf 1103472077786349576) (lf 909391) (lf 909391)) (node (lf 25502318700) (lf 1071931485487693832) (lf 25502318700) (lf 25502318700))) (node (node (lf 46732801187861) (lf 1035913683047710748) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703188) (lf 837769592020877366) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12691792317210438565960) (lf 1130514567077117972) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 11543593004) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 1026922976333447226) (lf 106115691405487) (lf 106115691405487)) (node (lf 107598678076773038304034852) (lf 1103500666968145956) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473749) (lf 891809490222497840) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 12885426187) (lf 1335431) (lf 1335431)) (node (lf 94569074278532) (lf 864785690750517292) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 8412724220483030745172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 1130534362850115672) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 116555346771979) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1008906378532012084) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1130514566271811592) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 7231799293808627335180) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 9150422815860589019164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 7822320307239519846454) (lf 101717107859607) (lf 101717107859607)) (node (lf 190221619183690) (lf 138001058545686) (lf 190221619183690) (lf 190221619183690)) (node (lf 3178801) (lf 7305658338692754096160) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682637) (lf 109963377180726) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 8412616123096857378880) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 134701315325990) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 1071965575314260038) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000343173) (lf 16643981319) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 7084387488397454164012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 123152416637014) (lf 110514274869385) (lf 110514274869385)) (node (lf 958517) (lf 7305586267904576503816) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 1117015860944044043) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1116998268757737524) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 1130494775330652172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 10805747849) (lf 8486457122796149047324) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 1026920777310191670) (lf 136902151184567) (lf 136902151184567)) (node (lf 745503) (lf 1103473178908606496) (lf 745503) (lf 745503)) (node (lf 3359035) (lf 909817291662245924) (lf 3359035) (lf 3359035))) (node (node (lf 12819095703) (lf 12483117114) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1116998268757917760) (lf 4765294659) (lf 4765294659)) (node (lf 1621361843598311496) (lf 1130507971886301232) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3285391) (lf 7969885260326791331908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 123151745187851) (lf 1237127) (lf 1237127)) (node (lf 102266259726498) (lf 864785693569187884) (lf 102266259726498) (lf 102266259726498)) (node (lf 14631420107) (lf 1026943867457142880) (lf 14631420107) (lf 14631420107)) (node (lf 16712130743) (lf 101164197412872) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 125351037157428) (lf 11879686289) (lf 11879686289)) (node (lf 5839151127) (lf 1130485979774369812) (lf 5839151127) (lf 5839151127)) (node (lf 3277079) (lf 7969903243938975268876) (lf 3277079) (lf 3277079))) (node (node (lf 10671595667) (lf 1026906484061798428) (lf 10671595667) (lf 10671595667)) (node (lf 12685107373) (lf 8265006138411358617658) (lf 12685107373) (lf 12685107373)) (node (lf 6913024035) (lf 1130522264463933472) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 891803992664358950) (lf 3162439) (lf 3162439))) (node (node (lf 10805813393) (lf 126457259802696) (lf 10805813393) (lf 10805813393)) (node (lf 5704851525) (lf 8265096218100487585864) (lf 5704851525) (lf 5704851525)) (node (lf 892973) (lf 16443179112) (lf 892973) (lf 892973)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 85767678558219) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 136354072559706) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1117002666804592712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958547) (lf 1130514570432561222) (lf 958547) (lf 958547))) (node (node (lf 95118293049477) (lf 105560230330375) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 8486484153190006341676) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 1103475376321282056) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 6124985642184786214924) (lf 2007277) (lf 2007277))) (node (node (lf 10537312403) (lf 7084369465202851627036) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 8486340043499488362550) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 1103512760522489876) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 101165136936982) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 12885426228) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309487) (lf 981886980462428218) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099008066820260004) (lf 1103475378334548006) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227993) (lf 909831590682116158) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 981879282806980652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 8486529211176512684116) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 5534653800828964536328) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 123151745466379) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 102260353220660) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 137997836943368) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7453205258689818394636) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 864776897476165660) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841239) (lf 8412616117599299239990) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 1103490770423824406) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 101165808025632) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 954868679890862144) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846534) (lf 134702523826218) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539301) (lf 1071975470918910040) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 94563771711499) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 1117018059967332438) (lf 14564270277) (lf 14564270277)) (node (lf 2023543) (lf 7305631303900850290696) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 136347495776267) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 1026930672914726964) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 134702523580428) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162383) (lf 7453277316283856453644) (lf 3162383) (lf 3162383))) (node (node (lf 14563844233) (lf 1008892084881113116) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 8412697182392592056374) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 1103478676466827296) (lf 6510288929) (lf 6510288929)) (node (lf 3506491) (lf 855785095410728998) (lf 3506491) (lf 3506491))) (node (node (lf 35736342732817) (lf 12885606464) (lf 35736342732817) (lf 35736342732817)) (node (lf 13356277955) (lf 981890278997311552) (lf 13356277955) (lf 13356277955)) (node (lf 58830516477995) (lf 1130514568956166192) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359091) (lf 972885278631592004) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1188959098322862084) (lf 136347495333899) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 900814490588217388) (lf 24741897609229) (lf 24741897609229)) (node (lf 5033730061) (lf 1117015860944126048) (lf 5033730061) (lf 5033730061)) (node (lf 13872496543863466164312) (lf 855758702970912776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220755) (lf 6862963500321660567580) (lf 1220755) (lf 1220755)) (node (lf 3691421747) (lf 1026940568519524404) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1103473178103300116) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 1071933684510949388) (lf 3440925) (lf 3440925))) (node (node (lf 14698127507) (lf 1116978477548781596) (lf 14698127507) (lf 14698127507)) (node (lf 12684992669) (lf 7822320309438543102010) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 1103473179177041956) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 828759099868315690) (lf 3293511) (lf 3293511))) (node (node (lf 123705863938193) (lf 119860995244116) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115941660810297348) (lf 9150539933640156676168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 1103489673596534846) (lf 1957999) (lf 1957999)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 85769020735499) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 136354475212896) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 1035944469373567060) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 1130534361642156102) (lf 811091) (lf 811091))) (node (node (lf 94568470151309) (lf 1008916274136809483) (lf 94568470151309) (lf 94568470151309)) (node (lf 6936768500368374268044) (lf 1008900881645305900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695945) (lf 138001058430984) (lf 1695945) (lf 1695945)) (node (lf 1941693) (lf 7010429357724455305228) (lf 1941693) (lf 1941693))) (node (node (lf 14295474325) (lf 8486322014807327686684) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 7822284278442500816950) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 1103472078725873686) (lf 16711885013) (lf 16711885013)) (node (lf 3244331) (lf 882787997316579350) (lf 3244331) (lf 3244331))) (node (node (lf 14832378013) (lf 14630469684) (lf 14832378013) (lf 14832378013)) (node (lf 864796144299327646) (lf 1026922976736215098) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892455) (lf 134702523793446) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 891820490707484740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1116987273641361452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 1117009263874359380) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 136347495612427) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 900825483422728244) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1130484879725854732) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 6272640659568023879692) (lf 3547567) (lf 3547567))) (node (node (lf 12416376981) (lf 8265042150715703230492) (lf 12416376981) (lf 12416376981)) (node (lf 135801968320663) (lf 8043735279319965663286) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1103500666028621846) (lf 15101304989) (lf 15101304989)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 8486457142587358347328) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720617126) (lf 1130512369530224682) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211625) (lf 882809987549134910) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 9150422824656682041388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 8486511200076538052698) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147447) (lf 747672311913824264) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 102265050841116) (lf 1187981) (lf 1187981)) (node (lf 1369121227842879504) (lf 981901273039798324) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9002984002601856041108) (lf 1103490769752735756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293455) (lf 101164465848332) (lf 3293455) (lf 3293455))) (node (node (lf 14564139169) (lf 8265123215508996046876) (lf 14564139169) (lf 14564139169)) (node (lf 172627486793770) (lf 8486511180285328752694) (lf 172627486793770) (lf 172627486793770)) (node (lf 15101272225) (lf 1130507970812559392) (lf 15101272225) (lf 15101272225)) (node (lf 3350935) (lf 972878685722574886) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 126456722931776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 1008911876761583680) (lf 13624729795) (lf 13624729795)) (node (lf 13355929156955920744490) (lf 1130534360165761072) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3252619) (lf 909835983359918150) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989885118226438) (lf 864793387331960843) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 59926403915789) (lf 8265096202707324796972) (lf 59926403915789) (lf 59926403915789)) (node (lf 1495254454881517580) (lf 1103458883646619656) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 136905708437720) (lf 882780300735184904) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 1117015860944044084) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 1103478675661520916) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 101165002719252) (lf 3178785) (lf 3178785))) (node (node (lf 14698373279) (lf 105564659515436) (lf 14698373279) (lf 14698373279)) (node (lf 4362592315) (lf 900822187169611834) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520101) (lf 1103486373316771876) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162443) (lf 891806191687614506) (lf 3162443) (lf 3162443))) (node (node (lf 8265006124671624773776) (lf 14227947604) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 1035937872303800392) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960495) (lf 1130514569895690302) (lf 7449960495) (lf 7449960495)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1105972) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 15435907174) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 927851487757353094) (lf 8412697198885266473044) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023669) (lf 1103512764146368586) (lf 2023669) (lf 2023669))) (node (node (lf 647185) (lf 116557292945492) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646737) (lf 1130511267736879112) (lf 1646737) (lf 1646737)) (node (lf 974911) (lf 7969660049559096819724) (lf 974911) (lf 974911))) (node (node (lf 1237015) (lf 7379535384781250838556) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 8412580088802280210486) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885001) (lf 1130496975025029142) (lf 16711885001) (lf 16711885001)) (node (lf 3391789) (lf 972859989864153110) (lf 3391789) (lf 3391789))) (node (node (lf 12684861581) (lf 868404) (lf 12684861581) (lf 12684861581)) (node (lf 1581121) (lf 1116994970223198266) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1130512369261789222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 1071964475802632260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 15435874311) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8043600165833586163756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098123534404) (lf 119853881704534) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2007157) (lf 6051207670890045292552) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 1117012562409111563) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1008911876090232884) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1130491476795719692) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 747674510937079820) (lf 3227913) (lf 3227913))) (node (node (lf 14563942551) (lf 9150485866255372320796) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 954863183674900534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794715) (lf 1103512760656707606) (lf 794715) (lf 794715)) (node (lf 3408183) (lf 882806693040783396) (lf 3408183) (lf 3408183))) (node (node (lf 10805829783) (lf 12482953274) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305052832) (lf 1008911876090413120) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66527500755017) (lf 134701583761450) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 7969903271426765963326) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 109955995041803) (lf 188423) (lf 188423)) (node (lf 837765199746654370) (lf 8043645201829859950636) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 58829979639883) (lf 9150612001129799385178) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 855785093397463048) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 10469687324) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 116555346772020) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587159) (lf 134699570495500) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227925) (lf 7305793435686459179020) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320429716) (lf 8412724189696705167388) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819325107) (lf 7379562422871689527354) (lf 12819325107) (lf 12819325107)) (node (lf 7181475939) (lf 1130512368859136032) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 855775195645329446) (lf 3506497) (lf 3506497))) (node (node (lf 123705863954589) (lf 13422477384) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 134703463465030) (lf 893035) (lf 893035)) (node (lf 3449251) (lf 1071965570348154950) (lf 3449251) (lf 3449251)))) (node (node (node (lf 352267) (lf 1026922976333217803) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 647243) (lf 1103464381204840456) (lf 647243) (lf 647243)) (node (lf 136905573990584) (lf 8781541966586139164680) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 29139004465171) (lf 819740897712701468) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 1117019159478976564) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 1130507970007253012) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 7969885233938512265236) (lf 3178789) (lf 3178789))) (node (node (lf 119859250970780) (lf 119858310889516) (lf 119859250970780) (lf 119859250970780)) (node (lf 4362592287) (lf 954865382698156090) (lf 4362592287) (lf 4362592287)) (node (lf 59930162274341) (lf 1103490771363348516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539277) (lf 972878686393663536) (lf 3539277) (lf 3539277))) (node (node (lf 2886000675) (lf 15301640278) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404162) (lf 8412697192288196706376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911055) (lf 1130534361105285182) (lf 16040911055) (lf 16040911055)) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 85765396856843) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 125358956118106) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404100) (lf 9150593976835685220424) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941681) (lf 134703328591940) (lf 1941681) (lf 1941681))) (node (node (lf 3020136461) (lf 981890277923356683) (lf 3020136461) (lf 3020136461)) (node (lf 103915728511141) (lf 1116987273641639980) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695947) (lf 1130493675550572552) (lf 1695947) (lf 1695947)) (node (lf 2056429) (lf 5534689831825006821388) (lf 2056429) (lf 2056429))) (node (node (lf 46732801122309) (lf 85769020932124) (lf 46732801122309) (lf 46732801122309)) (node (lf 11363716796102272647188) (lf 8043618185729653817398) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900403601495457864) (lf 1103500665894404116) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559))) (node (node (lf 156132798865428) (lf 136350985551916) (lf 156132798865428) (lf 156132798865428)) (node (lf 106115691405471) (lf 102261695627322) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 134701181108260) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 8781623053369664536624) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 13422362631) (lf 1597575) (lf 1597575)) (node (lf 125355869642914) (lf 900814488306352172) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 8486511196778003169364) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 134706147213416) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 1117009263874179083) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1116992771199516724) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1103500665089097736) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 10671546515) (lf 864776896133988380) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 900819986804178998) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853195) (lf 1103486372377247766) (lf 14832853195) (lf 14832853195)) (node (lf 3211569) (lf 7305676353091263610912) (lf 3211569) (lf 3211569))) (node (node (lf 103914386137229) (lf 116560447045686) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 8486403099391829803072) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 1103512761730449446) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 972888582535184458) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 16643981323) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 7379535393577343860780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 1117015860944044118) (lf 14564270279) (lf 14564270279)) (node (lf 2040053) (lf 7969669054559328321544) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 125351439925259) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 954873077803057204) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 1103475376589717516) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 8781415867995595816972) (lf 3195149) (lf 3195149))) (node (node (lf 12416458901) (lf 954848890023739420) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 1035927976699150390) (lf 16711622839) (lf 16711622839)) (node (lf 712783) (lf 1130494776672829472) (lf 712783) (lf 712783)) (node (lf 3391803) (lf 972867686445547556) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 136351925076026) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8265123235300205346880) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843598295112) (lf 1103489672657010736) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3309935) (lf 891820485338775620) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 125351036878859) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 14631395522) (lf 9150612004428334268512) (lf 14631395522) (lf 14631395522)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 10469851164) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 7114244148) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 1103469879568367636) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 909804097522712588) (lf 3293463) (lf 3293463))) (node (node (lf 12550660253) (lf 9150611967044938924060) (lf 12550660253) (lf 12550660253)) (node (lf 12685107357) (lf 8412580091001303466042) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 134700912672800) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 909818391173873702) (lf 3211591) (lf 3211591))) (node (node (lf 12953329821) (lf 13422641224) (lf 12953329821) (lf 12953329821)) (node (lf 6778593349) (lf 8412670170690432434248) (lf 6778593349) (lf 6778593349)) (node (lf 1941733) (lf 16845832296) (lf 1941733) (lf 1941733)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 981870486713761803) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 125359358771296) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 981901273039814740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 1103500669249847366) (lf 974947) (lf 974947))) (node (node (lf 774704907479523460) (lf 105560230330379) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130304007577741) (lf 981879283881033772) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1130496974085505032) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 6272559594774731063308) (lf 2007261) (lf 2007261))) (node (node (lf 14295408787) (lf 7379517370382741323804) (lf 14295408787) (lf 14295408787)) (node (lf 11437260579116744491030) (lf 837769593363054646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272277) (lf 1130534358286712852) (lf 15101272277) (lf 15101272277)) (node (lf 3326247) (lf 7305766419586253045782) (lf 3326247) (lf 3326247))) (node (node (lf 10805813397) (lf 13422362676) (lf 10805813397) (lf 10805813397)) (node (lf 105015911309471) (lf 9150566947541339553850) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099004218327990436) (lf 1130496976098770982) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277145) (lf 972881985465417790) (lf 3277145) (lf 3277145)))) (node (node (node (lf 873787397950718084) (lf 14227767307) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125355869642884) (lf 1008900880973856812) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333745223) (lf 1026937270387376212) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056419) (lf 6272523563778688778248) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 126450683002891) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 981886979388424244) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1103512759717183496) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 828752500785184780) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 9150449837458353291292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 8486403093894271664182) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 1130512368188047382) (lf 14832853205) (lf 14832853205)) (node (lf 3375413) (lf 7305766425083811184672) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 8043735284817523802176) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846502) (lf 1130507971483648042) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408231) (lf 130854232637544) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221601413) (lf 1008900880973791243) (lf 13221601413) (lf 13221601413)) (node (lf 25841543503907) (lf 8264979109117012951084) (lf 25841543503907) (lf 25841543503907)) (node (lf 13490495625) (lf 126450951569494) (lf 13490495625) (lf 13490495625)) (node (lf 991351) (lf 738665112659066888) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 1035937872303685684) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 1103486371706159116) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 855785093665898508) (lf 3211535) (lf 3211535))) (node (node (lf 14564139157) (lf 1026906483659030556) (lf 14564139157) (lf 14564139157)) (node (lf 34638576115755) (lf 981884781439172662) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556769312) (lf 1130500274231050272) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522875) (lf 882806693175001126) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 119859653066816) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 9150566950839874437184) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164705535475786) (lf 1103500667773452336) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391859) (lf 8781623064364780814404) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 837769590141796363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 9150485875051465343020) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315480589) (lf 9150621013826612281444) (lf 7315480589) (lf 7315480589)) (node (lf 1693419988264583272) (lf 8781505937789120135176) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 7379472334386467536924) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1117012562409111604) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1130494775867523092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473693) (lf 7305586274501646270484) (lf 3473693) (lf 3473693))) (node (node (lf 14698373277) (lf 11543150636) (lf 14698373277) (lf 14698373277)) (node (lf 864795044787617948) (lf 900822185827434554) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 855785095679164458) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111478853827) (lf 981894675970048072) (lf 117111478853827) (lf 117111478853827)) (node (lf 7449960551) (lf 1103490773108179006) (lf 7449960551) (lf 7449960551)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 1116978477548142603) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 126459138850916) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 116555346788436) (lf 127007083520195) (lf 127007083520195)) (node (lf 811059) (lf 1103500669518282826) (lf 811059) (lf 811059))) (node (node (lf 94568470126724) (lf 1026930675263766600) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488486564) (lf 9150593961442522431532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843407) (lf 1103486371437723656) (lf 1843407) (lf 1843407)) (node (lf 1810621) (lf 7231790286609372577804) (lf 1810621) (lf 1810621))) (node (node (lf 14295408773) (lf 819740901202378780) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 864791189785149494) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930377) (lf 1103473178237517846) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309867) (lf 7969885235038023893014) (lf 3309867) (lf 3309867))) (node (node (lf 10537312397) (lf 15033172020) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299262110) (lf 9150611983537613340730) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616135) (lf 138001058676774) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 909834889216999492) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 15033171979) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 7379517379178834346028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1008926169741606998) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 7969660047360073564168) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 1008926169741606923) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 954868679756480564) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1103464381473275916) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 828753600296828940) (lf 3383707) (lf 3383707))) (node (node (lf 14563860629) (lf 8412616103305648078876) (lf 14563860629) (lf 14563860629)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 1130522263792844822) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 828755800930730020) (lf 3506485) (lf 3506485))) (node (node (lf 253975) (lf 105565599039546) (lf 253975) (lf 253975)) (node (lf 106115288670369) (lf 954868681233039424) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1103492970789290026) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309929) (lf 7969885257028256448574) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7231862348606289805445) (lf 100059182432267) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 7379562415175108132908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1008926170412744794) (lf 1663051) (lf 1663051)) (node (lf 974951) (lf 7305676339897124077576) (lf 974951) (lf 974951))) (node (node (lf 10805715081) (lf 105563585773596) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 1008922871206674484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 1103492968776024076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 7305766414088694906892) (lf 3326223) (lf 3326223))) (node (node (lf 14564139145) (lf 8412697168098940895260) (lf 14564139145) (lf 14564139145)) (node (lf 172627285393450) (lf 1008906379203444790) (lf 172627285393450) (lf 172627285393450)) (node (lf 123709823844512) (lf 1103489671583268896) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375425) (lf 101166210678822) (lf 3375425) (lf 3375425))) (node (node (lf 10625756967207516225552) (lf 12885770304) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 9150593972437638709312) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164155175485482) (lf 134702926594110) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375481) (lf 8781560015069509140550) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004101) (lf 954865381221548043) (lf 13490004101) (lf 13490004101)) (node (lf 11068532859376786292772) (lf 8412670155297269645356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 182526178525196) (lf 1130480481410842632) (lf 182526178525196) (lf 182526178525196)) (node (lf 136905708437688) (lf 7453376393276635529224) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1466515) (lf 8486276978811053899804) (lf 1466515) (lf 1466515)) (node (lf 12282388643) (lf 1035953265466703924) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 134702523645972) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553))) (node (node (lf 14698373267) (lf 109962706092076) (lf 14698373267) (lf 14698373267)) (node (lf 35738356211759) (lf 954865381355978810) (lf 35738356211759) (lf 35738356211759)) (node (lf 59930430971973) (lf 1130507971080994852) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391821) (lf 909820590197129258) (lf 3391821) (lf 3391821))) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 109958277021768) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927759) (lf 1103500668712976446) (lf 7449927759) (lf 7449927759)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 425995) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 136354877866086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 8486484175180238897236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 1130534361910591562) (lf 2056437) (lf 2056437))) (node (node (lf 253963) (lf 116554004594699) (lf 253963) (lf 253963)) (node (lf 8707709976289488437388) (lf 1116987273641803820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843345) (lf 1103490769484300296) (lf 1843345) (lf 1843345)) (node (lf 909375) (lf 666609717644263436) (lf 909375) (lf 909375))) (node (node (lf 10256632915856606773254) (lf 837755298369716252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 8486367065097252634678) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454554312) (lf 1103478675795738646) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457325) (lf 8781623039076013375510) (lf 3457325) (lf 3457325))) (node (node (lf 14832345229) (lf 16643981364) (lf 14832345229) (lf 14832345229)) (node (lf 35738356162593) (lf 7822320312737077985344) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214755541699262988326) (lf 1103492970520854566) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490145) (lf 909835988728627270) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 15436144742) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 8486322023603420708908) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532535098123534344) (lf 1117012562409111638) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 991349) (lf 6124994647185017716744) (lf 991349) (lf 991349))) (node (node (lf 927837191354318982) (lf 1026943867054456843) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 1026926274868150324) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1103472078054785036) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 828755799320117260) (lf 3260681) (lf 3260681))) (node (node (lf 12416376969) (lf 954848888681562140) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794711) (lf 1130534358420930582) (lf 794711) (lf 794711)) (node (lf 3424567) (lf 101166076461092) (lf 3424567) (lf 3424567))) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 1026926274868330560) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738633) (lf 1103512761998884906) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 972881980096708670) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 116553870114827) (lf 319495) (lf 319495)) (node (lf 95669055742114) (lf 8265006130714777223212) (lf 95669055742114) (lf 95669055742114)) (node (lf 99740291233317385788735498) (lf 9150621008329054142554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 882806691161735176) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319057) (lf 119857237147676) (lf 1319057) (lf 1319057)) (node (lf 12953460911) (lf 1117009263874179124) (lf 12953460911) (lf 12953460911)) (node (lf 5973401671) (lf 1103512759985618956) (lf 5973401671) (lf 5973401671)) (node (lf 3162391) (lf 7453376395475658784780) (lf 3162391) (lf 3162391))) (node (node (lf 972878684649324680) (lf 1008892085552283676) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819325099) (lf 7822284280641524072506) (lf 12819325099) (lf 12819325099)) (node (lf 6778806339) (lf 1103492970118201376) (lf 6778806339) (lf 6778806339)) (node (lf 3522881) (lf 8781505954281794551846) (lf 3522881) (lf 3522881))) (node (node (lf 12953329823) (lf 119860189937736) (lf 12953329823) (lf 12953329823)) (node (lf 8338874188302428700867) (lf 1116998268758081600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742765) (lf 138002266783818) (lf 7315742765) (lf 7315742765)) (node (lf 3473785) (lf 8781623067663315697738) (lf 3473785) (lf 3473785)))) (node (node (node (lf 614411) (lf 102261695397899) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 981879282807259180) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1130485978969063432) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 909801898499457032) (lf 2056411) (lf 2056411))) (node (node (lf 46731190509587) (lf 954848888547082268) (lf 46731190509587) (lf 46731190509587)) (node (lf 837769598262853778) (lf 136347495776308) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 1103489670777962516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 891794097059708948) (lf 3195173) (lf 3195173))) (node (node (lf 119859250954386) (lf 123156845821996) (lf 119859250954386) (lf 119859250954386)) (node (lf 4228341815) (lf 9150539925943575281722) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 1130512369127571492) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375445) (lf 101166881767472) (lf 3375445) (lf 3375445))) (node (node (lf 11208532131) (lf 15435874390) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 981894677043822664) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911023) (lf 1103490773510832196) (lf 16040911023) (lf 16040911023)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 837755296490422283) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 126458467762266) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1026930673317609544) (lf 1630279) (lf 1630279)) (node (lf 15973843120) (lf 1103512763743715396) (lf 15973843120) (lf 15973843120))) (node (node (lf 80999653353768227677749252) (lf 1008911876090232843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 8265123224305089069100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695943) (lf 1103473177297993736) (lf 1695943) (lf 1695943)) (node (lf 2056413) (lf 5903624713299868942348) (lf 2056413) (lf 2056413))) (node (node (lf 10182836931262867980292) (lf 1116978477548339228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461588500) (lf 8264979114614571089974) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691900407449987498056) (lf 134700107366420) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227943) (lf 882806692101259286) (lf 3227943) (lf 3227943))) (node (node (lf 156132798865420) (lf 12214255668) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115691372719) (lf 1116994970223034426) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307497435301) (lf 1103512761596231716) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539285) (lf 882809992917844030) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 13422878792) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 954857684640104492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1008922871877861460) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 138004682096744) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 119852807929867) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 900822184887795764) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 1130522262853320712) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 8781325796003048243212) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 8412580074508629049372) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 8043681236124437119030) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569931) (lf 1130507970141470742) (lf 14698569931) (lf 14698569931)) (node (lf 3244337) (lf 7305703374689027883040) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 12214517814) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421881) (lf 900825485704495168) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143297191) (lf 1130534359494672422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 111063023288394) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 94561490010123) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981531652230) (lf 7822257251347178405932) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 1035953265466703958) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 675614717875765256) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 109956934729780) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1130496974353940492) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 828759097855049740) (lf 3244301) (lf 3244301))) (node (node (lf 14563942549) (lf 9150539909450900865052) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 100062672371766) (lf 16711688377) (lf 16711688377)) (node (lf 12913153246644708950046) (lf 1103475377931894816) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3440955) (lf 828755801064947750) (lf 3440955) (lf 3440955))) (node (node (lf 35736342749213) (lf 109964048269376) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570601027) (lf 8412697187890150195264) (lf 5570601027) (lf 5570601027)) (node (lf 59930564976683) (lf 1103490772168654896) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342703) (lf 8781541999571487998020) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1630343) (lf 7113965579) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 8265042159511796252716) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860593516738) (lf 1035951066711900256) (lf 119860593516738) (lf 119860593516738)) (node (lf 136356019617974) (lf 7305766411889671651336) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 5570224147) (lf 136349911810076) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 136347495612468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839052823) (lf 1130491477332590612) (lf 5839052823) (lf 5839052823)) (node (lf 3326231) (lf 8781559983183671934988) (lf 3326231) (lf 3326231))) (node (node (lf 14698143901) (lf 1035913683316555804) (lf 14698143901) (lf 14698143901)) (node (lf 12953559213) (lf 8486367067296275890234) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 137999447556128) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 8781559997477323096102) (lf 3227975) (lf 3227975))) (node (node (lf 15100813469) (lf 136352864600136) (lf 15100813469) (lf 15100813469)) (node (lf 55531042054213) (lf 8486457146985404858440) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941677) (lf 134706147819630) (lf 1941677) (lf 1941677)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 1008892084880637963) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1008922871206690900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974931) (lf 134703462809670) (lf 974931) (lf 974931))) (node (node (lf 85771571798148) (lf 1116998268757737483) (lf 85771571798148) (lf 85771571798148)) (node (lf 103915460010125) (lf 9150566939844758159404) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1130500272620437512) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 6493920523659648335884) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 9150422830154240180278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 1103469879702585366) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162411) (lf 7969849206241004863510) (lf 3162411) (lf 3162411))) (node (node (lf 10805813389) (lf 14227767348) (lf 10805813389) (lf 10805813389)) (node (lf 7084410014100092207262) (lf 1008908578226700346) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003074083391570215076) (lf 1130500274633703462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342681) (lf 104465953521726) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1089541) (lf 704519) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1026915279751774252) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 7305541231908302716936) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 7114244107) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1026922976333217844) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1130534357481406472) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251))) (node (node (lf 10805764245) (lf 7822320292945868685340) (lf 10805764245) (lf 10805764245)) (node (lf 105015642742935) (lf 900819988146356278) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1103492969447112726) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 855771897110446112) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 8265096213702441074752) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071983720075411622) (lf 1103489672254357546) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457383) (lf 7305793463174249873470) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 1035922479140667399) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 8486340038001930223660) (lf 58827026571307) (lf 58827026571307)) (node (lf 119310502109321) (lf 136347495776342) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147495) (lf 828753600028393480) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 10469408796) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605713) (lf 1117002666804314164) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406084) (lf 1130507969470382092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244303) (lf 882806691430170636) (lf 3244303) (lf 3244303))) (node (node (lf 12416458889) (lf 85769021210652) (lf 12416458889) (lf 12416458889)) (node (lf 1414164371814629418) (lf 9150566945342316298294) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305049) (lf 134702523744288) (lf 15101305049) (lf 15101305049)) (node (lf 3244351) (lf 891813892429758502) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293649) (lf 123158187999296) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 8412724209487914467392) (lf 14161584323) (lf 14161584323)) (node (lf 13355938164705535475754) (lf 1130522265537675312) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424627) (lf 1071964470836527172) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 864791188308672523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 954857684774584364) (lf 59926672416805) (lf 59926672416805)) (node (lf 182526178574404) (lf 1117018059967381604) (lf 182526178574404) (lf 182526178574404)) (node (lf 1693419988264583256) (lf 7305793433487435923464) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 1026943867054456884) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603593) (lf 1103475377126588436) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 7969669061156398088212) (lf 3490077) (lf 3490077))) (node (node (lf 12550660243) (lf 100067101294636) (lf 12550660243) (lf 12550660243)) (node (lf 1564735) (lf 8265042167208377647162) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 1130496975964553252) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 909828291207708714) (lf 3457353) (lf 3457353))) (node (node (lf 12953329809) (lf 125358553464916) (lf 12953329809) (lf 12953329809)) (node (lf 125907571876035) (lf 1008916274136924232) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076833839) (lf 1130512370872401982) (lf 61030076833839) (lf 61030076833839)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 15301689444) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 1117009263874195540) (lf 127007486189767) (lf 127007486189767)) (node (lf 679987) (lf 1130522267282505802) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 109960223342664) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 8486529189186280128556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843401) (lf 1130507969201946632) (lf 1843401) (lf 1843401)) (node (lf 1126034063100707004) (lf 7305577262904345001996) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117108525670533) (lf 9150404801462079504412) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091763) (lf 8043645207327418089526) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272265) (lf 1130494776001740822) (lf 15101272265) (lf 15101272265)) (node (lf 3326251) (lf 891795196571336726) (lf 3326251) (lf 3326251))) (node (node (lf 12684861589) (lf 15301640244) (lf 12684861589) (lf 12684861589)) (node (lf 864796144030826654) (lf 1035930175990972474) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029942616103) (lf 1130507971215212582) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 972885284000301124) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 15301640199) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 7822239236948668891180) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1026940568519524438) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 666607518621007880) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 1026940568519524363) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 105558888153140) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 1130485979237498892) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 7010510422517748121612) (lf 3178761) (lf 3178761))) (node (node (lf 10805764233) (lf 8486403079600620503068) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925158) (lf 8412670160794827784246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329564) (lf 134700241584150) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522869) (lf 828759099465662500) (lf 3522869) (lf 3522869))) (node (node (lf 516127) (lf 109963645616186) (lf 516127) (lf 516127)) (node (lf 869299194305118384) (lf 9150539929242110165056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755045) (lf 1130514568553513002) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342697) (lf 891817186803892286) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 102258474123275) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 7822284272944942678060) (lf 102816082665643) (lf 102816082665643)) (node (lf 7181262915) (lf 9150593986731289870426) (lf 7181262915) (lf 7181262915)) (node (lf 974935) (lf 765686710423339016) (lf 974935) (lf 974935))) (node (node (lf 11879456905) (lf 109961632350236) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381430800) (lf 1026937269984591924) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002018649834291348) (lf 1130514566540247052) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178773) (lf 7453340366678639755276) (lf 3178773) (lf 3178773))) (node (node (lf 828750302433935496) (lf 981870487788011548) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819341499) (lf 8486529194683838267446) (lf 12819341499) (lf 12819341499)) (node (lf 1859683) (lf 1130511269347491872) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 1071957877524906022) (lf 3408193) (lf 3408193))) (node (node (lf 10805829789) (lf 136352327729216) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 1026926275271098432) (lf 15235342531) (lf 15235342531)) (node (lf 1941613) (lf 138001461477438) (lf 1941613) (lf 1941613)) (node (lf 3408249) (lf 972886378143219782) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900799099506311300) (lf 102260353220619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 8486457131592242069548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 7969885227341442498568) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1728659) (lf 774704904928591900) (lf 1728659) (lf 1728659)) (node (lf 12282388627) (lf 125351439925300) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 138001058529300) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 7969876226739257507860) (lf 3244321) (lf 3244321))) (node (node (lf 102265185861778) (lf 116559775957036) (lf 102265185861778) (lf 102265185861778)) (node (lf 4362592311) (lf 8043735281518988918842) (lf 4362592311) (lf 4362592311)) (node (lf 59930430971941) (lf 1103489671851704356) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457357) (lf 855785096081817648) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 14630469718) (lf 2617548835) (lf 2617548835)) (node (lf 125907571875973) (lf 1117002666804428872) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927727) (lf 1130522266477199422) (lf 7449927727) (lf 7449927727)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 12214255627) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 16643981418) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 981901274113589332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 134704670769240) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 1008922873824018516) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 900819985864507444) (lf 1433647) (lf 1433647)) (node (lf 123159128375440) (lf 1130512367248523272) (lf 123159128375440) (lf 123159128375440)) (node (lf 210014640652350) (lf 8781316788803793485836) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10256777031044682629126) (lf 8043618171436002656284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 864791191127326774) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1130500273559961622) (lf 1794139) (lf 1794139)) (node (lf 3506477) (lf 7305649331493499338784) (lf 3506477) (lf 3506477))) (node (node (lf 88521223348365) (lf 102266795671606) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 900825484362317888) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 1130514568285077542) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 15435874315) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 819749697295401004) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 1026943867054456918) (lf 13490512069) (lf 13490512069)) (node (lf 958565) (lf 6493929528659879837704) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 123154362876000) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1035933474257109044) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 1130493675819008012) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293449) (lf 7010528436916257636364) (lf 3293449) (lf 3293449))) (node (node (lf 14563860617) (lf 8265096193911231774748) (lf 14563860617) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 981884780365398070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794703) (lf 1103472079396962336) (lf 794703) (lf 794703)) (node (lf 3473719) (lf 855774096133701668) (lf 3473719) (lf 3473719))) (node (node (lf 1302679) (lf 125356808634426) (lf 1302679) (lf 1302679)) (node (lf 869298094524989600) (lf 1035933474257289280) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13282196222757368004680) (lf 1130534359763107882) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457387) (lf 1071961172301643838) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 5771788299) (lf 581639) (lf 581639)) (node (lf 102266259734699) (lf 8412580083304722071596) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860593516738) (lf 1117012562409242714) (lf 119860593516738) (lf 119860593516738)) (node (lf 7986667575) (lf 891813890416492552) (lf 7986667575) (lf 7986667575))) (node (node (lf 1450129) (lf 123155772080156) (lf 1450129) (lf 1450129)) (node (lf 106114751766673) (lf 119852807929908) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401623) (lf 1130534357749841932) (lf 5973401623) (lf 5973401623)) (node (lf 3211543) (lf 891789699013197836) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429704) (lf 9150593952646429409308) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227824150620029098) (lf 864793388808405050) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181492323) (lf 1130514567882424352) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7453376409769309945894) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 123158724870216) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 954873077937373256) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 134704671424600) (lf 893029) (lf 893029)) (node (lf 3506553) (lf 1071967769371410506) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155085) (lf 1116994970222805003) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 1008900880974135340) (lf 103915460059301) (lf 103915460059301)) (node (lf 647239) (lf 1103469878763061256) (lf 647239) (lf 647239)) (node (lf 2056379) (lf 972852293282758664) (lf 2056379) (lf 2056379))) (node (node (lf 46732801122323) (lf 981870486713958428) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 7379535399074901999670) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 1103490770289606676) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 7305631311597431685142) (lf 3227941) (lf 3227941))) (node (node (lf 119859250970770) (lf 125355869110316) (lf 119859250970770) (lf 119859250970770)) (node (lf 96111964126363120197550110) (lf 981886979388653626) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 107598678076773038304280612) (lf 1103492970386636836) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391829) (lf 7969849220534656024624) (lf 3391829) (lf 3391829))) (node (node (lf 11476967587) (lf 868438) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 8412724213885960978504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407076245678) (lf 1103492972534120516) (lf 131407076245678) (lf 131407076245678)) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p36870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefc874c1c107294396161867f037a43941ca50e780d6001408e50e583ca42ea871c7e50e49438624280bca1bf0b0c33f831d21bb07041cc50dba1ae029a354c6a9014d43663e986e0a1af1b8486ac7d30d9d1aa635486d0a1a318b431284870b551cae356872aa19f002420650cd8fc61b7285ac05b006a031c853c06b2143029c844d0890d6d41ee1618065063a0902836c6890cfe02ac067907a9bd3034c0484d799af232142158d7c87271a24342867f21420e4c81682c31bd20a5410282629bd340b48368de8a1470e6c0e85093a1921bca836c67f07560c741c8502d872636246d381f700ba428413286890d0a19fc8368097014206ac8498d69218a374c14a82bf07320e54184839b205941b66d3906d1ba6429c85090cf04fa36fc154807b00ba19fc84380a70d9e1a9438390910612428a853d0a1219e41b46e9827d072618b4318820f218a35a486680c7195e01040e090a6a147428c1c850af8e121aa635486e30239429e03082b90cfe18c4317862d0c4a0e641ca80bd07561214243900b06760f740939024a0db0e4c85086890d0a19fc1658295057e42d21c9d0cf2142099433f8281050e36fc6e9807b05420e4c0d581c3037a34f46b4908700b6032c05386cf0d4a1c1c8368da7211a42441cd830907210e4e86783930302012c866808ea13f429c381506d80ca0b0c0fe906d04810e4e86783931ad234360c790ba8e5301ac0198d0c8727433c85082871ba6424c06590d10586369c02e8393195e1ca41848de9063e055469e8e23213e047436e86a10de6152c0e94729a1a20b0c6d3805d219e42841438dd30196424c1408dbf054201ec33f83910736074437986a10d96421c0534393a19e42841408dbf21a20b0c6d382871ba60a8433f83930e520e421c9d0cf21420a1c6e982811b7e07ec1508309215e0e4a816c2d1205a08ca869c7e30e0543460e290cf21420a1c344867f07320e541a083bea19f070485090cb057219fc8518394a16b42d413150cb8d121a1433f8299053a0afc86550cda1421a24342867f015602b41ca82df01a60a6414e90cb83fe098a864c7e30ec5431e3f286cca18b06f433f82b921870ebc1ca50a1a14237a2860c6f303a542fe33f8395017a0e6c23b90bd83a2029c84486f2a17719fc33e817aa1630e6415c83bea14319fc85890b72142374c1d58395217302ac17350b78cfe06f41d68394a14342846df908304ce36241348cdf009642c433f867d1ad242dc0c0808d015605ea85bc1c1054219fc1ca872987361ca285ac0272167070483747298196424c0e886f90d521ca416b50b1a14236fc84182b91ba6099c6c4826919be02dc85850af80ba08cc38186a10d6e032484990af000a01aa858c04b0446009c83750af80ba047411990ad8dc61f0c38450ab823a01ac854c6dd214f1f8c35b46d98fca1b62852c7f70f95428e1d58de8a14319fc84a509f81c241ba84ec6ad0e15426e3fc87bb8fd61eea84cc70b014e1ab436950978cfe19f48475095857e097a112c225003a08b2849c1ab0cfe19f40d6908f1a7942460fd823287270e4c69e508f81e205fa846c2d12117029c39190898fc61b2a843c67d08fe11ec70990311c39421683e8d88a10719f44bd854112f1420605580ad073141fe03282c320fb07f4120507b877e0e5283cc0670796107a83bc01f20eb00ac1115073808e402a838c54115091fd632a86b58d3e1fd435a87e78fce1a0a837c67f0cfa05fa7fcc64d1ff141b618e8de887270c7c6f44391872602dc1c847418cfe0b1c2ff80b907291ace3598740a09f413c3a1506b840e082431c50698c8a0d1c33a50678c8a0d1c33b50658c8a143c33950638c921a5a823d0470e8541863eb872f8fd61cba82fc2cb073d417606e81f2a0b7198c32283450ce941663318645068619da358c79d0d621d6c1d05057840600b282ac1ff0096089a829c3a106221d563aa87398fee1ce2398c51b20891abe39883a10d5e1d62828c7f5209f1fdc396504d8606408634190210e6119be31e866e8f9f1f3c30c504b8dd61e063ed8780a0931df43c8c7f70f21411e3fb87d4a08b191433950438fb61cc2820c2e505ba02f281fc3690d2d40f615f825aa0770af412e50398c8e162434884cea06f19641bb830ea06b190427784a3097d40ce00d802907f940c624583d308cd00060038001054608d4817c2d3205b1c0c3f18722a057019c20d50298ed2409e3e186e2a04b02d401650238d061e94810c7db0fd9080e10082030c71407e033848b0835407603386730cc2108a80dc0ef096d19e63308678a03300a408c467b8c8a19ea80bc0b703e5405603080d700ed404e2a88696a0230f3422f500f890e4036033843f07961072805c06101b2113403b500980c2121c223841c88bf121422f5007890e111c20d50058d060e7c3f487eb0ead400e1b58696a0031fdc3f34fff8582097a7fec20504b51e8e3f587a284eb09d47fdc6830e3a1f243f7449988b2148a248c491093202f27fcc66d1fef1a7c7fac7d51fe71fdc3fa4ff181ee05e27f7c6330c5216c42d582c504813fb631e86530cdd3fae25784b100593fa631e866f0c220c027f3c2f106e20d3a7f2c205057a092221dc4f308753f8e7f184f509ee2e827f1cb9f09fe2eea7f0cfe1164a13fc5a04fe189ea13dc594466b8c7a19aa21dc4090875) (ReplayFast.packedGroup 6 0x6ac03e82490b9236b46a482b3196e42d46b74cb7816e02c483e424986121b7405b80b100b232dc124859321e2349c2d3907d1af9349e18480b701624212124c0b9016e02c412485ff03fa362265bc07d22ea1b740dc81c1035602e405b8cb70bfe01f48ba80590b2643c42d38def1ab621bc6d94cb79bf635a46df886f855642d236ed09721e6070469386bb1a2e45d468d82ab0372344406381ab00b201ec05386cf0fa61d9c36587e30d6e457c05c80b700b217fc2d385931a5a34e421890ce8d7706e40e09097035602dc02c8cb70d76344469380c7055e43cc36e91a5014e1b3c3e98707016e19fc848823321ee346a36ed09703821aec69382af037234440638cb70c621894117833f00b21a241dd8d1f073a21bc88546bb837201a436e86bb2157031c8878d4c8d7732dc0d586bb055e1c2e02c90e70f361c2c1198011000e42aa36ed0af0db9439e02c86bf0dca439a857c6bb055e32dc0dc81ab016e016406380c1197644bc8cc8ce71a92038c85790908dbb1aec1578cb7035602e405b80590dba1f0c3688709046608e40068593014e17fc8d5c483210d1b7635d8cb70dba46a48d550d5a1aa08e28d5c1b90d3a468e3018d688dbb32dc84b81c10c621894117833f0cfa26a235dccb7038206e40d580590cfa19fc8988d53018e01ac35b86bb0fc61f4c36e86f7023a0484070853d23452c1633e867f06e62c128d4c6f90dc606ac02c867d0cfe047409080e10a72468e0be818103a5333e0d580590cfa19fc08e81d101c2468a65bcccf0372070484b80590d1219fc6888d27018e0abc65b83bb233e0e74885837d10e5442e84b81b91a220704693839d21e606ac05386cb0fc61c8c16b4cb7a12e442c65b803121e6070469382af0372344406381ab00b202dc8d290a6a34f0994173510ba12e43cc0e08d27055e06e468880c70356016405b91a5014e1b2c3f186b7225e442c67151a580f601e468d9199196d43ce33e847b08fe34c48188d2c999f06e40e080b700b219f433f830b2262354c063806b0d6e1ae43f187e50d961b7436290f3013e0a8c1548dc31b5a44dc8cc826304ca333c0138087234706040be50f3838206e46a980c70356016433e90f319f6038c08f84e71bde40c46f9807d234311ec05350f3838206e46a980c7035602e402c912f199e01e4053847b21e637ca8cfcdc30616347a851c1ab015602dc34486850536350485182e6a33b19fc15c90dca33707fc14c476d8ea61db28ccc67f04fa097a8cbc04b050246560ff8222a267031c0608d452266330a8c9c0e3212e345a8c8d163074941ee0fe907aa31f0164060808700da4474363518781b6461a8c6c67f2311462e0329152a313070415c8394a30f06e48378021004e425c3188625218a461c19f425380f6094a8c3c2b7017a4344121514b8c7a452a868c5fb21a1461634486870cfa19fc15b82e7015603440bd9183a0de03ac0d451818d121a1c33e867f0036013c025817d22ff05fc0dc81a8a2fb0dcc1cf517b8d121a1433f9179853a0a6c8bbc2b504c545d633f9160a2e718b430e86850b1545c684b86310c4a055c88b8338a2df1fe43a2c7eb0e8945b602c80c7035a074408e90d90ded45ae0e082c3072945a62758554a2931a1c8a4516780ce121c1e5841aa2cb034414382e6a2c71f643ac5161840a0af413147158e2a005c3cd86aaa2bf1a7469e515d856e09028adc66d22b31a0c3eb87eb0fd14226053908900d9455e00d804122a306a40be5147a2a20df48a351558d12050c0a483b8a2a70adc83e51518cfa19fc8a7cb8b0a822e128a3c67d228e2d328a6cb470a7a2d528a5c64d0cd945262a584df0aaa310a3c9c7eb0f25451e2a08b46a28b17ac30347d98fb61f62369c6d3014d450e84b8d26a2834314865513f8cfa28242a089fe8eff1fac3bf513d8c860bb4181513b8cfe29441b98a62a2730bb418051378cfe098412f8027016e41ba89ac437006e01ba899c1b91a19425e0df9096a25f19f433f912ea26319f433f80310066333c67d912f81d606540be512d85e20df41a85071a0e22a3a895c4890179448615082a31b19366e23f847b1b35445e07590b2a18f190c86351139abe06b469850c785da444a65fc1ab1a9206b484b8d1a8e23095405390c70e211c3e3f1870e8d4b448465f8cc68d43017415380a70d9e1a9438386cb0d421c8c33f9117212144a60fd859b0475449e3e98706a24b047468d51238192031463a512184da09a46b7511f8dee44763e986baa23719f46519031193d446602e910aa22f0c241c8839b05ad366e6cf90311b35445602d80a721ae048a889c301209e0d423a1c7f70e85444605c8398a21f032c0648c80a21b190c18090610cd9438e38890e305a532fe1338cbea21700cc03550b78cfe18c431281bd216e0cec1cc51099b3e166c70551078fca1b12845d08b05a5400630c868320021f2a852c619214a1e82382c705220b1f9438850d5a1aa1c1a881c1ed077d43d602e90f4a2031214879470388fa120470546ad8e061c2c35086ad0d6e1dac86750ff8d9e029a87ec0a70d961b3c35086a50d6e1d9c867d0cf00dd43ee3e98766a1f31c2c3cd876aa1ef07d413150f583f608d2879c67d08c537266e490f18792139c20950ef804e098a876c2bf04c543ae6868d4ca1cb1b8408e50dfa1be0b0c344867f21ca)) (q (ReplayFast.packedGroup 6 0x1b2c36686cf0fc61f943e986b70d461b8438390a319c642468d68d1699c719f433f824902fe03ac070909700b207ec00b803319c60c2c84850a38cfa19fc124817f01d633c488c8d8c9b37101c3168625214535366cd8d4d1b5142d689f82490cfa19fc30190b51bf605fc01491b30b92117e22f8df2a36742d48dc82b51b5942d612490b523660adc86b51b38c0634e485a824921ae0ad434e8cde9b7f19f433f824902fe038484b913f00b201f423e85c91b1a346c185811d0dc61f0c36880a7018e03046a48d0d198d337e0db867d0cfe09240bf80e1212e01646df91b700f646ac37187c30da2029c06380c119bd435e34486870cfa19fc8de50b5a27e092405d90d722ea46cc85a91b4a36702ec05a86030cfa19fc124817f004e090c3168625080e16aa8b6cd1b22da352285ad1b30b9242d42438e0aa1af02ec12490b5036e180c69c80bb227e092433e867f212e05fc01380e104c6435c06380c1199e337c2e48d5f1a1a335a86bc477227e016486b807b014e1b3c3e986e1236e17246cf91bf1a6146de02c8d3d237e369a86bc477017601648db8d8d1a3601f418580a721ae44928e1c1b31a7a34c48e0c5c91a3546fe185811c99bf35a46868cdea37b42ec0bf802101d602f406880db035146ee86486b6a373092433e867f21de36b28dbc2490cfa19fc6db90efa1de05fa58bc459227d2c165828b16a217139c68f502d9a72442c8165121a2420aa46c751b58912121c70951b3890e36ca8d8cc55235f14f461d51ad89ce047a7fcc63d1ff1435686a80a6a3530aa484851a581be468e15a80bc80df016405386cb0fc61adc037800719d9466617180bca32700a42325181814e435c08f4767814e1b2c36787e30fa61adc3b3806d0012102a89ac32f073144ce15c90b4a26319f4233510b854e0ac46c750fd80ca0adc05e4375858a0dd2855c059215543de185870aa1e70a941578d8ea1cb0ad48cc50db890a118a85ac67d090a037c85a84669bf70e4c6fd4d79819211e46bc4cc98192030466450cf819211fc2cc8d78a16b009405e50af84ce420a855c59319d9428e2d885fea1331a7470e46d58daa029a843cd3d08fa34c2842c4e700b2047a83ec5c908b935061558d409afb0c241204d798862016487e47038e06384c23c8e1c9aeb1b2c0534d4d9b360a946d64d458cfa11ec23f8df3206237ba69ccd3905620acc6cb4d399b4e0abc6fd4ceda13208d2667c69d1b7d1f363f587cd0c31330e1b9899e96c30ddc5814b0586ee2c1258bc67d0cfe2c5c1be8b608ec70f2c26583fc80d7016403546dd85c20eea35dd11d0e4d01ae01a806a849f01640354249835602e405b867d0c62189433f9097038206e435d86dd0492093c19f91331b2e35146b78d751b1a44dc1318265004e00ac0be84670302367c03e8763073a2c146c791a923321f0c66186c9010d1d8e6b7913303a245b437c91930f8633b4364912f010e330a127c0b9016e19f48ba8cbb0ec6093a65dc07b00fa44046db424fa2ea092436e81b9038206ac02c824f1b5a35240638ccf014e1b3c65d87d3000a4392667d17505660a946df86031b5132ee36e81b922ea352406381c11b5a09240d580ab016e016433e867f0d961b3c3f187d30d861bcc370811d199e03841cd839d02fa36a40c082e719760994043424f9a72092436e81c10356016412780052262047415590da849f34e412486dd038206ac05c80b70162016433e867f049e05f4013802901c2119c08e86e30f861b443b480a705560ab41218df31bf6164c2d390f11bdd34e60dc8069018e443c69c8d4c849f06e4034824f215607041278d9b0302092436e81b90356016405386cb0d9e32ec3f187d31af21bcc3708269024235f46a64d9b85560a846e1424f830207040d58059049e34e465d80a705560ab43018dfa9977092436e81b90356016436586cf0fc61f4c37986e1023a04840718cbb1afb14f40e94cbb997644bc6734d39a27e06e406391011a72357a127c18122ea44fc0dc81ab00b201fc0608d7904ca093c13580a70d961f8c37990a303fa46041114d798182092436e81c1035602e40588059010e463c36386c5084a1f4c3f286e10d9a048405384e705560ab46f78dfb0b4e10821bac5a70bfd092635d81b9038206ac05c80b700b219f433f82492266365c6a2886f1ade35d46c6913704c60994013802b02fa119c0c08d9f00fa0dd43f286c5010e330c8cc8d8f073a0a9484643758d9a1bd4053837503a135d635d8d6f10de07046cb91330356016403d82ab214d35be0188033198644bc6764cb780b244d2437c67d1b35092605c80b70cfa09243b1c47b090611fc84385ff0b4e118c70542498372070402c82490ec61f8c35b8cb7006a21bc6b78d5290df32dc01a82490ec61f8c35b9175037201644378d491adf031c0354d41856636fa437ccb704921d9c3e986cf227e06e40d5805900d201ec15580a7018e443c6a6886f1a7317248d14cb784921d9c3e986cf061206e40e081ab00b232dc69c8d751a8201ec15580c7014d349e1ce82d684930c2436e80b701620924693907d01720164034867d1b0240c42338d7d07820f342738d79081534e68ba8cb71add349e124886fa2ea0c2436e81b9038206ac05c80b7016219f4120802b08ce357c6f98db700f621ba124d17506121b7489f81b90382) (q (ReplayFast.packedGroup 6 0x335e014801b089a1002394c67f22ed19ce2da90970c62189419f82490e5219f433f81b902fe006c01080272176036c686913f212e187431686250d0a19cc649807703ca348c301900b088e16242d68ccf0452106c8bd8d811c3a335c884826b1479348e6c78d22992709246494673876a053c582824908b2328a2dac5b51be6092464b86890d0e19f433f867321ca0ad4131802702fa06a40a48dd68ce744fc6d685c90c0637ea2dad0970c62189419f869b227e1a24343867d0cfe16d487282b51b3516d684b86310c4a0cfc3018d390d1216d41dc86729b1b03ac016474f80861d3a339cd8d227d16d634d80d70c3a18c43168625029205546d3820f0e9e19cc1a4839b05c216d23a7c6890d0e19f433f91568b6b018489f90970c5a18bc03b900b088e0f7401681b701c2333c2da8d9f1a620c2c3a745b5999e346c2e485b50e9d369e34d81490c3a18b4342804520161624116c6890d0e19f433f8229045a009c14391509b37098c013817d035245540a48d8c9b1f0c2c6ca474f9a2e047437087d30e9e0dfc128896e9b1b106c6ee4d1780b6017468b469b8492180c34d4d7d837602f26b7c02b080535062ca8cf189c227f2664c60321310dd62478374997f0b042ff491980c2011403b48ad8da2029a394cc97029e375a352c0df0d43121c05e469b8d3a32ba2dac30b1b4d148648483771231117e34d834d0a41106e22c8b048493106c456841b049219f433f845f212e05fc014846701761a8222fc41b049219f433f817f004e43b433e867f049205fc00d8027212e117c20d913f0e520e4c38385b51a1a432c84182230d4916d62da913f197e172488947298836425c16386a1a16e425c2da81b5036234422dac41b0d4233242da90df08361a8466485b5049219fc1618399065e0c241ca839b22ea19f486290bb02fe1ca486b818101c212348b682ad0725332620d8249226633222dac6a1049219f433f845f02fe00a423380bb08ee123481685b48d43106c35088ad849219fc1618399063a0e5434490bb115a337e0f283be915b19fc124841b073201a486291708e5319f433f824902fe038401390bb0302106c1618399065e0c241ca839b22ea019402c90c521ae45b4057847700f642fc05387291a211a8620d86310c4a1a8484b8cc910df46348ce83ab06751a8620d82490cfa18c4312867f0d420a7c1ca839907360c2484b90bb02fe42dc19d8181004e03841d58263224245b2350c6a1083644fc43785f1072521be35084770cfa19fc124817f004242ec20d9117058e46d2350c41b0b6a0afc350807b00fa36da350d13f08be106c2da82bf058e1c1c1c98059014e1b2c3f186b7214617243508d9e8b6b19f433f824902fe038401390bb0302425c20d8059072a0e6485b826307360c248b6807b014e1b2c36787e30fa61bcc37081d1023a344222fc41b049218c4312867f05720e541cc83ab212e0cea20dc2490cfa19fc20d817f0052117c20d91430cfa19fc124817f01c2008401390b5199244fc03e85b51b2e45d46d68d4d0b9237ec162886f036a016439480a690df11dc23c83751bdd1ca602c86cf0fa61b846be811c8b6b106c8a181b5216a106c6e1867d0cfe09240bf80eb19f6332488c86b70fc61b2c151807d00b2468220dc41b0cfa092433f919302fd106e89f886f115a45d484b91c310de22b48ba867d0cfe09240bf80eb01c200a401390b51992425c6a085b500b21ca47058d311a0636dc019807b083646ac053441b80ca016436586cf0fc61f4c35b86e100da0474212830908351ca643788ad22ea19f433f824902fe03ac0708029004e42d466490971a8216d402c807d234244fc8ba806500b21b2c36787e30fa61adc37087290b9236cc678912500660c2403684250837090405d841a8e531b2c3f186b700b21ca2456c1b7216a21bc69c8cc9212e43ac4378d39216a337c23d913700fa19f433f824902fe0384664909700b2029c36787d30dc235bc03e88ac9adf016468f91bf1b1d337e6df8cde99c7099416945b590de42d489f85b522ea425c66491c31a82338a69ec39d03a1338e33e867f049205fc0709097080e1c0c89f805919c601f405386cf0fa61b848428d1ba38234f2671c0591b6e34c403d84e723011c1e6e58da90b92374a2dac1b710de34e485a9097199219f433f824902fe0384203870300b216d405386cf0fa61b84848886f216a34e484b85b50cfa19fc124817f01c2332420387030e0e338c89b88ad84ca346a2dac625080e18b42da807d1c3a34c488484e71159346e02c908a99c7372c8cf8d1f221601f488a47079992101c38180590e0e333c66f807b03f64424676486f849219f433f848910de019416290bb02fe02f407591ac90df06dc85a8489049242ec664867d0cfe05fc01080eb236e0b04879805919c636346b7807b10de429a671d0b50912366c84b82492176332433e867f02fe008407591b7058200a48798d1b2366108c67181fb00f611ec85551b7849246d68d680bca36743dc69651ad8d121a1c8d64d1ba1ee346a290c5212001366e24482490d121a1c33e867f217605fc01080eb1b360b1405e91ad81ba034c0d44d9b8912425c0db90b5199243cc6cd82c10e0e43ae6cf8ce3a1ee34c2664c249018e03248758cc88e0f0f2423c807d21e619f433f824902fe038484b8059014e) (ReplayFast.packedGroup 6 0x321606e849e99031de43f6433d894a0f8c25f4335866a18ac19e4c7da1f210323fbc05d19d91fce02e90d48fe3014480c47ef80fa35e23f5c2a3219d1fa627591488d5b017c35647e5854a349a3f1c07d20f91f6e02f91288fa711ec87847cf80f2463a3e4c645203916d60d685b48d4b019c35247c7809e088a3e2c0ad20d901c602c807080db0164036407380b201ca2c0c63f0b0108ce02e823284ab01ec12a440f80be103a206c05f0819021e03c80868817017c205441380be104a208c05f082108de02e82368477017411d423580ba08d211cc05d0471048e02d8122823f016c08f412180b6048208ec05b02390c1632183048607190c18143078c860c1a262c6410989130e32084c28983190426043018c860c0222ec07d08b919b631e866c8ce318f433844bf8c8212fa2c1c63f0b0515f631f857c8aff18fc2bf47c38fb61f3a39ec7db0e791e963ed87a48f3f1fac3f447758fd61dd238dc7eb0e351ba63f586e88f171f4c3c546ff8fa61bfa36dc7d30db51dce3f18d748ebf1f8c3b9475d8ebe1d723a6c75f0e991cde3af87368e431d7c39046f18ebe1bc23cec79f0f391e5e3cf87968f0b1e7c3c247798f3e1de23b8c79f0ee11bbe3cf86ee8f7f1f243df47af8f921eba3bbc7c90eed1dbe3e4876e8f4f1f243d346ab8fee1aaa3dcc7f70f711d4e3a987c68f6f1d4c3db478f8ea61e3a3cdc79b0f891ed63cd87b48e031e6c38047998f861e623c6c7c30f191be63e186f88d471f9435147618fca1d8237ec7e50df91a0e3f986828fdb1fc434147e98fd21a0a3e8c7ef0d051f2e3f686828c331f4430c46ab8f96186200bc6ab002d1a9e35380168d471a8c00b4c7980ba46a263ac06522b931c632191389703198483246798c8a19e258bc067200d162e323858a84830194120424580ca0912121c0650485091e032824689a3192426845298cfa14a220ec067083904b6031812c8b13191c2c445918c8e16422c6c6470b19163e323858e89af192426b44d38c92134a267c649099d135632484d480ef018403b46758c8a19d233bc6450ced0d7e33f835e883f019c20f442180ce108220dc45508350926124911a960b19848224a7d87a6407a521c0452029222e0328fe490df092465747518492329a3a7c24919451ca61248c9e8e3b092464d47078492323a381c24919191b8e1248c888dc3092464246d184923202367c24918f91b361248c788d97092465546c5858e44aa34dc7c90e3919ce06491188b970d9c14a45c7854a032c1ce82d08847019c211445f8f361d4220dc0a70c62189484b886e845b14f453e40a7814e377411680a70c62189484b8339227e1a241db841b1bad029e1168249014e053c6518c9700fa06e485d818d0302343484b8249191e31f48918c7518f20a9402d81b30072117c04386c50fca1b348d0445f8492099413491371919029e11682490d3645d46a680a72286325c6f98d531b86016c0d6814900fa032c67d80e302aa37dc23d8728814f1a2411683bb212e092434380a71946372c6af8d31073a055470b855509be152c5dd40a7845a1a6c8ba8d4d00ca1a241dd845f0e9e05240aa85c700b606cc2e580b7015601dc212847b014e339c6b180e309be1b3a053c6870aaa06cc8ba845f0ce6032c1ce805b00fa19f433f80a702fa060485e46738cfe373c26f854b17760dcc5c040a780b601f4032802701c2090412183090b26047437187c30da21da405380cb088e37222e5c22d0d120eec8ba8d4d08be171c0d9805b0e9e0194343867d0cfe42ec0bf81a901c2033403b84250ce6172c36586cf823e1b8c3e187692016111c6ab8d5b078a102a365c4df1ac519ce0328477017a0b1422387028b9742ec0c0822d0d120eec8ba8d4d08be171c0d9805b00fa172c065839d2179172e3448687217606a4066822d22ea373c2e587072291172e03282c52255171e03e822d22ea353434483bb212e344468f839d0b8e19cc23c908706ea34b22e3d17500be222c69683751a35117e03e90970492323c8878c7d1902016c0d9839d08be31e4071847b014e1b2c36787e30fa61bcc37081d5023a047c18485391609117e1248c8d191e31c4344867d0d0a19fc8978c75053209a489d8a5b1486171c2e5845e8d3708b484b82491a2e1a6c8a18c971be6365c6a98dc3035a052403e80cb054633ec07181551bee3514394c4df23011a6e84b86310c4a0cfc344822d07760924343861d0c5e1a6c6518d9f1b96357c698874f02920c2c1ce8d0302aa134470b8b13097a402c700469b845a425c3188625067e1a241dd8b17160919ce84b8d111a3e06bc065839d014e1b2c3f186f303aa152c69a45b581c60472116c5b500ca19f433f822d037205fc013918722b908b62da822d1be6375c1248c9722ea36b46a9914302aa37dc3018dfb0b924522116c5b522ea019484b86890c621894342822d07720ce48c2913f22a6457414d8673003a44bc068807708a2056a339c5b522ea09246518c8d0c061724657422d999216d434d80d70e9e01940a4815500ee45d484b861d0c5a1a14301900b088e125c2c4822d22be19cc31686250b561ca48a484df1ab6359c6b4859518991ca634e8e228ce719cc6a485c91ad119ce30e86850c5a162466785c91b12389c7118e090a96137c2bc8c3e8b6b19f433f85b5037205fc01387290ce5)))) (q (q (ReplayFast.packedGroup 6 0x4a1e2b285b0a50b02d4054849ea4231a3c908528385461fda356c6ad04694a063198637041d49fe1e18427081549f64a684f512b549ee0fb9279856208d293bc535099d44d61619134a4eb02bc05685fea4e70f342335271854e031487f526fa0d60902936c05b036a1b4a935c3db0c7149a6154823aa4cf081412e52658366048a931c0cd00ed4986930870c8e2f095438b92618ea617e292fc7d10f7e17323cac7bf0f2946a61b091a8a4bb1f5c3d1857ca4b719fc1b08696a4b3178c2375257999e114a90bc60f0c22485a92ac61309761602929c5650b1149463bc87a8a287162c2c480532285493e2f18085249b1f443bb8474a4970fbc1fb802ca4930ddc1d052478a1a44a204ac04d0129487e321921ea48b393c7a6842b1e9d490e07c8304a4831f2c8218300a47f144c33b4dbf9b7e01b291ec65d0abe400275ec26d1d7948ee3308674a473146433b523783e20efa91ac61924671e1425f52318d061d34896522f86061cdc3f0866ea45b08a414d522b8a12133a914c57f244f1e9c399522585d60c0a911c63d0f3d45b68b68682a443178c817521fa04231c290ec7d70e5e31c290dc4590b99486622c85d2a42f130490ac30324271cdc3c352119c020a6a907c7bf0e9148363e887a70af9482e3df85cea413194c90451ff8e6e47fa904c3110cde1acc3f0520785da4132902c1e50771414e32982f106e2414a901d0cf0f95480689984bea3ff1f8433651fd857a081412151fb886e47e62bc89e0a3ef0adc8f851f593de0f944ec42738c861cbc3cf8273060d1fd62ee85ed0fe947ce2ee82510fce1d0c1a7420b8416083431c51f183fa090a8f7cde906d6023a8f6c0db076a0b9a8f5c59b082147a603e847b0ee5479e15781b721fd47960e091e386ba05da8f0c6550d3d477e06d91dd837a02f28edc48f0841476615a825ca3af0ad413d81ff04b53fa63ab87590e5e1f647f451d58ab6160278cc63d22b23fb26f7cdef08151e3e3c786c0862b3c5c78c85971e090c3618686110629474e15c82e6a3a31e743f651cf857e02f28e6c2c30481472e25e8502a393179c04851c781ea05fa8c0c05b2301471613481fb04a5470e029802ca38307e41358252a37f15ac8dec6650c7146e62408595081946de05d80af0486007403b51b5837e03c409651b383820d7415f838ea07b0d7481e51ad8b9e0dbc125835ea357410c3ac51a987020bcc1af51a18a3219ea8cfc5310aa9467625184ed0981466628c85330aa9464e2988696a31f14c4267518d81d605da8c3c3df08e5448603c85df224146163198588a2ef0dbc1dc5171895a133a8b6c6f10311457e3d287bca2bb44cc26251578bca1a5a8aac64522a70dac8a8c5e70d2d101632187d087f70fec00f8404a29301348a1c3cd07f944ee82286270b1544e61758737060144ce3c287eca25f07142aa51298a5a12b426851258bb24062891c77f0f4615f430984bea2430fa4239511b895a135288cc37306a5444e2ee910b8fce1ee42e8510989f619ba87cc3f309ad43ce1758377062143c63e887bf0ba543ae319858b0b12014c1e783fc8e331ee438c50e589e2435426050e38dde1fb286bc3df099d40e61f99038a1ab1e143ef866ea19f1e0426050c18c9a19ba85fc7d70cdd42f62b48567005942ee2568528a16f0b6c8cc50b5838a45a2855c3630d2d07ae8b183a083b707ac0ed80bca147044c268509982060622848c4f1205d421e3f382ed0e860d52842d1590cd5420e1768354a0fb0b04836c1ff04b9406603e807b203140be8ac866ea05b01e480fc1cd030d40763ec866ea033156c2e95015894a148a805c2bf06ba4372803c05d0ed643ec84e90ff001a08d27f2c07d08fa1dca713c01b0445388e1e5844120553876026808e9c2f013c1144e0b80b6139c3e9902902451b0e01c805b018638242da90cd0d8538260c180869c03191c114445f806e032421b806c86ff0a941ce86d308be0dfa6fdc533035137de01b842b1be710346f7d1bb00d937760df80f102ed1bd604386f503a5374e0d9830b0239373e07581b9031a05da6e5c17702f603dc2944dc9809a0242145c28b0d2d370e29a869687af0f5c1ea86389b7f427c11a4db78346023a6d9d0ad023936b61e883fc9b5307dc035909f0465369e03181c301790ec61d886969b3f0aec1734d7d80c635f2302c6050d2d366e1738d978176127a6c7c0db093e18148094d898032023a6c0c049011d35d6068804b1ae935e61c280bc9aeb0a1c0484d698786102a074c0e90259359e02983fc8d8b070c03186c48deb441c37a4d638eee11ba6afc0150815356e198832b0c71355e15185970bf1354e88f81d29a9b00c41274d4985da0d3a6a2c7d10eee11ca3b1c0510ec534e6243902a9a6b0c043978757073d34c608f90270d4d0a46243849e834b069434b428f85220a3c34b4d2d81a6069c0474d2787960ff2691c02b07fd347e32286969a370a8c2cb8d17a05e08d2688c4e7024534363b990c09a07008c1114cfb8e560b5a676c5930845339e025808e999f121c2114cc98082023a657c2c7052f123c05e4293852e1a4c1494caba0461602653c04b1947034c0474c9f810e1b1c64dd11d049d325e1e58400991f1a0c3ae83a0834306840d1869687a30f441e78638991b1ce43964c898542099c0fc90e304a91bfe10d86ff0e25) (ReplayFast.packedGroup 6 0x153272ac54f0d2d392e0d680cb230138d6111858e9c5b1924322851c86b301e403d80b30162018401080231b1238b41ac825b06d605da6c4c0a9003247ba415c3092365206e3bf84be8fff20ac3ff81031035338e97180568e271d643ec914a8e0318a482246db874a15343ce875a8daf1d4434b467399261a5a146c701043902360da84e7023d015e02b808d084a3bb202bce3100c6015c03080f902b9015e04686d71c62019c146871300ae3e0421c8f8280af1c4c36d8e310dae338c06480f9084a019c03280571c6a362421c8f630ce63f4a6c4c0c900ce019402b8f611fa219ce15186731b121ada71ac025003238be73a90109b1306d48f44ce380ce018c78a84391e2d326e13680868e27054c04646db811a1b5c03384251dda3f121f0c3e709de3f0a146c6db051a0f8236dc4251dda109403392af1f890f8603380610e5203e421280b50152009400c81531f8a127c6c783fd07fe154426886330b160a14681428d884a019c9678e0f051710dc6fe408d8dae38c403386db1e52023479383e10e260a340548019011e019c6ac80610e52109405a828b0a66127a389c0a9003202421f0c06700c63bfc07180651e4600cc2128057004a0064754807901821c4c64d86c7010e09946818f1f00d607dc35c86a30db20f840848f3109720ff264dc0671d5203040198c9a8e27019c75480c100c63bfc0328f23006606043898f2d03664af2389c021016205dc1a580b30152019c1d591e51e4a469c03280671e4607ec15480c104a6326c389408d9c62019c03186db1dfe038c0328f230dae02c4010867305461adc38790cd1ba63cb46c48181011a3aa48f281771e4a0d2c8e2408d9c621b5c36d80671b1206040328f230ce61afc39582a3019202a400c8ce30119362603380631dfe038c0328f230ce61ae436c8033084a042425c92cb07c63cc236dc1b1084a02d4054849f0db61b5c71880c70066326c37b4d038032340a36dc5490dae38c406380b3016202a4033802103a607540c0818307361b6c0bb8d8906c60d5c76a839d05ce3b226c4c0b1030200840338e310dae1b6c0bc852b030610946c492af1db610dc76f4d8980ce334c96f46db8302362236bc06700c21ca47188063193a397c72180e31c6a1b5c73b86db1c9606b408f90d90dee4b842a78e55018638ba72ac54f0a92018403380631c8606b464e872903a6060c717d1511c5d394603d81fb0d451b6e03380610dae054c73b46d780c2019c212802500321b5c25c84bd07fa39ba36bc06100ce018c27580f90162008477c86d71c5e05e40c781588daf00e4030806700c6390c07180651ca202cc058802102f205fc0c081090dae1b6c86686c71ba6047c7338097035a0d740438e4b1caa099413491ed1cb13be62759129113539d689483fc9c6b4b840308067193a1ca471880f9084a02d401280191c6a153c28683fd22a239bc717846108d639d277ac62909a138d671a806100c6056271ac06100ce018c721855309be39da719c6030b5d38c677a928500ce018471892c91cbd38c677a8e3500ce0184718814d1c6538c69428ef51c6238d2720c0b1004241ba71bc06300c239042148e469c6338dc03084291c6138de030814d1c6d38c60a68e309aa7354c1274ef59dea10dc77c92b72572019c77e52b7a50a019c95b4ef59df24a1471a80671f26053477a52db8bca494a77cc43108564a1471a8067256e053477c52d980c601840d881b51c710ec63ae839e851702cc05483b105160b9a966c18f011d4ae60a68e34a50b38d421292c525c13bee1b281789ddf1cdc1834eed8aa64a1271aceed084a0094010801925c214cc29883fd1dde046471a4ef78ca219ba777c0210032046403380611dde38cc21a8ef49ddf10bc2138e309c6b019c0308e351df610ac77b4eed80c64b6495c92e11dda10bc96d92cd1ddd4b6e9718eeda5724b84033806325b64b3477652dba5724b8496d92e6a5d319b48308302a5cf019c9668efaa5cb0324151877323021adc002824ea5734ae496c52e389ce20c296dc4df10614b66033806125b24b6c970c42525094b6e96692daa5bf01843948696a5bb10b42198e6ea5b7019c0308e331c6a10b471b52d99cbe39842168e62a573019c95c4fc5a5b23f0c21c8fc4a5b310d421b8fd6a5af3f2c70684351bf93f2e2158431085e3f2a96ac1fb0fed43d615490f49ce739e42138e72a2a302a400c91ef22a237a2969d12704694b468ff9224a59f009400c86490c8e1002966c1450aa942be85787028837106c3a752cb804a00641fe52c99cc610a472e52c78c220c0a962c025003214341fe52c38ab617642bf52c18aca162a3b8c7710fbd4afe7f286b6a57b0abc87b45b38e5e0c1a2d7c5b30c4e16ba95cd2b908724aee2178fa0a5733e7c2188fa8a56f4adc21b842b1f414ade7c984311f3136260548d88a56b14a40bc52b3a19a0472958c64722ad4abe01280190bca0ffa956c0b5004a1182955c7d70e5e0c02954c2170bc2160a6f9c015000e37ca953c5e50b111d863b086b8a54b0d9c17083bea547198c1a18674a54317a434b529f894612fa69ac2eb1a6937de1e18df6a53b489c180529b8d760b4a94cc36f067d048e11d90ad02454a5e1cf92958eba1ff2949c6970a6a0ff2948c36107754a3e2978696a51b484c89e528b8bd21642944c06700ca)) (q (ReplayFast.packedGroup 6 0x4dce1bb8b32a6e313c44a5536f8c8e42aa916c019004648b29b6c55b0bb24dae811857ea6d30bac955525f8ab6176492f5367a5ce21929b2c5bb14294d8e62a84f518754d862d9866ea6bf1924855c67f21554d7605c83969b1b133c26883cd1b194d6e29e8c36a2bf457c8a95357879a4d5a80ec7470c9a40729acc3671a3d4d5e28984cea6ab18f431f8af8a6a713fc27b8c4283d70dc40f5489980ae226244bc1cd112b0ddc0f5486990d2225c95b80571129225e02b889690d318f43218868a3db19448f65351804e00a413180bb08cd4cfe05b80b9267d4d3e15f90e8a69b036403b534b85d60c129a4d1910cdd4d1e27a8c10a68b13c461f534389da312a903c6170601418632c83770d3d075e0eb80bca09f413c6a450478c86481a794c3732296411c6a44795a27a41848a5460b9e52182430585d30f2a148a794c7e721e21e44794534187b60f342c4420d841a07fc2c5533f84c600ac233533d89e213f45fa533b89e2310a99cd0510d3d4cde1ef8588a66b06fc0788178a66719bc998c7d70e5e1dfc957532fa4261302996c6af2449433e87890cf0f954cae278894ea6530dbc34f532789e22b92867c613219d442632192b70f3e43c44b287d70c1a4422992c79f0f961f5c82192c70cd94c8e2b2931ca6431504621531f839a062a976d2ed098144ce89984c2a63b19842d5531b8a763e1629e8c0c9eff3e1434e8f7ea63313d427f8bde8b6716cc3eb5317839a25aa8d5c103235541262529015209212fa98ac54118814c4e0298228a357073491291ab07494c461d291630cd9439625190e4a61f17645e7530d803e08a2985c61b0d2d4c2627d84c481d303a40af5307a106413c63845d58abe17b42ea50e58206194487253058a7a312a981c7870e6e4892980c53d189d4bfe326865715cd07ae0f58feca5fb08842c74d0b99f21a7468552fb8c7a190456e52f9837202f297bc7cb2086489297ac79f0fae452a979c4ed189d431e1b990c6a5e31f5c33552ef82061314976d213060d4bae56b8adb25cf18fc95b52e3839a0612970cc1109e62f9296fc4f909da2b1a96cc2c10c0d4b3e22285aea59703ac08c4bf789f213ec2768bf6a59306e40f952c584ae05cc05e516fa2de1a7a95cc36f07754ade2ec9282a55f1304942c61706054a0e2ad90f0a4f31904081916ca4e319348175269a2b219c2931c651205d497657c85d915f948ae0e68f26a4230d246ef51ef894648f28f6c4f5205d47ae0e68e588deb030c37a489f8b6e227a64dc0cb1935479e3459210a3bf01e493851d580ba479a7e5c0c703a5382e0da8e0a9db7176476d4e5180ba39427e2cfcb1f89472606991c8a333079c8cc51d1890247aa8e2c2b923bd382601c8e088fcb032c3f247e388fa1f8a3edc2ad0fb51f4e02f87d28f9f00c43e751a78a6248aa8a9c5d923a944d60e19134a2a3034c8f74db7819e36da2dac05b0b691f1606887c4a0df19f433f817d005205ec05c84670382029a81dc04124c534b60248d2c9ffb0af47fe4f83811e01347c1428385063e047e88090a033118c23084ad079a13527e8c01d003e097405d84608e3f166c35647198f82179c38c871e9e53184c291471f8bae01f403c807b1e521794462821704ee1c7c3bc84709f8701ec8414f83803e012488d84649f0302b4057825d0056118238cc5e50bae01e403d8839102e1c6441c8217102d3d8e2af90f09e6312b4796c11309a93ca62f388509e4f1a0c37881869e4b085c13b4f2383fa090277bc7d110cf1ddc238471984ee1c6480c486385e60cda42dc5230956217a3e0c6910bae01f403c85e510ce219480c87c10ef21e5c23983e510b63c8c4318ef710c214e442f4ef78d22175c43385e510ca40643e0877900fa01e423983e510b60fa442e83df0f7a1f6425684cf09d6143c4358ef710bd3c8e03e83df07d2217428484cf094212b429188609e3f0adc1234def804e006c11447678ece000c0078dee9e2b07f41224f138c6a16c277fc0c90d593bf6854806c881f0f0c20740e981d205826f9c0d30125171e13385c68d5b37cc3564ef983f649a2776c04f02313b6e1f491d49d9314c42684ea38cca15942d54cc995962f940818934993f00c464f40cd819a3322724c8f307d223ba723ca9107d229ca722c1ff044d38fe31c83d11c7b15b40164e3b840a40ea64fc0c1193d38e646688e1042e233a71bc5e705cd38c62999152866716bc2d58333025938ae7158baf09e22f52715c4ed09ea2eda6c4c2b70485340e00f902a9153177c2be489f8c9e156492e866c913722a444f84f5113522a627d84f11151338e175900086b3166c93c405786b2338c02b80631a0610bc2188f1a9a07018c0308e45085a391a1acc35925c1326e0c18c9a86b3338c02b8e31084a0d6421584311a0636242a7806300c21b3c34b92af1e25362603192cf1a51340e21885531a0606c40318f009a0710c42a980631a063c026a9c6b7049d340e21584251a0602a4031801923de4b147514d03818e00cc2a481831aa50d66031806119c61b3c02b8c7b1c6e39546c483591c56018c0308ce30aa64b6471c85491c6200e406181831c8e340c13286f49a070184671806300ca38f402b859908fe340c71d81f71cea1fdc71f82b10c06392271bc425255e38da754c4a5097d39d60fb92829cdf427411a4e59a3a2) (q (ReplayFast.packedGroup 6 0xad496c4e2b842e2eee2f180851ff609da57cc64114622bdc2f183e915b302146a24ab587b60f3471a4aa19462178c0428f26927b040c9bb43a386c619fc1d188fd8a4a347a448c5db10d3073464743a391220d8c0b68869274223f456d8c33128a2ed4326893d12b619bc2ef87e1185a0e8c32392c5184d24f68858c1491fb05b44488aa111fa251c2ed864d12b624f427b84f5125e125c49f4aa182da22441b1886927424dfc22a8aa10c862ad45db85db0d060e8c61492c50c36187c3238c2f24be17ac2f685ab18612ad6321937f08aa2ad42ed879f0fae2b64962861b0c3e191c5d8925f0bd617b42d58bb295b319343378e2b17552ad6321836308aa2ad4962862306be0dbc2ed87ed200a1de4165829900fe11c255ac6430bb61a0c4f683a38e6e1d741b181cd07460e9417482cb255e0c02550cab525f6176c3418aa115aa4b1430d861f0c8e2b5c92f85eb0bda16ac56c4aa18eba07341d182f324922a823d5c7a90f561cdc3c292f306092bbe165829495771cdc2ed8682912321a40b693a5157622444b5895d258a191c9959308912305b41b186412746115457792c50c8e05cc4cd8103112231bc1f48f6295df31ac578810326764dda55dd3a506c605b443493a108aa2aec46a864106c62bbc29592c50c46191c1af85db06de1fb43e887790f4e2be44b283e9271d2be632086830eba4e4485a83a095df19044af864d0bb64dc48174abb86c605b443493a115de2aec962864702e648b44c54abb95de4e941b1816d10d24e8455d8bd502064ddc7158bba95df0d8c4348aef258a191c0b98af9245b176c93c807f053248b49314891a6ee13c427e8485092e127444880bc95f3190422a8af90bb649c497bc4f109fa125c5635263890a42da577d3a506c605b443493a10c82115457793ad0206498c2ed86830fa21cdc3df8303060e185410885cd258217b4634526382061904326933309e2498c5a085db25ed498e320836305e60d7c1b785db24f2498c80253ad8c822bcc32685db205e4eae2788ae0a74b0d8c0b68869274215249d28aeea75314f44a753a782064dea9d2c6470a4a42aa9d1c0ad01760b6c2308299003e023a9d0c2e1273f0a549cecca705314e6e29e8950a733176c9cbc64d12b54cb61bb932c87471bc43ae81cd06c60d7c1b7901f0746498e03f82cb05312bbe320886902da11549318aef18c6257457885df07d24e4e081938b8fda4084181878525e7185c2614aef8c820d8c2ed8aef27163192577c5db15de4dc49c84aef8bb619041b18aef0d06040c39b830704220a6c03f927895df190457785d92715498e320886902da0d8c9c9926318de2bf44b585df02060fa43f6878525e61312931c4fb24c64c264b185df2721498e320926315822f5c08185df07d21fb43c29308a4c713ec3209263272b4e3457b53938c8221a40b6836308aa4e4c2ed9395271625929cac5db0c820d8c9ca938b17b14e562ed864106c62be434181030de24b8a57cc64115f249749c5c7ed0fa20fa43bc87a708e64e2c8a9539389f6176c9c85263a4c60b2c9579342a64f193499353918c8249c29c7cedb08e64e2e108930580fe0a6a957c2110529442658284eb255d21a64348259260a442413d858b270f0f6c89953858e720c3a9bdc4fb26ef19349995263820613ec90b9262a687040c90b9360a64f073433787df0f3a1532982d305005244ca982c5650b16162411092eb879a409423052c58a5642aa931c4fb039a4d224a6c4f11299480e1a083b6a267121423051098c0e121465f4f638bbe30463f6877908dd2b9694284c290d32b94125937f02da0d8c33f845510d230449738c150bbe44247b1910b89ee13d45f48497184d442632b895b1ec730cc68f852b199314f46134c118c8630b46088f630cae176c615868321e2442c39b85570c2a17ac98e8c2f12b60c0c27b84f51992125c611495b8c8640ba434cae50c86092c0b683630cfe11544348d1f0a56256c2758b0522124b9c1f485df22662574276894ea26713ac32181032266411434186630e6e48945a35109a2123d8c62484ed18c53d8e2ed8f62a21331842768c4692b7190c125895b25ce44249c7894ea213190c901495b92b6433e624853d18c5256e12590cf12b614f44a650cf8c86040c2ed90ce90d32b94321824b02da115443492e72212498c4b58c4f02060fa42ef9133894644ca931d37b09e213f424b8bf4a2134b9c32191092407040c1f485df22b94426321896b129e19449c5486995ca092c0b68455221214ac90184eb0aaa0374242849710d24b12901d3050c86480c0818965129a176c93152038c864bac62585db0946480a884d3050c86092c884937b26863192982cc6f189243944b1510984964424081930525d7190c975510992b6176c88452eba42e176c8174ae584960d8c33f845525d62b9468f852b27092bd61f4929e95cb115412592eb26fe4ddc9c3852b2156186c30f864115ea2bdc5729327271f128c1f485df24012bd632085db256e442c2f585ed0b562bd29c6c64d2717177c81753898cfe0bcc8df538788aa092c97593859336190495b938395de14f457153818bb649a29bfc3d3091611829bec4f518454dee27d84f118864adc61f5305a60a4c069808c6aa60b190c95b930518c94de62ed879ea6ef2be49738afca6eb26644cd85ed23c1) (ReplayFast.packedGroup 6 0x48cc40184ad0a5a4e2c47d863d0bb61f2c3d2852d095a24049cb84eb099e39641ef84f522a6085c47849018bb649f49cb48fba466200c22a8083095a14b42ed938b11f628bc31e87cb0f4a297c26783df1202454a52fc63d09d649c2517c63d14be288e3f680850dde1de495b48fb8bb618f4041852d0f961fb43d286ef0ef2288c51788fb1cb314b425684cf07be454c6c6c21712f928be97180f9145b121480c4a23895a14b422a8a2326d22a42511c4ad0a5a4b8c07c84d111f713ac9cb4803a46628bc511816d08aa23ec401890291f718f49c74803810605b4401863d095a14b4324848508c200ac00f93891b1a13ac47d4a23a466020c256852d145e18f422a938b0fda1bbc3bc8a2d1446073497180f909a213ac72c4a23a6d2288a9c5c48508c200ac012801f0a1a3632516ca2d26d3021495bc4730312497e1ef80f909a949062f39214a467179c916c083242b14b49af51c18bb6190c3cf8757039a14f4625925f0d3a0e82885c51109a144260658e74a17f03e489450b58cca38fa84dc0f909d6134269ac1cd24912be629684ad00a6013c26a4ab58bca2ad254cc643227129a61bb900492e717b42e6909b23c1259e322867f05e6198c31c494d8c861e7a4a1c3771a6925062558c16924f17843cf47a9a4661ea2487c4a31879240610b897291fb07940d448f5945a14ec51547ab8e6e1eaa479c5df07d23922477c2eb0f9a42fa433c3e92245213e2a08c3e8f57184418045f3839a4cb21ecc5df0f3d020e04190da8747186c30f85aa8107020c1d185e70bae11540b683d90be6251453c8085124d17ce1ec83a302da020c2f985e51282190c22a925f0f5617b44a147ab8bca25042f388ef042e190c2eb84550f96497c82185eb2722259c487477b8c8649022f9c3d901060e8c32185d708aa3fec2f3897687b3263c041c3a30bca179c2eb845502da020c1ec8963120a23f447b43d98bca179c2eb85f315f20f640818a988be7190485a408388aa020c9d085f28e2b485426245f3874617942f3816d0be6240404186410bae11543e887cb0f7e410c2e689610e2a25943308675068a24441758e3906011c5622a894c8be7020c43383a289531ed43b544a782061eac8a9408381060e8c2eb845522150856320938a81070e8c2f3816d1202020c2f285d711e619043e590430fda1e14081821522122a6a10ac10314ee193453440838bca1c642f385d708aa4da4041922d11e9020e1f485e70bae0d2c22a81030ef6020c1f4864124be1f4495b87ed0be617b43d38785109e3b6c26182152382129c2548714a70f0bcc8d483810cc60d0c71d8336a6d319042f285e70bae4e3c54b5347803a31d2916c5cd0f7a1e949164901a68e0e8c0b68455274217944808867810a219a7e8c6650cfe46a42938fd104164e2401648678bae11544339368a68f4d1c1d153698c821f424b3c66526fe259a9a3c5e712d94cbe27784a3265d4d16175865d0d5528be2ec85dd145d308e9a38c22a657199419d5303a606467282fd05f0c0d4806251932f24493bde27884fd17dd392632092009a8b4da47f648fb8f961f647f6816d11f52b6e18383030c2e184426185790cd929de08193a7268a4dda53ac4eb205d23a6165860691b311cc928858087b302146a243a382da0f6446c83a307b223a453c808515b611542f189278c863bda474c3a326120f641d1845511d2249c32184550bb61f443df85cd1ff64dfc22a8a7514f629dc92f86610bd6259e9c385aa924f176c5138ad7010a18fc77b48e98bb625dc31e8ffa8dff035c17343d982da0e8c37f88e907b223dc493930912c5249e2f188fd842e0fa447e896b0c821fb43e587850f4a16043098559097e259c2758b0491fb19043f687cb0f0a1e942c08613265612fa1ecc3a326120e8c0b686ff08aa4e8c33f84551c920f641b093a111fa25921ecc6410bb61f443df879f0ff24dfc22a93a1124e25942e68645090a2584230866107b20f6c9c485ab12224eb62f590609c93176c32084551c9230429d1c16d129a4e8a9d2c21727230bac180494d8bb64e844a69390a74705b4479864d27461f5c33784f111e14e8e3d1922c91d323a4984890508aa24049d0c3e90bb619043f687cb256e1de43d2847304d63b6a37fc3a326120e8c37f93a11ec6040c32084551ff62a626a2c64107d23512935c3d924d52a667b1864115320fa43f687850986128c5414eef9dde1a0a9d0c45526122be237fc3a326121bfa9c7c7d10f7e1732723c21125811bfe37f83a31c8d1dee239877b0de24262723ce47271e176c0429278a71f040c32085db0fa21efc3f687850d061cdc22a910b153617348848a969c8f176c723864124c71fb43bc845524c54cce27884fb187d391e32685db0206391c534c6410fda1e14341873712b60c0c27e86170986125c1f48a689c8f176c32087ed0f0a1a0c39b8103274e0c0c72392f28dff0e8c37f9309a2662ad6015801f156917362af85ed0b994b660428472a217190488552c58c0e0adc957c0df05cd1bfe1d18455258a176c1a592af07d219043f687cb24be1de43d282ad08e63b6c042808303f21bfc8e052af8c82115495752c58bb6190495b92af8fda28bc3bc9263810a11c289cd1390d0548b671c8edaa2170fa460850b595323fee0428ef69ec7177c2f18a989e4f07c42aa4e3584ba))))) (q (q (q (ReplayFast.packedGroup 6 0x12849dc8e48984b0bac82645cd8b9a443461293c309f6190c8869270a78b07fc8ec53c3a55a4434612939709ea3032612d2ad1832190c9e08c348b9b173429d8c24a783194484853bf8c861fb43cb93b0984b190c9d487ed0f2e4ec4612533b8bca4b028d6c7f50bda157c8d64c25a7524cec9cb45cd8a764ab49d986430fda1f9c3e587970f72410c9568c2708b2173461285e525820844903849888df129422c84f907c612fc23787770f054ed632993b4a77b0f7c9ddc5e50b214ee61ef92daa76f178c2ed8a3ea76b43547544e478bca391a9d9c5e30bb629e2518c5db0bc628c29d8c4a509314ebe00e802b07f946f63238565237944362ed910ca753176c2f18a92a6334c644f853958bb6309a98cc5bb13b1296e29d8a5a9def0bac329830e98d32ebc27f8b9c988b30146358c4518d210242f68fd897ef3bdc5fb931927294e86993835e9def4ea477b93a0a753303c61484f717c54e8e81585aea74330142778c44a72b305c2798beaa71b13d4563538b95da13d456f53698a7a14ec56f4af195d21264578535f8c7a49a29abc16900594c9e17c82fb00594c861578da8a09b190c82653118fce1e4424c5309879a118292cc6470cfe0be42b486389903320492c489f8a6a227a971d39709fe2fb2963c55f0bda46b48f052b78bb6178c54e52ad8a6a455e1b286470cfe455a94bc5350226144426b510d8bc62a32871c53d1771435e1748300a17f179468f4f838b764bd2626c5b10b5a123c8154c11a0c20ddc94b4bd984224432101c2030445227e289889e9583194c4ad4aa18eae0e920c5c1cd21c6062a54bc5650b1929961368306816b02d486d4a5f8bbe2f5a51ec0f909d616cc3384a2fa642315244fc11309ad02d6041852d016a12b49c540b5810602d444f8a238a2624161a3867a913f020c324852d016a22fc0b6880308aa227c5118ac1120a2bc457b81cd0c7e2a82511c6430a5a12b47b192ad2752190c3e590430f4a28bc29684ad17ae288c5318217060a18542c0851321ad28be32187ed0dde4b8c511c0f90a2644a205ac0830a5a12b40b688030c92115405a925b0bae179c2f28a2f120a28c49aa8a22945f190c29684ad0c92496c2f385d702da1154517896b14462a72517c6430a5a12b4324925b0bae115451784eb099e0f7c6084a2f8c861924296925b0bae49c205ac08302da200c05a8afd158224145788a5f15ee177c31e87ed272a1bbc27590bf25c522fe2f390aa913f17945ec40b58c86200c041816d14ca28bc2f380b518de25ac5ee8c6b0bbe1fb437792e301f244a427591ea816b0d8c29684ad02e605d40b686490cfe227c45f84eb09ea44a42678051079a118405a80bb015e40947c1825905360a6454b82030596253c5e08c49189a192c2db8960917f22fc4b1864d0bbe256a45fc89f0c864c9c9c68bd6913f14b425686490cfe318c45f864d0bbe28f490a895b07be2d54275889f05e644a46338051216928be041880302da14b42568a650c8611547b192ad256e25ac5ee8a2f15394ade22a8083100612b4296816d0c8629947b192ad256e13ac27a912901f2253c87192e30312021453150e38c86438a95bc083100629947b19396a55b25745118a9297eb13d427f8bf4a4fb178491948039006436a931c53b26b5200e04184ad0a5a200c9ab9132a4bf0adc303525d8a762bca919c217153148b6332856d0c7148ae10b8984a137150429d8c449007200c86d50859c760d7a7fdc63d205d3f462de89c69c7f085c4bd4a978cfe009c17c8e3f06be19941cb4a758c7a421251ec63d0f96410c26784d509d603e4963895a92c3073498848038106192422a84ad0a5a05b4401925b0bae179c2f28961147a4d544838a23146528f64b08083095a14b4401864924b617942f385d702da11543218a7511f2259410b855b0f964b9c51e824b05d646a448b4a7592c2020c29688030c92496c2f389850106200c296864924b6175c3219262947b410c3d2830524be16024b0c16d12c2233c4b08803010614b4324925b0bce25b422a8083095a14b4324925b0bae18f451149619006020c324852d24b6179c0b68a3d119a1924296925b0bce4ab40ba84ad02da175c2f289610ab6193431e82170f961e942c083df14ea133a4b0c64d0c7a14b4256864908aa1f2c3e890430f7e17344b08fd12136244251ec803010618f4324852d24b64ab42f385d7095a05d422a9215147a3f447fd896e947b192492d85d7242a18f43e887bf0b9a1a0c37887770bca179c54b92e7049646a47fd8a3ca42b18f43e590430c9a426e912909b205d2a5e9b48a96a38314b425684cf225239661e6805107fd236607c92249007020c29688d910052f668558a678bca4c22532c5e52612179490a4a5f8bca4c242f2922c91b3179498485e526bd200e53385d9010605b491984ad0a5a200c52f864311b223e410b87cb0f4a454c1ef83e5099e144449d48d9810612b4296816d14ce156c2ec92331006297c22a8bd914ca021410b88d907be0f94267851117512f6604184ad0a5a05b49c58a670ab61764919880314be11548e08a95042e021446c83df07ca133c2888c0494cf020c0b69233095a14b44018a5f0c862a6c2ee8bd912ca4e2c5178c6494bf4d5492e8a33120e2b0c9c58af3145f0214915490194ce13dc53f48fb89ee30fa401c08302da) (ReplayFast.packedGroup 6 0x330c4d05405895a4f4aa01c26504bd50065db837316f94ffe05680ab07294ff6558825115f94fbe4c285bb13014f3617a93ee8167019405993cc8e831d0434b5293a5264fee0268de8a7f30c9c18d8638a7ef049c0ac5293a5264fd62429308a7df0bdc0165293a5260a1c044836b0bca191c9f7931aa7e74fcc50089db0b7627f29f9c5410a7a280a413c37706fa26d202bc057104d4fc61628242a7df4f2c30387418e82029a98dc49f0912181a56ac64d15a92aee55d8c70a5cb01749724b2196d20df45904c0fa636303a9f6c3fd0ace162a949c04d25252e665cd85ed17314fae25f8ea9094630d2237c5db08dd4a4e1b585e50c8e162c316856725254fa60ac81bf024e05fa96fd2df15a213cc56253e793524f9629d89aaa7c714d47f5802d021e13429f0c5bb13194f7e0948158a2df398464f8ed0a10f0dcc8b7835298d3190c8434b6186e62d825d4cc6917522edc27c8bd498d331a427e84fb17414f7627e8b6ca7b70dcc1a74c0f981e150460c4b5d8a7a27de29d89f68ecf017c3b34b1396ba0df45894b0f86ee0dcc58753d996ea15045bb47fb8e7a1fea077c5331a3d03b607680ef0c714f5e29a84d102a606a29eac1e300ed075e0f181d6a7a714bc294504f98e20dcc82753d185da0bac58353cfa43a452a828d05120c14f3603180b1072a0cd255bcab90a822ada848c63d21214f2e2998696a793070c9e3c51d02b135e61b58165033a02f415d829887070e0c6bc53c38032009403080670806114a99ec4f715052f8699e8be909ee30525d5cb9d09ee2eaa261c4c309fa13c45f644c3981a13dc5f042ff85fe130a9e0c0ad01560e5a9dfc62921454ee624a849d01794ec625189f6a7170ae41cb4bb9894a128c5dc531d8a32411294ac5191609419e9098ea89ec71fec8304af7a52a1a7a4a0c51920cd227e3fc869e909f1e1494f4799894a25022e6c89f0b9a1e640b6884f18a11e6644f87990b9a4c746378af709ea312257bc5cd113e4c7462485cd0f32227c98e8c6f0ca22bdc7b1895aa63b05b49c5816d263a227c2e691ed0a7630da9c5c5dd04594dce29e8a80a3db18f48f6536da0820efa9b1c5bd15654b8e2558978913f05b444f8a030a8227e271ec56b1c792a1e2ec863f042e1f2c82187a5150d227e29d889ea4df17849b651538bb218fc938489f82da25ec9b982170bc2227c0b6931d0c7e1f2c3d2939709ea4d8c971926f22a5227e98e864d26e605b49c3889f151a17644ad489f913e4e1e27a84fb1819227e2f0889e94df13d427d8a6ea6e74c7431f879902da28ac9c585e124e14a7694e9152a6db18fc10b87cb235f1e948218307060203e430a91af09a94c7629d879902da4ab629e8c3ca4df0f7c94b524985d619643e152338bc2176454e50858b6e283a477c65311dd2a1e8a984bd060d227e31f902e8c33197c17586188f331e6444f85cd14191e6644f8a8702da28ba2a3c8ad0f32151a574c2f3210a218a543c16d113e0d9491982f30cc6176431f87e70fa23fcc3dc87a7258e2a1c2a08a7f15c2085c76d9153181e0f948328bee950f2ba45438c53042e3b6c58291531832143c9245233913e05b49198a870a8229fa919c89f0bb205b492e821724662a642a08b40a4671764919525d95d21504570523395d248cc5a4525986ee2d22924c3e517f148f629d8c58a4170d1c902489f82da1734931853b113d47be29e8bc0913f17340b6822d0c7e455c3e887a70a7a4da461d82171db6454c60683df113d46be1ef8580845b14ec1165051a0a24e42871c53b21c545de3e8855b24150a5e0338296a2af176c7b1506987ae108a7fbc63f26d92cfe32090231db52bc6162926e8be3162402982228b9b0d942f8852f0cfe42fc2e64ad59fee19ba538c0b9093d1e4631e92708be317c43c88ae90f2217c43cbc53d15bd1e4629d92ad0be22b5432084a515e117c60b685f10f2e1734538879106ca19fc95191b5217e06640c991568f234ab42e68a710be20d9459f931b0c86176c3f387912762190c2ed87e70f723fcc29e90690c564b1c61c51578a360d1c0ad510d8a36241259fc5e50cc24b6c59f92c094e317341b2867f14e214bc85f4bc9a4961622538c5cd255a17945388661160a4b6c960851b167f014c8759259044529c62e6910d0be24ab482d85db0c861e7c3fc853b14e22cfc1759157179247bc5dc5157a0c214f42f68c38967f14f459f50758b16162460ec05320ea0ff2538ca71183a2eb49b987f4a21b17c43cbc53b235d0b3e16782cd115917c62e692ad06ca19fc0b681650be24e1c9d48a2f0f2e190c3cf87f9277e2d2432c8347217e44340c991770d3d44362f285eb0bda181c62982dd0aca1a9498e47978c861fb43cb910c8be305b432185cd255a4ea43f68797145e443482d86430d061cdc3cf87f90eae1cec9df8a87116a2f145a482eb06ee41849c89249206e1fd480285f103624422886cc19093212ac60745cd8b9a14bc8ab4b4f87c640d22e6d2ad0b9a4bec5188b4f15da4ab456993c115bd2d3e2e6925d0b9a4ab497d853b169d31761ef92a6969f4ab456a8a3127822b82578ca310fda1e5c57845cd8b9a4adc84d8c57255a30845a784ed18792d3e5478c5f0c860d948868b4f121e31728d6c2c50481317617586431c9248f41ef92db18b944363f387b90cfe0bcc8d68c5d237a)) (q (ReplayFast.packedGroup 6 0x2932545c67f06ca4f2a536c113248d297607c924694b329ec1f18a6c9443099c1cf48f58bc649a2437ca5714aa40d452c4405a82204442f2886f25b64b041ef821127ea50142e688f513ae2a3c202853b15e5101695b8a33153a101422c8d6291eb173432688f50c7a488247ad0c10fae1cbc5108c7111e9288652893991441292e2f1879e90df1734088886f130a275c5c889c490df29742e694110222445c7989421149621ba52ec5cd282204441ef8a5d130a275c54593f528092a2e5458b91933a190c5c6c2ed17212a2e5cd8b8d08b2320252ed41107be04449fa940521821f843ae87d51fe61f5c3a2872f0b9a29745258a8b06e60e7c9ba8c7104ce3522545c63d138627044db85dd1f05292e31e8a4b06e62b54545853b2129297686087dd0ede18f4a0f93ef14b9320655886430bc632028f9c63d0bc64bd2827c5e30f953f361258d4894bb29545308a5d087629625c8c9c5143e0dcc8f94af397222bcc8278c6a9ed717942c54f359f9a3ec275ecf6b1d7a3cd27cdcf870d3a3e6aa08d4131fbb50442f293fc949b0dcc1a84a4b949629327ddcfdd0d3a3eeaa0cc4610ace450a7e6c69d1f9946460e291912181460e8c18696956b2ad423045f1817617c2a09c5e52825445e29a8533222e17949fe9413a5b6307496054118222366a9eac04727a929c60558a70a7fb4c6c9fdd2750c0d4d4693a931aa67f014c2c450b9816e42e288bc1110a66366e06f8d9a8e4b49d46cf45f1815e0b9a088c28f0bca191c1b481110a6607b49e581a90be2445c36e411186d20a3c2f28647022214d492d86970cfa1c9417090cb0532029c857d351267e05fa392c5e50a6a07942f8c64706d21a5c316925b1ca217c42c7411186d20a3c2f286470e4a044492d8697215e0b8486581e5077542be0f285f0989f07fc13045f186d206a4a1487c6840318d410085f082230794392828f189e04441b485e505c20a6410f90aea32f07040bf41118e4a17948cb8111044600ac2b483fd0b114f1e1289306a32f14bc62787251c4e05fc0558919037e4f1a713c0271c4d313e1b485cd05c20eec5fb82e106de14bc8cb9024987b14f461e8459189d465e2f291498c9a43043ea8ff3228a1a7a392c369051e1794323872524b61a5c316858f03ca394672081a9285203ac88b8051014e1f161e6802c8e4b1c9472885e5258249d42978591263640cc16e87c50bfd3946392852f0bca1644303903301be127c3e2c0b902fd1c962f2828f06d20b542e646e181c6047a16ac2e105390a3e14782d50c8e17940ce925a85ab0a3c32385e506d20b5429a86970cfa1c9486d80a720761b841d68c928dc30a3c32385e506d214d434b80a70c5a163c02686e1254a1f1404846e1851e191c2f283690a6a1a5c81d80a70dc20eac3838e51285242ca392c28f0c8e17941b482d50a6a1a5c8a481ed0e4a4fec3e29196a7f70a3c32385e506d214d434b862d0c4a18bc1d5907b0226179426a83f1189a4f26303849521e5465e02592a50121452614786470bca0da416a85350d2e40ec64987250756012c2f294290446022498d47258c8e17941b485350d2e19f486d80a685ab0a3c1b485e505aa1c940d193bb009a0ff401593fb21670b8414a90afa1da0eea237c9f508de287a525c53b149542569d49270a0cf4ff451947258bca0da432386970c5a1c942c74e51a12a42ba392d14928210b5614783690bca191c16a853327961c94316858885ab012c14785e505aa0ff4015822301120b8498d4725a8264fea16ac28f06d240ec2f2864705aa069c34b8c93029a2fdc3a842d5851e0da481d82d50346506404482e10776365c952834127920e62366cc2915e6301462b8b9107c6419c63842d5a32e012c1b4839b0bca191c34b867d0e3a324c38186cd007a50a4111826505c2436c38380a70e9e0a8483d83ad078a1b8c88790b305aa03847288724a85300ac013867d02fe42cc05c9425a262029aa0cc04b1bd13cb67f58f2ca04b426c61e853d18ad2a3e5768a8f171a413c62f4705a8320d22147c28f0e0a4094a1246af8d5e0c02812c08b011219fc2f2864706ca4f2c2c485670ad205a48125427a7ee0564031802ca84b19fc2f2864706ca4f2c2e6542383ce1552545ca8d0bda2a2a97dc64325f5508631e941f8bc649c2a0ec3372833050419f52938586090a879c2c70bfd437e19f834894b719648794705a83a012c3828de890df296c52e474186e60e82382c28f25b640ec2f2864704ca0daca0c92930a664f2c316867d0b1e119414082870e821d3c05387030e0e21bc1c890df0542107c2e483090dc61ca40fd87db0e0a0952949c089051e17949498590a04b409424f4e77885239daa0ec28f2775506e7c6869d1f55243e25a93d308c205ac81247998f32243c6104c8da722323487954198bca159c147858888df282c23789e6a82f18ac9449326a7df4fbc4ba54158cfe0d24179851d07a20c9c0ac5293850e4c6a590c67f06920bcc1e8832106bd0a3e02685e50c8e4a4c9608b210a664fec044821f050e0a3ca0986071c8243441f885fd005a058c05e5413a292191c1479411a066503e85980a6a09f09448274b21a7f64a4c2f292c10112087c59085fb093d5036332940ba79a18e2590c49f0176121c2d78ea304812c3e5878b20a8130dcc57f5407972214f45c34cc3904e) (q (ReplayFast.packedGroup 6 0x190c9aa4bad8cfe50a25d5c663068a48e21c9c67d1c260e4c81880a6971b190c67146a980b61aa21bfc1af06fd2da62cd8c7d06b12a860d686e094cb011482b427394ca09c61388273154129963cf87cb0eae410c53283a4924f18fc4934b218c82457216cc2df05b202f257ec24b05252bee081913c94db01441fe4a6181ba44aa52cc50d1d91293e2868f26948b46a41c0827b077526867e28e711cee39fa44cc3210c71209e2b383f10b111b369f685908b4b2e942f68ba688df4314053428f8c6a189c19c41db8b4a18e2088c36903da37ea059c6650b6100be147811103b60dac01786cd25b60fe42f292c1043e226423783f10aca14d4323811303524f546498827016619947f5940a904f00bc36692db0a6a076c1b5828f022606a49ea811107f21794960821f113211bc1c8821104ca06045308827130e267c86389a091330d240898665148a4f5a37ac5db23d91b3602b81db051e0dac23786cd149e087c01782210a6a3cb2366c46f005e14d40ed836b051e179432383f10d9a4f2c33e8e512282119405346cd88de00bc0ed836b02220a3c36686f5004202c4059811302fe12b49eb46f58222076c1b5802f0bca0a3c29a83f10ce60fe42378feb005a043c0d480f127ae1bd405d8c848deb43a412183348d9b0444017834900ae17940ed828f06d614d41f8867307f200b408781a927aa324c29a86470bca400c0ed46738ad2087c2c5446f805e14d457d420da2c206642d641e3841a098a0ccc5fd04c500be01785650bca450c96d81db258208841fe83cb004a43ac819821f06d604441478647033229b45d58a570532290c339940f03c5066601785650bca4b6c0ed92c104420ff41e5802521d640cc10f836b02220a3c32386870a66066452c82db1486078c719918b216a3a8c19685fb03ae14740af41e38692199485a83190b610666299802527120d24237931b03c6036428e819902c111be171827b231616bc2fd8d78805f076c1b5828f0bca191c2378299053a07fc366802f17562da236bc2f702fd00be2f2802f0c8e2a2c0b690248d9b14cc2f293fd08df076c1b5828f0bca191c37a846f0d9a29b45d58a4303b60dac2f286d68d9b179432390ab149d11be017852f0a6611bc108889917ee426c95686cc913317940ed846f043e088437a802f113216242b393568deb00bc44c81db06d61794323903308de088410f8a4323ee1f1420d8697005e076c1b585e50c8e11bc8fb8a431132087c81982210f8a106c9e5811107fa09ec10882db04ca0a3c0c0852f0dea14745fb86cd14e2180c1ca8c3d1f751bd63238b210a3a2fdc8b7446f83b60dac14785e50c8e11bc85586f488df14cc29785e5005e162c2b3851d17ee107c301846f18891b5e323851d17ee1b5a017c1db06d60a3c2f28647005e2bf45c68bab83ce4f2c6fd91830cfa042c8cb8ba981722e4623180a6971b0a3c0ed836b005e2bf437a821f0bca191c28e8bf716d20a6452186d696d3475c52c4afd805e2bee0ed8a6d8bca4dba017c1db06d6099414785e5030214cc0178a6d0a3a2fdc37a821f14b2290c8b746f58bca0a6c14e86f50b152bce2b48f6a94db00bc299828f14da020c28e8bf71da23e942358f9694db076c017853304ca0a3c2f2818114da159c1e5851d17ee3b447cf858b27fa3ea45218e6108621f3a536c53317ee076c14783fd008e00bc2998265030214748b74a619d9a327c72d4a598532295e1318a51815a365a527c5e505360a742c786f585b615a4131402f805e179437a85670b111bd60ed8111069200bc29985e50b22088410f851d27fa290c0cc8193284d00be37a8a4f07be04441a485330a5e076c1b5828f0bca00bc015917927fa0b2c521851d17ee43043eb877f23224fa407c84c5181d1bd60888647005e14cc0cc819320e65052017c1db149e0f7c08885330a5e0dac132828f0bca06041fe802f0442011c14d829d23fa0b2c5fb851d06920c2486087e10eba29441d2839f035e1bd49f98ee894a34da486087e10eba1f5c3bf9397074a0e7c0e7837914a24c6452ac4bf1d52128c2ed8c3a94a33d1473f8da91ed1293e0888533175243040888533175214bc1ef8a4f1772303a527c7d70efe12fc5d7853b175929260f3886e948b4a247f541db948a4b6c52483f10bca4b04029856503b6445c11181fd09d64efc6264a49a8262912523c373267231c2522d11703b613aca118fdc91eb18f497a47f5975613c427e8b9e880b01dc0ac41db8fea4b6c2f292c1183a0fc4029822303fa008c88b8405092a4e8c2fe81db10df14342aa47f5822210143fa86470bca2a2c43792b7130a29b447a89c506e6287450f8a0b08b225ca47acbdd15862f6c5b48bcd04a2190c2f68459222521be08884050c8e1794545942121821f5c3a2864d0c7a23d452b863d14a2293c4378a4491eb18f452a8a6114c621be2ed8f828feb191c2f284051516044443788f50fea296247ad2fb21821f5c3a2941f0c9a291c5248a8f146223d2437c405022217943238a8b10de2a764c287f5a5f6275c4e28373171a2bec3fa8afc94af2a3c518902e9493295c1f18a54948f291c1f18a4490df1014088886f28424fba437c63d0c8e1794545886f153923d65139091145121be31e88f50c9a19bc3eb877f0e8a21bc5478a51148e29242ed9090953b28c49384a8f85da) (ReplayFast.packedGroup 6 0x36942ca8d988b7f191c50a440185c20b8c00d86471bde038401480270c920b6c64194990612049c63d8603216a32a4656869918fe06b408e86e5213a1ed42008497080632642bc85bf0486321c2cb927a8b7f32a4323861f0c3619242c985ab0b7e1114652933326fa5102200c01b216a32a43238def190600a4324840123f2326234cc603195a32a43238def1906006c01486450c920b2c0e2949b080232642bc8ba318122f9434c9349293b13c45f8549b8042124c0eb948ca93319141a48c90a92b0534648548d8372125c0f954878c36188c094833ea89351244ec50b585c242d4a469495084a187c30d86230d1e179c30185ab290e38146fe842d0862380c64c8155207604fca4b833aa90f1094a435497a3fa47dc14d54958c8a0d246c68ddb1bb210c48398c90a91b523416d948f83821a92a46c603216a1094a4691671c0d5236323864907f61a746f550b585c20994a46806900b210d421584371c3e383c6c68309292a05040a68153291e341c6b280e30b6a1b0c8138cdb04fa0a1c6dd8d8526fe01ec0fc90b51c315256a469493886e378aa48c1290d495236212861f0c36188c34782e10bce52446548d8d0c06517481d948d0b560a6c70791fd084e387c0aa813f0675524632282e1085252441a48ddb291a3242a48c4330852109430f861b0c461a3c2f39491193a3834301815528ba40ec09f85ab067647f414d5491884a5234301949118e629f42358ca0a92332b4323827d050e322c641857926fe32842e48a169b1b19146c651e78056007c8f34d4d81823532a47cc7b086e34daa46c42505c65042a45c01f1a7152260aa8de2a90f191c32483fa8027004c205548597ce24dc0818acca90707041af54818aa23212a3fc20104492c1e1b98377160d50261bb9408a8fb178c13b547b8c86493aa3cc0d725e7011c03b504d82064bcc82653118bb64c42a3bc43f0b112b6e0818adaa1231944848547582064132a39c45925cd46161f99185234d1426298850921f151c63308730a8df18ac31a85aa8b8b00c42e2941f0f6e1b02a36c64315753c4e3158f12a8d73a242bc8e948b6716cc8a542fd805600a417e54698bce347aa33c36328ce09649d0546782ea00b297ec5e907f24bf257bc29b01a2023a177c37315ee1d0207dc2ef01f60c0a7e3cfc71fb610cc7ec546582760ce2a31cd7d02b91aee35d82d6a1bf036c1dac61b0c4619148e283b521fa437aa30d0fd0b5908de0fb8236a8bf19143248bf6a4a3194c8ff93909b1b0d246f145839b1a283223ac5df08ea49442c146158c2a0c02a2ec647008a08a40ff82250d1e1a2c81d8a430531516e8648788a8b319244f651bba376400aa2bc1ed0aa94296852857ca8ab46ec03854538ab24832a28c68d1163077c2aa489b8c8a192405e889b1161325e0238c96a89f1914a208a0109fa13ec4ed944d892e27e2a25c10311bd51264c6810311ad511e223903aa88b17f453054438bfa181aa20c64913d150fe332833e86ab0bb41288354a87b488478f860695df0dc47f3839f04962bba6e1c64906d6370a891d12325e1348e00e8d22a87717a42c54e4380b2016c02f8e42a87300ac011801d06ca4e8270bc1fd1c2d0b46168806aa86f192433e852d0d2d50d6295853302f150ce3488695053145be29a916ea86350941e680a6a76b13ec9da542f80a2133aa16c37d05e20d3aa15c53509a950a61608a60a84f3e242cc8f4aa8470abc11c4b6796ce0df458e471f89021c7aa0fc0c100d9505616082629fbf121c2104fd587ca22a27b3c6410f3d3d9628590449ebf3d7c7b28fd30b363f7a7afcfd51ebe16547b34fd58b32165c7ea54119a72502e00f807696d33a547458e97090207dc1e1842716d1501650c922b13394ff60228202a7e700d403653ef848e090c192906aa7db00c404353e98a3e05e2168c6bb05a14f5e2cc86aca7ab138428153bf887e459a9ccc3c908f210329bac03100d94dbe298886ea673006c99c435185e20d429aac72b0fc908ae029802d07e208aa99cc02907fd4bd60228229044631b62f4858898c3081415e82409857318461584fb18d94a2624583d3084549c606f9269888e01da923c59724f61c343db85c0a473401c206800f801e00543fb45cb8bce172a910c2c5048d475e2428528a323032494d806c91df190c477422b80a608aa8bbc053189a45c611e82229f0719f47c1516f9fd6133a8aec1dd07120ef236ec3670db91f1602987c4a28318fc8bb51178bce496a64dc4f11935444e03180f10059323632c8c8ca1d3166c2cb8fa09dff0a8c77f50c78bbe31ba862c2570b99430e0dc80dd21c142d61e2803f0d4d428e0de90c2a1130164844509b836a137c370509588fe49fa817c2bd0179400e23c83c908153f762a581b11f9534460da8d109f77034c242808f003e119a7c1c52f1a3d3cc61f985e924a53bf606385b500663bf2796c5df1ff53c9e89687450eae1d02774cfa91f3e16647a94ed18a6a428a73fd1571ff539de08192249ce314d4089910a9ca30bb41a84833906614f44184e138a223d4a704c3f3254d365e002811e8ff741843fd90369af3139c7a74d6385da1aaa671c5e705c2181a64dd0c10fae1dfc94f4c818cca02cc31a833e988b179461ec3f324a5307601c8c9a8fd307143f44bdb81863822339c5e90ce52ee62969170975f)))) (q (q (ReplayFast.packedGroup 6 0xa6c01f864905c60b6c1708265004a03e400c85430232014438f80c10f9e4dd435b91e5018201e402c860311361f8c6b28e25010637e23f1c6470c8a19242bc91fb143227bc4cb849726f61f8a44dc0791bd6381c0418d548fc7191c31d9459132a28342bc857727251c7e32386450c92334466d857923f627bc50c899711c2125c53b4543806a19140c087cf1972031c03686b70d7a433437c8543199a06bc0e98ccb0a920d240a681330612336465a84010241150e0e0835d072900660a38145025e1c7c0de80190302079c3e78cd9080234ac44d40198c92046400c85428e3f186c311833918c234846658dd51b26030418593208a8706f405091ce804b42d42f3868f0046084414d803f04ca009465886030f9e06048f28d0a810706bc15984830ee5009685a868f00d21a3432282e305c209940128349010606a42a193df0eca1a3434781a90a86180c30f861b0bce11142d594970382521a2a1c603216a179c347802304220a6c30f861b0c920b8c16d86a50b56525c2a184930ffe468a2a1c61f0c3616ac3248abb290a3894707859b1b45020e301861f0c361a3c16d85e702a604e40dc86a50b56525c0418abb1a6e387c70784e1289d020e323864909264f0c86f402599961f3c0c081830eca52346a74023804a1c7c13d91e70c8e192463e8025216a008c041860309063372041d0b5004600fc38f802504f6479c13280830c06150c2418e1a8a8711f42358e068047009438f827b23ce008c2a187e3226633523f1c60319ba09ec30f8cdb198a186c16d85c90fc61a9466985ab0b2a47dc4648abb092642da3f1ccdd037a1a7466645438182009438f827b23ce016416d8543198a3344301807b006e336c66e9133055a33541e2806d0d6e43243b991b903561a946694543804a1c7c13d91e7004600fc17182e104ca020c680846b1b5e180c70385c9055a00c403c805900da1adc387875f0ee6095400a85430fc53406018807900b219246da86031c360ab403687cf0d6e06043b98eed035634040f984970ec9020e324808303021f3a041c4610172020c0bb471f804a008c02c868f05c60b6c2f3829b197a01e40608031216a01b435b86030e3e361c6bb846b090635fc2428d7d1a2606d43b982b3056235cc6b581bd00ca473a660c04902311d9632494488e23013432386490e210096012828704fa35b401182db04ca180c38f90b51b0e0ab43b24025850e09f46b6802305c60b6c1328099216a00943b2c76503721a923b2cd770c06361c6c2861f0c3635ec2d583c3237235bc3b28243220a07d4129834b0d3a428c6b940258c8e1924026808f07f6100c249802503ad008e16d82e10046031c0608d3f22ca32e263ec05308051f6e02881188e230f34201402385b60b8438f80231a7e35548b2827b1972479c899846b1ab9008e38f90b50c06187c30d82db05c2179c13280230b5a16ac0328487216e1c4422287db1aee45940fe8e0119a2013c3e7818319f91f6e0d58059006e1f6c13e82871ada361c156937f1afe4afc03647db806e01a43ed81fd2316380402793de93831a3432486210a52303a3edc1ab0d1e360c14d8c6100da0c2435b90cd0252344c26f81208e23121c323902b14fa00ac00f82291aee35fc388827d08d632f2388cd870c8e19246b6937f1afe172460383e917d1008e85a860300b20b6c011806523ee090c8fe8d851b0e00ac0fa8d6d0e22107c6bd859513c51c463018d87055a01ec1328493226642dc6bf81ab0b9211f438840238e3e42d430182db05c235bc8b2827b23ce1f6c4e08023003238023edc41f157638146c68e251b4636ec7078309078612043ed859b18f92aee34c89e29383180c85a871f1ade09ec17082db22ca479c311868f0926118485b81ab290627047028cdb08d638624e0c9c11c0e33742358e1a9383270402c85971982362c6ce9375055a4afa4e0c63b1332286c55d89c09adf191c3248d851b0e35ac6bb8597142a0fa44f8471fa16a180c323861f0c36192416d83fb087e16ac6b782432626361c6bd8d6b05621c7a6b7c6470c9200746b7406f856201ba01fc0eb007d4d264f79333143148464ec8d3b89f6277a050c49503e500fe01f80690c8e37bc070864505c202840d581250372055c1a483091a7633a46898d3f006604748fcc0c71b33409c35e90b500d934ee050812503820b84322803f00d206e40ab83490612038401a8603216a34ec35b80709a7706ac866811d1a761a7469240a18142008485b86450c92124c24a851c8143366401f80690c8e37bc07082e11b0600d46d28309024e057469980a11c23047481386bd1bfb42d403840a18612028404b81b31b5237d418e8da09b4b19149084d9989d600fc034802105c60b6c69580bd024a06e40ac4d2b8c8a1924249849517ed33c6a2784018c8a1004a2c84f114251006322864909da13d44fa403f85c6100417082db007d335e6958e0d1857137ca2745bf891e108a01fc01b00ee191c01080270c3e186c3248603088e335c24b849308a216ac05e82430356049401f8e051a5237f4701869919e100fe30d861f0b56191c6f780e10c8a192401f8d851a26360c6bd869909c230ac1f49440807f187c30d85ab007e16fc6c68e251a6e383c6d1830900b604741e181f70b36409c41f86a68b7f15e42df86998d32165c2cc8e108d33) (q (ReplayFast.packedGroup 6 0x165c2da807b001a3a3468d835d057e500a2dac2a300ba1fdc84581f503f6099481e8e8c80df165c0378003001a36fa2b8c0731c51150e87b8e8489d33a4409e81411c5210bc74d43b5827a3a421a6c36b011206a212ac373137108de5d8837316f1083e1078b1b06fa2d92107c37706e62c220fccb6706ee0dcc585419f96320df45b14083818e0742012c3632905008e5db892d02062b0a00cc0190046009463f808302a604e46528c2b18f5020e00c8c91004b008c012814f02aa04f46b08c2b1a1d00960118d4f004a05446ef40258046353ca27813709be3482011c01905c60b84011830929320094021813100ee052c6d286450692348430f861b0c06111c6c68de71bb616ac6a0402585c200640118309293219141a481c50d1a1a3c1328cf5004a06a46658bdb0d8e43ec3019073216a36346f38dd90eca111c6ed803f878646e2012c2e100460c2400c94992076125c67884511b49008e01280230032187c30d82db05c2180c01f80830b56091c09f83231921020e0cf9491293100fe30180250046006401f808303f249c4656869d1929020e00c82e1010607e6222948a810749c4a4c831d192100fe85a8603004a008c00c861f0c36188c34782e305b6179c2d591f7292e47f41218247003a07d40418339007e125c03b8ca9195a31ec64e859509ce2fca041c155029a31ec64e8e431906322c63b803b00f6038c2da86df0d460f0c1e48c990e22328201fc31d1c5a114464840258046071401f861f0c361a3c32485e70106083c301802502b6010c08c92710b560654a4b40258c06019430f861b05b600940fc945f0926111c85b85ab0252091a0fcc60300ca00fc30f82db05c2369409490b70d4a124c19991b68107008c0e2803f0c8e191417083490646020c0ac8e1703f219241da41f9803232a43018c83038a3294323861f0c361a3c32285e7292e16ac11b8497087e10040fc8c98846f1a3432286490aaa2fda041c0230c3e186c34785e70106180c11b9497033e16aa11bc14920e633f46838d050c8a191c143903b19d2125c20081f98af251049998c4a8107052432282e100460d2418e832304ca08dc69980831bea016c07185b504fa0a1c36f8db91b06441403d81f90556095401d86a30782180c8998e210b92385211bc61f0c361a3c2f38603033e16aca4b903b0437125c678419f962e007c93840238032008c643819f1b42364c09e8c2b1a29067e0aa8d9280470064011819f041e0504648420f80320714652802519e1067e0e28023027e009409e80a199e2377a012c68d0aa9008e1328023014200940cf81551a421b0c0a5815519e9067e0aa8cca804b028401182e104ca00940cf41cf835a1384090419f8c36188c6d2808302920cea012c02519ae039e26e944e8143009401180190c36188c1708265293231ec64e8c73067606b43618c77029a329427081210dce1db430190b523a232b2012c02300320b6c1328025014231ec63986c318ee0534652861f0c36180c3528ca90b5a32b4a28859709be152c62040a18c36187c1718603090e111c2d68077003e1072041ccd91a661b0c68240258032186c31182e305c2099419d9499199634843618cf5008649a2011c0190c36188c1708023004a0ceca239498804b188c30d864505b60b841a4948f067d008e301861f216a188c143827d041e006417080250046186c30f85b10c8a320c63d8c8b195a327465481f7035a01ec240859b1576491c4e98a1d0fee125c0e79084804b00fc30f862105c60184020903b20e600b424983dd216e023c0b3846280470aa41588dbc8033020c063802505c219141a480a1063e0c74184801904fa008c01a803f04ca42d49f986b70d72433486986fd01ce36a411b82b10b2607dc63c821d1b7616642bc8dbd1b6236bc247900c81cf192468a85b5076a33aa041c02505c219141a480a1063a020c184801904fa008c01a8d471a8631e486986b71bf9028604182e10c8a00941a48309004600d40508141029a039c6a88ce51a1e06cc0718e1081cf067c01280a10282039c69282ab035e031c01181f900f6006401a8265216a34dc9f986b921121bf410e85791a521c4423d8d2e81cf031c011819f03f20b843228025069202840a68309006a18ec13281ad0a8633e415590b51a0e4fcc35b86b90e1e433437e8253023a048410d821d069a039c89e85710e5a13a43554543818e008c1708645004a0d2418480351b3216d20cfc2e10c8a00941a480a1028205340418309003209f401180351a3233bc6a391f90b69028604182e10c8a00941a4801904fa008c034803f0c9202840cf8159076b0654660419f861204cc1918ce519de33e467580c7055636a2050c08305c2191401283490612006413e802300d203e40ac93df00c60c8c85b8d2b1ac236e46d080c7055236a2041c025007e0b8c0a281530272020c0ef81e701421a34324862102f2475c3ff83b481431a343108d0519c205e48eb83b500ce33fc270883081070b8400c82e3031e4b22012c019004a063c01282e305b60b840418d7d03760282041c649007e0064012808300d20b8c170815d0aa64b22041c19f198100966a780c70046006413e8dab03f200d41718265049e1ae437e821d010606540348161004a191c324844b07f5020e70e80259bb215e46f14019a16a179c34780230422) (ReplayFast.packedGroup 6 0xc2c2a28cd108f643fa07ac0f50a8b123c65640f5996232cc07a80f705663252245c0f701ea00a46598cb1091615146398e8a8a8b122c0788e85036601ec02d82ab01c200a41858cd121fe31e43848545204e4992668d12719da3be2665c45f1d393256014842298e70acc211406f80de3a723ffc073084a40aa2d4c0b1195e3a722d0c51f08cd0c9601080b1017e44aa159c5a10b5218e2155c7ff053e009c12087ff05563a7c1598324855712241554bb79c163a12155c7ff053e008401380b1017a2edc1318e8d05563a4c1218c9518e52ede14f80210ffe00a400d8027196632c499380f70486076e2cf81da8fff3a2c010832b85623a7c058848906551ede0da81b11d0a1c462488e868e1b199411e85ac8b8f1a9474b440f891e02c415d8bb0855f0aec89541cf818e01b2004c70d21a61db435b840d001201c2058c7ff1d1e0abc71483591d0e02c474580ab0e221edc74d840f0dce332c7428cd1039e3a5c2238bb719f9073e0588e8b039e07042e34cd19d3a0abc71480b11d1602ac2cc8cd11d2e007c9344ccb855e0ed471447b7855e332a388c2af1c521c44386840f8eda103c74e82af1c5202c474580ab20e601dc3db801f19a11ede1578e290ffe3a3c3b6840f14861edc74e8e9528d610cc2e0440f9d3a0abc71480b11d1610942288447089a3a6c74b8e950b32137420747ff9d3a0abc71483591d0e02c474581ab0546032c3ff8425088e3a5c2cc847f247133462c9859920123a5a3ffce9d055e38a4055907300ee246474a946b003e4eec4f08429162e3a5a157ce9d055e031c67842af99f602c474581ab0ffe3a5c2cc843124720abc67747ff8ffe3a6403e80b11d1633ec0d580b919a23a7c67f8e9b19b232dc7118e9499b302c4745805d03561adc66c91e899ff02c4745843900e644748ea8cee8fff02c47458cfb035629f4212806f1d3e1ffc66cc2a319b11ffe0588e8b035606fc0e087fe80df0ac40374cfb817211fc23d8e971d320f4c2304ceb8d6e01ca3ffc5431d25171e1858e9285a3032c0648e8706b238a20ddc2a705ad02c616880b11c521ffc67540b181620b440dd8e87018e01640e18e93035602dc12786bf223a1cac67d824118c207f47468e890b8e0294747848319fb180c74f4cfb8ffe0b42058c2d1016e02c46598cb1006a00dc7448e9503fa090c1208665065a04ac58d43258fc63a4a168c2d10dfa0c92168ccf105a23a12678c1b91d0d0b460e082d099df0704749483189be3a6a224c0b9015611246818076864b33ac1ac8cb31962056c18c832504660d6474d8e8519d60c247438e9709c2073c373876d08fe20c2675c0b7048202ac00e82091d2e06fc74280771d22055474d84e106b23a1c2a5944c824340a40904ce5890211f474b8e9919b7111453e476789ce1042168ce9d05a2338474f8e29018e3a4c0d580590ece0c248c58e89006a4884630824f0b4e3a3488e8e9708fe02923b3cce11d3e38a406381ab0ece3a2401a824f0d6e433409084e709be3a5c74d85a7088a476a3b3cce11d3e38a47498cdb0ece3a5a168ce29018e3a4c0d580b71d1e0a941ce82d1061233ec87342d19c523a4c1ce82a5018e3c8c74482d104ca099c9338e8c99c31a747494cdd98c201ec7464cdb816e169c8f84767818e06ac21884e708fe1d9c15982a51d3e33663018e8e99a70c241204cd180b20ac42cb87f78fee1dcc0038d52995f019c05e91cf053e0b0c15c8e8d1d163a3c0fd8caf046a1c343a98d570b924dfc74c4ccd892643f2665c6fd1c51331606f8e8e9983070c09640db81b635f225bc065065a18e41e880f31fd612da65cc4472816402220ec425086e10741e58e94995f16642cb8e97195e3a7a65ac2c5195b1a7474f4123801600340914ca1835a06bc742832f1d25325664a80d91c5132562d38e971d3a02fc01a843100da1afc06f872b1d1e322e150826705a5232627388c8990f0d748b04c739d2241ec7444bb7a4f6246474440118ed21dac813909d023e004411a4bb180c2035c05e4b79869606040bb4b67835e0a943b940a580f60aac87f406380c60cc4052849182723a42198c1411d21018e09f806286570a8c1548e8f234a3a32031ccb3196204dc0318e9306560cc4119847f1d2d08ce1eb8b16814b058418f8e9300c73a1c09480631d36029405680df01b23a3c0b0839d06820d144eb89cb09ea13dc4e78491138d029609480630612026c23b8e9b196632c41da8e2902c20c8c193831b1d16029474b906907ae164c69c843f1d2a3a7465b86b721a6508a052c09b014a11dc21784811d3e02f41608e8d03f608cc84f807296cb0f4c58b4b639d220c8c7454b1b87a2470a585ce9115770c8c7424a778b323a72464c12d1d0908260fe8e8904120074934489b9d1a3a24747829304ce25fa104c209040a3a3410880af01ae3a3c14982671136110c74e858d28d625fa44dc02b205520c693f90731d2912a6254840c8fff0c8c74844a9895217023f9d34700ed1c5e15687168fc70c74748476594fa3a5a38fc07b25a91b0e11c87f321a6000c6a9401581b200542128918802b00540658e8706b3053c74840159d3a0ac4240859b002a1c9c91c82d706f61b0c74940158b36120487d9127081a00541ac47119d361bf60aa8e908c77032c0d8863a8d87120c31d81b503623a1409b8e868c77))) (q (ReplayFast.packedGroup 6 0x2ec032800f1d321724070845f1d2a014c01683cb1d2e10c44f241fb80ca02c48708e99041207ec74b420980ca02c435041fb80ca3a7400480151c5202c405e84891d3e165415387b70fdd002674780091d3903d62e4871680130054714800f016200242c980f51d1612448fb82ab1d1200d42438e970b2a10c474f806d091a1adc74c90c920063a442738abb119103d600480b10b2e166474f8e9705760a5a004c009107a002403380651c65002611c8e9f002a38a405880f51d160abc8d180bd1d1a002415c807b21ea3a4c89390d30d6e01cc00a8e2908723a6c67291d481eb07ec11c8e9f002a38a405890fd05ae3a5c21884851d320f2407a876d0d8208248c58e89006a01c2104c0151c520f2407a876d0d8210c4332820900e10b5e15b848a83f702c40fd8e8b09220adc8fb8e8905560b5c2e34333a0d6090a16bc0151c5210c401a8477001e02c403686b7219210443b38b0b119107ee11c8e9f002a38a405882b1055e468c05e8e8d001243d486986b703f63a5c24082ac83f70054714841d03f50abe15880151c5202c405d84770556171c156c4310d590aae00a8e29055e0aaa11cc0b10021082600a8e29001e32cc6588005006e00d474a8e89231607f458d8309065a2eda0fdc571002b036411c80151d3e018405881fb00223a3a0fdce8b002a3a7c03080b122563a740fd8e970b32005474f83591d0e0b041638e8d1d26082487a4239802a3a7c03080b1058a036489541fb81b2005474f840f1d1e123c1ac8e8700c202c405e829f058a0b041638e8b1d1a3a4c0fd80a50b2608d4104d1270e4e1f9200ace9d002a164c2ca8e97014b036465c4015841241cc37e8e9b014a00545b48e88802b082474b84811d3a41cc74a8429078610343b5909d05ae029474582b10472036403080b1002a3a3c1da8e8506163a4c15c849301790296052883f05ae082474b84811d3a41cc74a8429078610343b680d900be0d6474380b123fa3a34156833319421b541688ccd1d1d0cce8fe8e8d1e3e3c5474782931d12099c4c040a584123a5c2408e9d20e63a5421483c3081a43ec02f85eb06b23a1c030800f016216bc2a1804503fa00b42b585ab06661994742918b18c241fc0d68e8f1d1a3a4c16880a48a8717ac10485af05ae41cc06c806101622a5c2a18493205d150e74e907328d60b5c06c80b1199a226a16bce9d04123a5c8398e9508521bf474d80d9123251ac26e8bf3152e2fc2104c4870a863a2c104869d05ae3a4a2a1cce109063a741ac8e87016218ec74782b917611246058841381be43f2192c2d1223a01ca15ace850366150a157c0c70e210aae74282d11d1e02c403480090d4a3a5c218809b055e0aac3b380650b323a2a157c4310ed21db481386c1011a001403840099c520b44747809b05760adc15a8e9f1d163a342cb90f5055e3a5c2188008855f38a40638e8709223a141688e8f056e3a2c15c8e9306160aec74f8597056a3a3487a90d30d6e1c248138097023a00140388425086e459c74a42ab816202fc1688e8f055e3a7c35280bd1d2e121407a83c91d3103d621891b881c302c403286bf0e561adc02c80bd21fa0b141618e8f1d3e3a4c1688fe506f606ea010c1b123d1004606f82ae801f03d474b847f004e003c74580110586334c0078e8b00220b0c0788e85036a03d474b84e7055603840109115024701ec6438e8c8043009c0914011801e3a2c0138e93002200841688e8f056e048e2da85930485008674980f51d2e03840788e850022344486c800f1d1606d4273805b055644540528e8d057a104c6564011801e3a2c18480271061003e0788e85001e0c2c0088e92801f003c74780f51d2e0c9474f859b0a8a03c474281b509ce0aac07085b502464452008c0111d0e003c74780f51d2e0c9474f859b0a8a03c474282ab01c2006c01080b106123a441d591b31d1a01ec37280bf018e02f4714849300ed1b960da84e72301151607a8e9701e23a1407082b505723a34749830b0a8a3442008c3251d3e003c747801105723382008c0f51d2e0c9474f859b01e23a140da84e7055600848618e9900221f4a192c00f1d1e03c474281b501ea3a5c27382ab01c20aec1929181082700a4013807b00fa3a343728e98801f0b440788e85036a03d474b84e7055600a4013800f0b363a7c209807b00fa3a3474c82c10dcb1234131817508cd104e0788e85055606d407a8e9709ce03848c0400fa00e003c20945b581ea3a5c0788e8501c2008405880bf017a12147058e9885af0b0c3f1824081eb03c474281b501ea3a2c0788e850dca0c2c74982ab18e6164c3ff8c7901620b5c3528e8e85af0aac16887ff18e6164c38f8e8d01e23a14372830b1d260c2416b839b23650b5e16885b505ae0034969872698f30ae415f8e8f1d1a0b4438f40f58dca0c240138c7518c209047478e8d05860b4407a8e92906332d412047ff8ffe38a40148b168fff20c404d847700521ffa418c02908ee038405180f11d0a1adc866811f205611144184c738052333a372c487005240ac2128c73204e1af42238e290dca3a3c168807298e703c474281b501e23a14070811c8dcb03c474280e109160aec15b82b9056a3a7c7458e931d1a3a742cb8ef9213a1b946e94545a15a3be2245c0b10d4903d60788e85036601ec02d82ab0052122c74c80f51d16) (q (ReplayFast.packedGroup 6 0xbd49164a4f8b7a4d92464c4870b69226e5f6853d17f120f6112822903fe50ca418c0cf1c3920ae31e864315d91ffe21f82908fef033c96647ef809e415a369c26927d906ce02d81b30da51fae0e091ce87530ea434b403f885200fa15ec6270c6a18b415e47e3822e043c71e47d387d213ec89147c5881a0a723dbc51121f11b6e0e686da8f17144c822476b8bce370a3b2c641200239242ab8c5c8ec3090c8fb85690b151d5696d933b0e4f181c8c5871fa77e16ba38bc5e705c2103416a47118cc24c8c94392c1058a3c8a051c36901451c2e08a83f509a51c2629994568dfb2ee49fa90ba867b13f419e46f38c8e4a82004c4890011151628c85310aaa15147b281451de91b962eb8a8a8daf18fc2dc85590bbe408c7ea46c38a62293a35dc64923251ab68b187408d5328c47fd41af86ce06ba350c1030989061608181848c770d947c145c7853a0a4c1b194148b6b154c64245a99c4e3bb217ec2fd07ad0b0e630824705860d7a2bfc33906760b0c199457187223e322a2c50b0cf5093e2ac824e8a871d5418744e98ca6124631e915a891f0df4529448d85e21f3217fc77f0c860bfc3e6448b8c861e7c9cb87570a960e8223bc5e1042e1e8c39786150afd107690e90c08823003c2d6440fa082001a206c2250452179c8cd440b835a074a1f5c63505ee0bd492592a687b714a40be43b580fe09a475e437f87ae40aa1accacb069f0fa4562434da3ea0d341f189e0869b0fa48fa40a38682481204dc5030f121e2c86486f70816028c04d81d2866311fc2a584dd0816516c28140718af201c43b083ea865710d47ee911f039d0c9e2e7920f069d0c9665f90f306bd00561b38014864703ac0bc431b8092328a16bc0eb05a306e40bc42bd87ae107a15acb6116290abe2f185df15110ab627d8a7485570f6c23242a98bb2450214bc6432009093e1f488a884733bec1af42358d260eda104cc390a7a314a0fdc361077106ee17986d6835f0b841db40e19d021a74734406580ca0382091c2a90e3d0476081928d098902c62f18ad881530fcc2698633254d020e2f4858e80df137c188406b84a250b2033c4f115e9018e29a84d1089650aa00ac5e7286d003e31a8627066d002616391dc800f0da41dd40059bd2007c8994003800e3a2c00280030012003c058806f1d1e0a841528e8d1d2608141ae91e5207a05fc297834c800f002400180a90655001606e80088007000c23d8e9908fe0822001c7b700ce000c745812300c63a1400480bf002a38a402c90a7000a00d43548e890612020a001c009017e01bc747806b07361aec00480bf002a38a412787b70006001a035c06700c63a1403581b5000f01bc74780631d0a002405f80af002a38a402c877321fe429c97286b7224e001c0398235084a10242c984211d2d01ae0318e85001202fc00a8e2900f60274746882b0e15019e00480bf002a38a40318e851d2606cc03392bd1d15019e03380151c5201ac01a8e89010707f400480ad048101ae0318e851d2606cc00a8e2900b2002405f90a700ce018c7428e9300d63a2c185881e80d73374033c0631d0a3a4c0d98009017e02a400a8e29001e0c240338e8b010601ec03e800b1d1a3a6410281af1d2a1f14744811d215201aa0d7c009198a020c00580631d0a06cc18480631d0a4acc00a8e290d6e332a041c30900c63a140d98009017e005471480590ee61bcc0318e850366002405f80151c52016400780b101ba037c7438e8f073a0dfc5bc808281c307f458d406780c63a1474981b3001202fc00a92bd1c51018e00780b1025a2d8c0338e9714ee01bc74782a3002a38a40338e97001e02c40968063001202fc27486ac80df037c00440678662003c058812d00c60c2400480bf015e00547148cb31962037406f8e8702c23a3c191831f064e0c6c7458e9320d20a8c0d785930d85002611c81fb1d2e019c00480e11d160a8c00a8e2905a20164058848700de3a7405e82c11d1a01ec0dd90ff0e3e44742c9845f201e3a520ddc06f03f63a5c0338487016202f416381ba80df01bc0fd8e97055a0a5c74c8e9f03f63a5c24380b100ce0aac0dd91cf1d1a17240708e8b04720024151926121e90aae14b8e9900fa0aac0fd8e9700de0ab62c98fde855708e400480e11d160a8c00a8e2905a201643fb41bb836e3a4a037ce9f03f63a5c24382390012038474580151c520b440588425064a01bc74e8727195e06ec1bd8e92852f03840048e9f052e3a4c11c8e8b002a38a416882ab084a06dc03742ab83f61d9214bc1fb1d2e121c2d482398012038474582a305a200547148239056a3a4c0fd8e9700ce02c4241847b1d3e3a6416390e08473003c058829683f708e405181fa852f018c096423981c23a2c53b80151c52002415182d1055a3a720fdc00901c23a2c15180151c520b440fd85931d3a11fc15641fb8012038474580151c523a742cc883f0fd503860fd800901c20a7c15e8e8d05863a4c21282d1002a38a411c8ceb00f60b4400a8e2900b206dc3b94239858a120c74f4209a6fe3a5a070c1fb057a3a341628e9f00120b4400a8e291d3a03847448c89191617243938e99223a4fd422f8e9481c300240fd8e9d002a38a414f80bb00ca0b4400781fd01c21f1474a845f0d7e1cac169826520ee1182070c1fd0012005471481fb057a3a341628e9f053e) (ReplayFast.packedGroup 6 0x44c894889b913614ec2a08bee97bf29243d44b9d8f5229245b6cb6f0a7a2db23d4cefb1bce1ea45ce8ba1974214f45cf4b9d973a2f8c29e8bde973b34ec77f47a99bce3bec5f88f01173a1fd4329866f0fae1dfc3d44f018a66079c8b48eff85e23fb43eb874514992fc62998ba31596079c8b48bf09bcf3bec5b88b6b0bbe379c78c4efb96563bec52485df164642445924efb965214f45924ef986fa1d0c1a84ef583da001a49dc37d05e219346698fed03d61f5c3ea87e103621d1439c875d090650b4187917d0196048a497c93b125d3b06a048b1128120df45ad420b8416098274fd335067d3a7653b846b0ba5388606e8e209d371dac2e64c078bbe301a74ccac923da2b1a74bc0ad202d3a5629a912909a212c48bf4e9387be351a748d1c114c924ee49d84f112613a3e3288490896f128c479405780ae12da680c0571a013a3602b92f8896b015c25a44b380ae12ca67dc05719f51fbe02b87ee97e7015c5f94b7980ae2de252ec05714b9226602b88989217015c48547e380ae1f8a004c05700111fae02b87ea87d7015c1f54e3d80ae38f2207c057081d3a2e02b90e08023015c0084e8980ae519a743c05728193a1602b90bc8457015c1154e8180ae45ba721c0572889390602b94289c6f015c9d042d980ae0b62530c05714c138ce02b90c29c5b015c9ab41d780ae075a1c1c057070538a602b93e29c4b015c9dc4e2380ae4f32710c05726d9386e02b924a9c33015c8d14e1780ae471270ac057216d384602b9040817b015c05e402d80ae00b2705c0571fd5380602b8fee980f176c6034dfd8bc2085c67047a980ce2e7a307c3e90fa6183430787a91151219e43392f09817266c49c893d181537e62788b2493c716dc4f14de789e22db26e9d0eb0a5130265f583e91811370e5928ac7126239dc5ef4dbf89ea2db2358c6b10a9936f618e8c609b770da48814db98bb6486a6dac103260536c671880909b5f14b488d4dab9eca142c3148ec89b5317a46e14da588f23bfa510cfbf1eba16647dc437186e228847f34da386d60a526cec5db0921366604b806c8fa7177c3e948338bbe514a02bc057106536362ef84909b1706c40e94057892e015a6c4c50d231d361e2738f1c9af733fc7874d6f8422457a6b5c4ad1fe111d61f284749aaf279c50c85b914392bc63278653135d18c631a862b0c6218dc2d88af128dd354e2f590509a8f14d426b40d581aa054497984d69a87189c314850f207135062f28513227534be28880a89a5715a40fe858a94e70bb43978c710f9a08442ab8f6a94df29bc53f84f114e534a602180768b07160c4ca48fd8d2223f471b435986b20f8c56b4d1ba6d24972689ced303063caa688c2671d591d9e3508103060912de19684b5096d04860da84e702421d9a685c36306bd33c60fe8cf127e201141148d89044617a43034d0380f601e403e8ec29a033fac26a4cff89ce137c7da4cfd897a0cc267dcb7909a512d633e8639096712d4259802c99e341cc0fe80450452159497a4cef89e213ec4fc47db9dda1f6c2c74ced868a198c91f4ceb809608a2672c5df18d1338632181031ddd000615180c90002464266ec0c92536117a66cd21d0cd5334e7f68ff520c1334605a8a64999f3f3c7b885c91f9133360d881b51e01332e7d690e91ea922669e68898996311fc2158cb0996b01ec15090fe996335a401b9454979301ec03c8ec094bb17a45e48673249525ae26e84df1e1925a631586350b5925969198a9b0bba31ba3b2c36b12a229744a383631246241c4b58965199632d44b4865b09460bb46588764999713b4277895f092e24ea65cc21118e132d61b5896b12ca32c465a496b8bbe25aa65ac36306d6248c4838693195e4b024b5c36b12a229744a384a3120e0d8c49182ed0c8625ac65c4a5d86d60d9c1b18923196a29744acc9590a82254252ec92d120e29743968cc586e6331252ec90714ba44f2662c7431ca132e632b900092d70dac2ad896a996b0dac659d39b12bd32c62ed896a995f084490f45438a860e82656c63d2649328e06a891899434f844cc471386e61c4a64ac07f203d322e1a4815a99130e4c2e34c878232056263cc2c707291c4e38983a097932f242c44aa9955213f455341198052007c08c4c739fa227425e4d0bd04421642485c6731791148629083731215317681987da92170df44854c5386e20d425f9c69317e530e60e6874097f318d42bf4bf3a16e181a177c1cd05dd2fc680e8a8e97db26fc2ec89c28d5b1ab48604bb7a61e2f4a490c99b1242040c5bd4305a4260c12106c6350c5618c431b820b04192ec631e938096f3043408a802c8dfb14b437e48678bbe219a004c0dd00110cae01b832a8ecf11fc3b34b69819201ca487c027121d232622288c88e17144438542bd8c3e0af25b1c28120a91fce06b87f28b970b842e54b3f8062507a58dc4dd21292c561a0915c85ab179c16a4a658a5a42ea16bc18d05ad1fa60df908e8e07037472080088727034c70e42498c5a18942d58685088e16b433f90d10cfa118c05391350c0e11bc368840704920e4c8ba87030b9211143a887e90d9d01860308a649617179c8594a5783fe295a56cc64124692aee2f39178952f177c59f4a8b8c824082487c01b121d29262998a48948b0d9c5224a898c86492253bc5e11e490b561b382d494a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57a130c5290d1a18e2049c23704c2125c04982790a7a1e445ef85db0aea318a13cc64d0cde1f843ae89cb16e217ac5f7879122fa175c4744093846e124c049823f093602f424b826102ca05cc13c42c98bb63fea13ccc0f1a362ffc9cb4261892e083667789e909ea27b2049c09306de08342f58ad5046e024c10685eb06de125c326863d19de2f7c35a420d8cca08dc5b7849b01260e2c24b864d259e16b42d78633088e4dfc070820d04c2385c15c82e71c2a4f7c07c8d1b26ee303a130ce7f04ab179c303420d99de303a070c529231234ea049c23709362dbc33280930b5e3c4c2fe88d9067d024e11b84970c9a4dfc04986370c460bcc17b82f512d20834300860301c209542948695155239fa12ace7f15520dac0be40e199de2f7c4e48255131e122c4f64093846e19949bf843f088a111c24d8b6f092e193419b833f024e04a409980bd0bfa16b431985570ada38f404980e11c2a39fa070c29f05922f1c130826501c1024e05e863d19de27cc5ef8c0b059638541128a6f00aa01fc04993d30d061fb4390877904f211c42c18459270d302e31e8d3b059214a412590f108b24e1c60c4bc7a18a095c6f9822500a92dc64e58ad506e626ea557c6930c0d03860708f3519ba3dfa1c5c38b071a02f2458c2f3066e0cec1c58da685672f3c29d8bc6846f302c17982e916e219342fd85eb056608dc63988b109d62b54261837314ca14b4557922f01f24062605cb710bd60acc11b86490cca22c42758ad509860dbc33e84ad03b650721bfc56d06fd2fb660387e696e30acc11b8b71173f130c2428a6496e30acc11b866516e216ac2b5846115b52dc653e8adb94ca130a458c23705663a44261437f8c6615ac5bc84d0856708dc28682370a62155415985fd03be2982159c531092a12742aa86651a0208fc0ef80bc846f08dc2f5841906fe0acc56a44c391360f5e2de8395a4c62832159c41921821f5c3bf88b1056616f44f78b4f13f50ace32684190cd2226c0b682b286ff08dc2f5841915aa22c486087d70efe19342fe85fb093a02f40b2837f0b7a27bc1a6903513f50dfe33482b39ff62f7c2ed8c0a846f19a411b851d083219942c983090986340411f8329065e0c746f08f091bbe0acc7cf84e7024216f44fd42b387ae0dfc1598b17015e02e40ae815f072a406c0b681f2898708dc2614aa9852a33ac14c44c38cd2147420c83fb098510665cf841393b613c44ec42378cca340411f8aa9046e15ac2d583d50832104c9c48b7106520c741ca82b315b611246494b718cca15ac2d58d010832104c53e83fb014e0f5c18c834d1f3508de3328d01047e2aa4639823706de0c7456d84eb21821f843ae839f0596181c2f38be495b7127424a80bd03be056c694815e846f1994680823f1a7251bc554823706712aa60948e24846f1994680823f1a7216ac30f862d0aae51bc1fd8c73046e13ac2a78155029a43043f0849d092a1d7405e8aa915b62f9445885e720bd2b6e30f88bf02de089404980551c792aa6718892fa2ae1e42458cc7306e62fb211bc3fb093a125405e88b10a6614ac69d82cb217208dc261c34d1e6908de63986690c7a2f845cf84c30bb624bc3cf87cb200a1f5c821878106e636fc1258d0b155208dc56d8b709b7f176c31e845921e134062d785ad0ad634e24dfc5bd137d2ffe9bb81030bb6257429d895697db2abc5f6939697f71a4c96244138d16181c2098bf1803242e25f7cbed0f212f968ab863d22b12f7e2ed89f297b350bc2684ba3973e48425d0d1570f3d2e7e2de84fd13dd08de11b85bd16d51fbe3f784d4957b4d8c55e4aaf954e16f45574b6f8bf6105c2d74b6d977a16f45cf4b5b89fe16f447d4b2b890e0dfa591c0eb02f915d63288ffb0aea326a0fdc38103f52c461c3823f077a199415c82bb08212b2e28b8708926b08f40594933821e3402498cfe9073d249e27a89fa92370e2405e43058946040c18284c091b304a405e474785d62f62356d12f191d0d464d1874712361ab4493835109d62ffc29d8bfb15963be4894872d11b1249e6df8b6e8d5b1ab43618746923743043eb8745225a2dc48a98b728e8f268c3a389b717ca0d461be863d06a21d343d4c5df0d051d1e4d1874721821f5c3a2912c8e8f1ea435689a30e8e43043eb872f16d639dc5534747a1821f5c49a891b06fa2b542f58ce3124e23b2356c7a91d822c8c3568b1116562db47f189311e0207341788653225a1d1c39e806f17dd24c6499854b12612cae8608bdf1dfe1f5a588c6ad1d8218f458884eb16562d6c5d185df24612d6e2758b5a9263414c26f893096b714c48978f26965714c45ad912f17e22dc2588d0c10fae1d141a8853116b62254286912e8d5b2cac57f890d16221ab47f086ad09d614c45d08741a25e1d025d0c63d07b21d5a356c6ad038a07349b78b2896472e845918bf709d63b0477d8be50fea13ac6fc4be5a93a2f926fccdf91e030e843ab8eff8e8a0d4277dc63d16e22d6c5f88df9838a177c31e879f200a1fe416590611bcf15542f58d3b8d22181a5f8c5df191d2c8e5d08df916452f7e5ad891b112e2dba5d0cba121821f5c3a2912d16e22dac2ef8f6697432cac3268f2c8f531ea45cec9df15eb14f44ed47a994921ea44f08af509d61c2257ac9d921821f5c3bf8af513b51ea677d87a9173a2f7c5d08eff09d6) (ReplayFast.packedGroup 6 0x1314090c9e90a7a27b2070c05700c6018452e81270052006c33980a302420fac2f286470b124eec319862d0c4e27dc2308767067e038424d838a8ecf4fbc3b380ad011d038687981c101c205ea3b3d3ef23fa4fc48fb80b717e60a62030c06300ae04842f28767103601841ef83f70c9a24f4108866f0fae1cbc227861717de3fea49ec66f0fae1dfc031858b1d0a24f49d98790927b3aa494f817515be24f44a440618cfe17943238589277618cc31385671c4e018492b814109360e2c517481b90360f7c475c64d0cde1f5c3bf8ffb146222c69d986a11936236a40dc06327760844326866f1ff61f5c51893b30e5e4d0c63885e311d51d9e051806300ae04842f2876707ee206c7b585a909361134225816102ba3a5c6be47678242018c2f2805701461624313856913ee126c6ee88b1071629bc57440db81b605da051c0570926028a1dec4a509461d9c56f40db86820e2409483348147302c31483410012018c02b85e50242028c1fb881b1ed6293c1de8e2707de118411b80db0d2a0f6a3b3c617094a128c3b389489817048402b80630682028c1fb85e510363dac52783eb046e0cda5ffd0d5097d206e4fb81271d09028e1f585e50b12189c2b482370145048602b80630aca08fc2f292530cca4cec22184930242206c0eb810b1816386a085c10b27ed08fe33285fd047e16b240dc06300ae311499d821118322ffc40d8c0e8887110c6789286981f199403183eb0c8e15942f2925307ee19cc25a8c45181d206e27d84f110362b8462185db19c12ffe03180570bca494c1f586650c8e15941fb8c190ce612d462283ef17fe41bc7434c7981da057260cc06300ae4cec2f2925307ee19941118c0b9a5610fc943493fa75213ec9d9481ba6e224fa227d0c10f221f5c40d93b28243015c0318c450bca494c1fb85650cca164c1f584250c8e0c24275844f08824a1c11e8e1b096a049c09091bd17ff12841ef90c10fae206c60747298bb6266a090c6cf02421ca25fdc1cd0a9923b62f188ec97df0c045184bc78bca4a9c6b3858a80af015c4db8b9c976f14f44ef4ba3838231e25d0c9db09ea277a4dbc5bb0fe226da5cfca7120b92dc66738298945f179431a8a2e96df0dbc1d591489647209c2c486330ad233ea4fbc63513ed2c462c8858b15b70fe474242018c6a0802537d3f117f5028e19b824327e20b740514a4f8bca34ac9f88ce3044528be2b4833f27e247dc30349f78c4e0ce2100c2010b151fc629e89fc86770574651815a80134a946718009035d0ce619d87f10671278e15b93ee936f16ec50747f19a564a4a02bc66900c600bc2f292db2676014c2b2866500ae209c626823d20de11c202bc0530aca199432393af07fa43ac28e8bf707964a1c6788751237a1fc402b831902b923a62ed8459271d227e1f68e288b6f14ac34b406380c608d424b85b6844f00ac00f82268b6f018c2d5c28f0bbe130e1bf8a0c88931224301849b1d1a0eea06dc3b707720cd416e80da877b0e041b08341076e0ee416e81dd05ed0a3e14789fb23da2832147d08523da0a3a1d7c0b90bfd0cbe8ab88d8851f16dc4fe427983b20ee211aca4f13c6293c4f040a3846a181a031c66500c60d041978279092e127424a81f1162202f41c48129162a028c14789f70c0616ac28684491a7204640ab432f868219941c081af113d09e603183410c7a09e42f586030bfa2c5453092a5077a19341b7809284f3018c1a08279070e0e244db85af0cca16ac319832f046e23a4334851d13ee07bc1d78e8b1a7614a426149f782b6057c4dfc043269926de35284870c0e02f43498e2084f3018c1a089f704f228ba208c9bf136d09e61a08411047e199417b81dd025209e24fbc06319c623a42498ba3125d23a603183410c7a23a41b7864d13ee17ac004869f254a2e843fc49f780c623a41c48387068227dc05e8e1101ba2abc1df49f780c623a411b8b9e91d3018c1a088e913ee180c2fe83bd162a29824fbc34113ee28be24f8c8501be0ef24fbc341082208fc051851105ee077409486fd1646056a474c48509262b6a46cc20d0f21227e1b08ae88e43512c4f6471797ea300a385c4ad0a5a03ac1ed459f9c22510c05e456b8bb2260a1bfc53d13f50dd671f899286530d9c38b431f89ee27ea11bc389070e0bda119c9cb0a7a2eda0dec159063e0582049cba1113d018e11b809300c606f428886fd092e17ac1b7864d0c7a2b5434f87f90f3e27dc47441bd84920dd409481bd0a221924332837f06520c740af815b046601d40868e3d0b550dfe28885ad0b5e18cc2b6856b087e33ea1bac51105ee199411f82b90b5a34ec1bf4063846e024c1ba8062891726ec29c89bc86eb17f428882f70dfa436c09480a706ea320411e859f0916382c39084708917144403a83f508a50dd620a8375287e18dc3858e2280c708dc04988d90156122c11e85110cca28bc2d586330ad60dfc031870b19f61a5469d8e1d045238f485c816f157528be11b809311b2125c09480ab091608f42888415088e10fc5bc8159252e4b224fbc4f513ed23a62ed8a2e8917199424548d98cca0bdc11f848b8b5a16bc4b484110c660cfc099848a8fc7007c230472187da0f72031c6330fc6018a245d2cf087e134a238c6491c163a1a208c665082109e614785ab088e09e217bc49305eb126c05e4279888a)) (q (ReplayFast.packedGroup 6 0x2a9a486c669005e104631e8410912b19a411c802f024a16f499d821125b60f7c02b863d082610422dec5e30bb629aa209c63d0d061cdc9c88e98882328d4927890c863f18f4639837713be21a446b4239824a243c4f0897524fa2632092c1290472179c0928531063e0f5e33988270762104a1b6c39119863e3218fc129047204942c9894b0b7a192429888bf14c21044639831f1275049611c85e702520db42b2933b0ce6209c97e83d7024a015c3268669069200b41088b79236a05d419d84eb0cde1f5c3aac72f1a364e449f3412584720db41eb86730252159497e85e7104e00b4705933b25b6295c3aa85fb0bfa015c1c894310bd619a41a485e7104e19cc5bc88950de6132419d81251c2a02f4480c0d30531225634a84d109d62dfa3aac0570bce1d521ebc239157a13dc27f89f886db0db42c983d685672b54159837724c62d42437cf9f086239821ebc5bd14c231cc50684ff11290db611c8129002a0f5a11cc12900ae2c8c2f292db2676240458887270bf617f4984906d0bca209c02b92db26761c9c2fd85eb07f20f7c334802f0c7a0db4a0b8ae90a62389c56a836f14ca08e40dc886e86db0e441b694250d752c464a5890095d313dc4bc924f11b5252e361812892032c8c58884ff09ee19a496d83df005e2404574894a96232c8c326933b04222c4459192db0cd20f7c01780570c7a25bc92788d096232c447fd4b5b9c4e05e2591c12916462db45248b5a96db16f459184330c7a25fc92788e0964716f4591897f142e265c2ee8ac0964716f45304ae98c7a493a20cc0850206000a094c419267608440948ae916462762574c057178d04a620c8b6d2676084496d85e500ae04a427e84f10e4e1fd45928d53158d225e3968739206d04a602b8b6d08322ba499d821125b60f7c334802f0bca191c44b87270bd6015c326866f0faa3fcc3eb877f0d3e22fc2958128912f015c32690c117fe1f5c30b872f0602233c4c58987112e26525e3c98f1a8a269234fccc30d3d113e5e38617089d2f1e3c890c1255628c25bfccc315a92db6574841925b619a401785e50c8e015c1b382e119c641cc2fd85fd07260a640f188bf290240cc62e86dd19820e140ac8e250a392c8e27b89e8962335145184ae9a82610622bac1c11fe1106620c892f0aea2af42c98ae914c12af61b38a2e8aeb16f44ec892f1622015c2de89a30cd20d4433f85e70c9a19bc3eb872f0aea2af4669816d0bd6226c71880190c0d2af62de8b6d157a2e9c251855b11dd15d62de80570aea370a588c92f00ae19a42de835106c628ba574c89518e529be06e8e8c912b43043ea8cd309060ddc3f0875d0e721f5c397899710724e4452d8ef7112a0e7c0d6910894c3015c4d64a2f8bce338c00482e10bfa2dbc1dd81dd14c1243e02b89a30b7a26b2485c565104e1624626823d00c523b61b586f2865b47f4196404b8096013c0d448eb8aca4a1c1e58c4c8fdf178c2ed8a6280c70fc403145a58aae4cda238d3d31bb9106e8398160874f17a4485432d84860adc14a4191874e1a5a070c319065a0572031c56507f211c202bc057092e015c03185e501c214c441383b1032219cc209ce0b077b2de452c43b180360fe41d88b108323015c3348063005e1794070853103220ef41ef93bb1c4e0ec21dec63d0672235c92789748763209c32385890c6618b431387ee83231794413866525b64cec2b2917682530ef425f40e180ae03843348063005e06442f2867321d6127424a81290c0e04ac1108ce7076240cc9758cbf053250cc1b183da876317942c486271d0a43cc0938a2e825719cc64485908253015c24a849d01c219a4031802f032206642f286730ece191c1658e150252088448c82852832106c6c78e550842104c0958c5d27bd04ae03185890c6a189c742812b25322b5486089a10fc20ec42d2412980ae12540708e15093a19a4031802f032206642f286730ece162c31a862702520cfc1c5918883330d04004419180c6179487586730c8e4b6c2b29033178e450c1e593891d4606640c8839328660f6a0c8c06325b60f2c3018ea281c3018c2f280e103210ce631e85bb1302493c471419180c6179402b8669005e504c5e385690ece189c31a833911da181c24e86c5066e18b420f88eb00c617948758647277608449fe8413032123b60318669005e504c47688eb87be104c47548ed80c6015c334802f28262f1c19c841f27760844521841311da06460a0819091db018c02b9413178e0ce42f285690ece003c15c849d092a369a209c4130b7613dc4fe419193421e440c88a312766040c47643398bca15a43b386270c6a0ce419f93c907560ae424e82e681c300ac00f82230d99018670d8e850b11015e030805700c6038420ec3f3252d0386070821100c2018c02b8a6f14ba19cc1108029121e38b41068d1b083a26f429d8d1b0a7a10745bf4a6f841a19342e68ffb14621074527c5e312e10646326879126c228c2070c06300ae01842f2859107e6083432680e10b1615a433787df0f3a05a4225844d021607140c8818f0a9a2aec9d48ffa8ecf090c9f8925e81c317942c88af31c35018602b80630bca0184051c3f30a222c8a030c20d00ae124c03180570146018452e80e107be1d9c24d844d08964b249fb49f787260a6249ec5391037176c60f47678c9a19bc3eb877f01f2) (q (ReplayFast.packedGroup 6 0xd2411c836d04ca100c07e839107323ddc72d8f9108960a9c66e8f8688070db469d84930936125c1b585e704ca108c2068229050200ac17c81fd0806009496780bd1ef639847cb829f19b9108e1b5801d00962aa48628e8c8473099402b829518c24b3c2d793bf088e083411c42b38c9a0acc2bb8ffa8567015c159441989e22d021b6c44719e216ba058c06b093602c4249806a8533176c631428586ce179c5b885ca8467385413d80248163025403580b114ba08cc142849705320c7c1b7820d00ae01ac04a86690692297401484230ce6091456a81750412165c2ca8f4e863f0d8c014801b06da38da14cc06b092e083402b806b012a125c33483490722297401484230ce6091400d80fd15aa509c2f5820909660a6469d91330a510a6652e81711c290a160358497016201ac04a8a5d0036023c02b82330bce0a141b1831f05320db612b816f01790c7e0b78e14850b19a41a492db089608341b6423394ba006c33985e706ce0b84671808f053232fca0a816f0b3d02c603580b1092e16aa058c06b092e10640358095050a179c11980b11c2a02f412b841284733eac7bd8f971cc20a9c66e40b180d6025414284190466015c334820d069202c422781c1283502c62f580b113f215040b98a0281631934106866f0faa3fcc3eb877f0a7a272c8308239063e02c2227c23300ae0254035844507ad08ce106866900ae0d2404a85e700d603f41cc8ad50bd608cc16592cf18c20a540fe8aa8846703f4106864d0cde1f843ae839f0466236220cc06b012a0a1424b820d145d0a1602b866906ce0d8c24b834901fa0e441068ad51f1a43042f587e1155e1d74165828508960e7c79c8f870af22742207c6230c610f5ea3785af18c200921ccc05701fa15c2164d33318450826104853b26290a3e9bf93f508a5025603584970732025403582c909d60a3c70483f3015215a43e393ba851f455c1474399841a0b221aacb5309f62ce2164c64d0f220b242f1898283d3176c47241298c5a324c83992a6812b01ac24b806b03d20e6404a8c450252173402b839122ae19a411280fd06923ce42c180fd09ea18f4341875d0a960e844e5412980d607a404a85cd00ae04a41aa439980d607a4622892e86ab0da429a9297022607946e481a886731794323903e865f059c17b41e980d6125c106832f26764b6c10883df089d04a605680ab015e07a41cc840e82030fa492740fd80ae330a058c05711a102562c9806b0252311424992db26762ad41ef83f7012a08442d48223232a07d46818057016203f40808a27193628a2080c63d02024ecc89c41018202326c478410185d639dc1d884f11516176c54140fd946e28e4278844e816315bc035842500ae17043d983390c7a0d544cd88cf1032263c04280b10006115c07e81010d450d5631e93910e6e410c1aa841911ca17743e54355a7661a0a19cc8d1130e10644d24129a2ae0d5427581290672194c31e88cd12fe25b44c187cb0fce0bac2ad9043060651d435580f912ee44a4971897a86ab04a478c833980ae25ba094c05706aa19a41a4806b025237cc19c83d7132e125c2c043d780ae0d54334834900d604a46f9833924fa125c2ba4339844a015c4688987135a085c0428eac82533c64035833902510d561eb835500d6125c2ba8581a4fa249c5064575932a13d44c843d79e320d560358129067218f4341874d0f961e94821805709d60f5c11c88d1130e26b410b855b06aa2eec1808581060e267c12582e907be03e41b0835f09a62ee42ba43d780ae261c54389ac867318f43e587810f4a089402b8339047214446f988d1130e26b410b80851d5d0ce602b831f1c723b6c488431f80ae261c4d683e90d4108e602b89a48253015c4d841258fce1fe43dc92c680d701ac650831f025208e409289e50bb60f5c298833887af04945d08ac0867318f43e59215208618cc9c882111ed50c7e0358ca100d619a437a8129063e179c19c853107ae08e219cc06b136d0c7e035831f08660ce218fc06b063e194c2dd806b143626042ee895a863f16ec02b89ae82530c7c09446f5805e08d2094c06b0dea04a498c46f580d63282094c12911ae04944f282eb0bb651d2209cb7105290ec60818714825304a418fc669005e08e60358234825301ac650806b263201ac02b85bb09fa26bc329866f0fae1cbc73b88e2824b015c4d1406b824a04a411c853500d6192445f4125824a19a402b8129047214d403583510aca17a433983b12876209c1088e2909d60c7c3298d450e523fea11cc06b04721594094867325fa382c2f48827077a01ac11c8057024a1594a1d821108262cbc59486f51649104e209899b0bb63a62209cba11a89033e06782988823240498d431f965e2a7ca368afe8473015c094812500d608e433485e706a20d8c33f86bb0822301c18f44118ca6049403580570cd2179c094835106c619fc35d863d19c617ac2fd8c8517da1b747f99328847319a42f3835106c619fc35d8b290a763344593406b824a04a411c85bd2676084496d83f907be1794334802f00ae01ac20884130a621c9c2f5822303fa23ac314863d0fce48547f990611565104e2de84128823015c208406b8472049409485bd2676084496d83df0bca192402b863d112a14c492d806b1219243e385912880d71f9c34187430e6e4e444cd8a2500d6) (ReplayFast.packedGroup 6 0x1e7408a85e30bae2a4c47b93a7039a29e40f585bd09fe100a12ac63d209e298a08bcbe50cd903f603391570229035633687d904a9019e32980010cda1f5c3978423133603542c0842300ce239206ac1170ca60354000866d0fae1cbc211899b244a03e492882eb0cd21924286853114b2135c25083df089e194c000866d0fae1d1431e80fd0f9a22fc2b98c53172503f600080fc822f0004211899b0ca619b43eb872f05f2045c2c0ce7713e5105681d829c822f108c0338653000219b43eb899b05f2045c2f4925104221dfc4ae894509f616044a742f9822e17a432980d5000219b43eb872f0846266c91280f924a2084403381eb11ca284432980010cda1f7c3ce81cd17ea15320f5c51107e6163c31984d2822f019c211899b0ca6000433687d70e5e04542ef811712c639dc61641178846019c06a81150bbe258c6318c49039a13d40f585391726490462c40d585f2045c2f48067084624ac32980010cd2266c17592e901f2040c5da8349230a035217cc42323de2f4a08bc42317ae177c08a40678b52194c000866d0fae1d14033842318a644fc3bf836b0cd2045428485df0bae2e4c35d849702da045c603833d18b10456329811480cf019c2f484150ca616a4000866d0fae108c31e859f188613c417c899a8b3f17a432980010cda1f5c3f0875d0efe1d141b584fb133649441088aef0b3e16045c2816d187516062518581253d019e32980010cda1f5c3bf84150846019c2d585ba80cf310c0338c628b77194c00087d323da312220ac4230b761054613853d1829105633484148b77108c00088f50b57177c86745a9884619a45e085a90a12125c5248bd7176a2f84329800110cd16a621185a58a7a2f4a2cfc4fb094a4ed42c0c8ef07be15f62ab858e8aeb40ec72745718bba4d7a284c497005d12a652e802e88fb11f427e84f715a111f656384f1158911ce5b584f716e9115e334844f8a120d2406a4025822600945bc441b88b211ca17cc2eb089d0356298850d09ae0be406a841a85f31434764816102ba12c40ef812c804b0be412c80250645108e0008422889f1dfc251929f0b4a1f32211c5db09d110661b687d686e34e444c183711385045e2ef8c2c821f045c0878e84882b14d4017805514ba0fcc33982211265103605a8fa68807153454942ad8bba0ab21ebc5dd0f3d0ed612c92808733107c1ea84ce86db190c9bc43518cfe3a6a197c6431ac50ace3348350852713ec3074235846a355a13fc0c10da509f62b6870c80df195c03742738c8609ca12ac63f0f95092602c90a68483176454c4071806a01c211cc3671615081e21893d6840b0adc3b041f585960ed20edc0cb16cd06ae321934482c7179c35d41298e16048e23080b923190456000849081fb18f43e584910f4a183432886530afa2d0a07ac0f508322cd207ac4fb09ea2cc2058c0f91b5d025627d93aa80d74e9c4b14001812a01ac05885e7014601ac24b80010b5501561f993ba800301ac04a80b100020dac29a80550c5e39c202ac5e720c5000602a806b093602c404a85e7187a00041b382e119c6100c00e808f0651000602a806b092602542c98265084a015c334834901fa0e4400082db0c0638547c881ab01ea3d2c2d78115088e4dfc79c8e5b1f16459413d847d1d9a3db4060812281eb31841208f6d005607d48998f8b08fa03d208acf910e3e3d2c7c38579248d000602b8055012a0e4405885e700d630f407e86690692126c2c98265084a3ddc08a8ce71d9a03140008695155e09fc2f58f6d06da0a842758129045207d40fe8d171e9504a61fa804f09ad00066738f770bce0994209840d18c20114000411580ae015404a83910162179c03580fd0cd20d247bb849b0b26099421281150d2a2abc2f5836d09d604a48a885c705263b340fa8205018a3d2c1518d16825300741fa85c70636135a08acf7704ca104c14e8c61019a00060008f4a80ab01ac249849b092e02c404a867f022a3a6c02a41158bce167c1c181dd0db9015604a806b092602c402b86690692058c16d86031c2a0f5c0948415088a4efc2238969004a08cc13e825900aa382c67d4055822a01520b1c3630926126c2f38c3d0826095c12c81db04520114027816283b7179c24d8493053a0c6c06681638a22518c0b0412998c209041038024816302c404a806b00ae126c249812919c6079436e8383058e4372094c06b092e025411c8a5d0052124c23080570cd20d240948163041a01ac04a8a5d0bd601ac02b84930936025432690f3063e19bc3ea8ff30d3d058e04a823900d602c452e84930492058c70a4129825219cc32384970bce109402b85930aca4b6c99d947720e6112c3188e0104aa180c0ed820d1f3e3e947308f7b1b4a3d4a12ac5e700ae1c9a11cc06b092e02c404a85e7047200240f286dd041a2dba11cc06b092e08e42d5424984aa025211cc66900ae0d240358493092e0254058836b0472006470a860304921814297820d0566462c967896904660e62159d0db0b2619a402b834900d610940b280fd07220e641b68f8b1e721114225847d1f123e1c1e48579095108e604a806b016208e42fe832f0565100ea0a8aa886db03f456a42b380d6125c1068095016201ac15982388003000472d42b380d617ac24b80570c9a19bc3eb82b30ea908e624b820d0bce0dac24b80570cd2)))) (q (q (ReplayFast.packedGroup 6 0x3ca44c74335923a047c55542438bb6266c495811f176908de9dd83df0486000410e82368487125c0008355066a090a1aac92711e9090e3268243046d0cd64a2935e846f193433587d70efe08da121c927092108de47a88b126be178c513929f145108b61b4834119bd043e319810f2855020e319862d17f1003e04a800f046e020a10ec93f11e9003e99d8095068217947b58af30ece003a06dc341035d020e04182e101b50456487912917720f3409440db81b6087436180db124e03f2041c669005e025408a933b0105045606d81150d86087607e8191a75213fc2de41158cd2036c5fb809501b613ac0f481f10d2a155206dc0db01eb19a401740dba676036a076c0ed0fb5036e07a82e1012a03d406d86c3000217942c88341022a0b940c883b3286e08b20c8d2f31f52132c4cf411b8bc6046a08ac361070246a4a1b8e3b266a0cd206dc0f505c24eec08a9033275e03d404a82dd0486036a08ac0f5012a46a48ec93af0b3d03d699d866901ea064404a83550107020c1a085e906ce0a540d781150b3e43b2041c5e906ce0a7410e86270726020a1aac35501e90dc63138f6a86ab299c3618a6504ab0004116c64d045a178c9af422d9ff608b49d440f58cd200bc04a80f504aa2c541aa903302ed0d56323858d0c6618b431a86271bba15fa12ac36107020eda10ed1a904b217a41b0838105e60cb4431833f02721b720f4c341246d072632686710fae1dfc49d411586ce0a7441883be81eb0d0404ac669012a064404a8371022a072499d80f500024edc1aa41c9812a07241b88115a67604542e541c9812a0724334819083934cec2f281e9039203d404a85cd0ca6000431e866d06aa4b443eb93b3149e24fc3bf893307be12ec12a41e98ca6000451884908393025429783710cfa0ce207ac09501ea0da41b8419180aa00ba08acce301f7122465f40f58bca191c8b993ca812b03f407d8bdf022a13c427e80fb012a2c9424b80f4823f040c0c84115822a025499d8001277a047a0c8d217266219aa08fc11f0fae19ac308864f0762244a08fc77f0d42234208ac095022a13f427d8a9f092e2a8a08ac99b0bb61e4204ac095022a1ca204ac1150002047c04a935e823f000408a92f726bd045608a80010ca60bac974810303d1046e2ed88f681f7015427480670002260c4d0933b002a2bc433687d7023613fc07d89a90a72269a08dc36d13c903ee3c8806709d20b5481d89831342176c0f4800126762bc433687d70e5e03ec9c89225007603e417587df0f3a1f5439c85e904ca191c2b7854d038a072436e92a5227e0dbc0c88ef7241207dc08d821d02b21bec26490cd140614e408f49a1936e00044d586530cda1f5c1b68a10930726dc2748067132a00549b444e9936e13a4000933b130613fc2de89a093074cec27489b700024ea44d044e9944a000499d8af10cd61f5c274836d130513a64db80010bc613a2512c00114624d7a4d0c4910c9e2682501cdaf141113a69af84e91fc126de3618066934313a45a984ff165925d64ba84ff2719267e6ee815692f70ad4760840903f125d657084f7159125763178d81015a098a4a5cb7312722e9c61c8c02928b16f41f193b2927729d4499c5e327663aa42ed8a8c925f12fc9d949278b7a13f49d941178c9a045a48ace8509692436473808513092406964815886ab0d549af48ef8bb6431a1aac355092123662f380ad05b60afc20944ed94f62a142768a94912b12949d8483387d220ca433c085150920661068a13140213b44fa47f1825a05623e9d31718d51f1e1f48c288f67305c618840917d51e963078c088ee318fc65546d38da631ba3b0c6510c9e311a3aac60d0b750d56327865306a9067e583819e8e4f49645e247158c7e514a12ec0b704ba520a386c35f29060e5a385cfaf085a3ec237ac4ef128d1bce2148f868dcb3ef42148fb48da72e541288a9a8d9f02ec9ae46ab9f7e3ee42188e6c8d47165c2ca8f5887bb18a431383dc8d3f19f4947466f8fa22c8472487a724a90ad615a837d16c22d7a21ec43d0ee219aa32bcde70d6918c669d85548c5f2bdc14a460f87ca0f8c61745c196260dcc1bb8b008b6f19f42db45bb8c7e4daa2d5c1ad212e1b3a2d4c9a11f8a4b74246459f8bca15a42c7446988d23ea22c0c5810b2e16647d145819e9e16547ab425b8582096a26bc7f1141d115e26b8ccf0856115a2bec27b278915ce01980310005075606381d489af39f472b85c91d0512367e28e7288d34aec73144579fb63f4c2e48f72889f02ec888440d9f463d5c2cc8fac85f319f429786f280cf0be407e85d700ce07ac58f8371122a266c000914b0fae1cbc3a28a8f161a19fc3bf86690bc628fc1b186bb06922cec0818ae508d21032211c5df11e9100e2ef80fc86e307ac03382f900022d1c5248b3b09e219c43eb877f169e125c59742f983d6019c8a641eb8bb603f600088f480cf108c4cd80010ca60bac974806701fa239408189f281fb108c4cd82eb0002194c97480f903d6115c07e40678846019c4cd865300020be433687d70fc21cbc3a2875d06e203f40f586470dca045217cc42300ce00048f98a6284ab15f424641eb83d6108c033899b0ca6000433687d70e5e1f843ae874506e227520f5c42300ce03f44cd8653000219b43ec82eb25d203e43eb872f272208442e682550fbe) (ReplayFast.packedGroup 6 0x19fc529823d0769035606a811726bd097e2e6825e924f0224033491d923a14cc627867f06ca4ac472281e70095248620f85a8923b1734627491587d24132487c391014d242e3218eee840f0324151820686b70d6c8e34013a19a4324273847f00260232320c63f0c8123f638084d291f329c40bb425d84ba05e247bd1ff060d23c623f8f4e91a3015c7fc43a797aa14f45e1410b8bd2199492992c10aca110c08583a68b1f163c44f91a6821f0fcc0878588916347f4949835e8b1f17a42b4821f0b1d227e31992fd1c15033e0678412864735ac1918a5890c728042a08a0a8147179405148338cca4b6c99d88eb00a645c2101c4ad0cfa192457c820290630af483c8588903713e497047f595b6043a3eec643132d1906320864315ad0f6631f83d88fb7040c4fa47d594f6040c47c466f8c7e19ba232d26b08c909e61b4838904f11e4631f88328b7717842dd476f89de1d820fdc2f3070251940fd45bb842e16ea3b0c4a30cb62b621d7c0b7075d1d5644f8e80811300040444747a1620ee223ac62526150ace015930c81130ef42b780890c9214d403587411bde0a4e1708015222e465c1b8408980d60844044914b0fae1e8c961829281131d1c17083bd06e201ac108856f06d214cc0f6804b0652125c03f8089092a0e0c23a82b28e8f15bc3a0c22500d51c5e75d859b1dbd1bee7db859b1eb51aee2ac81aa860b0bac18241f183e21b72350c53d1291193e01481788b4b194c3a3854c877b00042ef854d04220ef22bfc761092115362a6805711ea178c2ed864f012a01ac2bf8bd70bae1a844b185a505311a862bf809526e62a42327c5db0c9e19fc2eb857f012a1ca4624915712c643941b186bb1859193e32685db0a9a193c02b857f012a19b4394866b8c1a2e4a327c57f00d602545eb460d8fae1d1454745a5839a000438985a5172504a609491788b4b0d8c326914b12c21f5c16586e9192a0a722cfc103060e15ec572457f876e1536035806681ab18f406a860d241913a66a19064897730f4485447d8d2623f2239c63f214904ae2f4812a82031904080428585c20a12130c67d04c101c621b8070847306a4075919680d70004035411789d63a4a035c11700d60b842f381e50dba0dbc8a28ff880d719346c6811707e208e403580150c9a124404a82990bb648f2035c64d1b1a193404a84910532176c0358c2c8877177c4a64239822e0b540f886dd093a12540478383003a08e2149ca11052627ca1f8c0010e5223d21dec75509210ede02b8422822f000408b43b3a44e4aa208bc095022d0dc60f28006865b036498d42f9803a09120e4c3690d3d045623984f127b903d61b582f8812b4cec007c11501ea072452e8af31ed617a40078095043a189c31a836b065a049c19f9189076508760b48a5c839303d402a93bb06e203d41fb83df022a00047b58af30c6a189c1db821d03910ede323816b122903d607a8114876743b414a4371822a19a428442378bb60d52094c04912b9045608a8129046e0154000864d1b3a0d569a98716822b003c000914b0fae1d1411b80550252191c47a853109d6178c2ed899b06e222fc08a835509ee15045fe4355876e0d521b8d33d0b7904a6000864d0cd61f5c3a2823700aa003c1b8856707660ef447a843b0bb60f7c4cd83f1076e15048d881291b5d0ef61d983710ace15a400780010c9a19ac11b84bb08fa0ef225dc3b306e2159c2b4800f00021934335823707f212ea1b8c5e50b1e0ecc1ef800f00021934335823700aa0dc447a843b8fc21d743ee876f0fae1d142ed899b12960fc41db84e908762a3c5c743f18bb616941aa43718bca163c1d9823707e20dc497e800f0002193433583630c5e096425dc02d02ea0ef69af87df0f3a176c1de91b10a82253c5fd8c42876708dc1b880010c9a191c29888bf11ea08dc2988001001e0ecc28684ba89d31f5c3a28a8f172d0ede54783b6897719ac3f0875d0bb60ef43a0914e877b0d542a08bca8767143408a4371801e0004326866b0fbe1e7411b83b31ed60ef41b8935e88fb2de46d743bd8ace15a431983bc86e34ea429e837087671fbc47a43718bc623c45fd8a7e8487176c60a42378c9a000431e82370cda1f5c12188f507660dc427a9394876713ec27885db1885090e3268001046e19b43eb863d048629d41b885db19910dc69bc8c1484871934000866d0fae1dfc53a8243277a4a7a121c5db1336047c4a742378c9a08dc2f4800f0002191c121866d0fc21d741b8847d076613ac29584bb0e82125c23944bb892e1fd223ec3630b6e0ece25d88f486e3090c278864d0002003c33687e10eba1f5c275823706e20ecc47a83b70e821a542f4800122fa0b2c14a849704963ca423e43b78bb62e121d9c35524450dc612184f1277608dc2f48363076e0b2c579832d0c8e16dc04a82f30c9a003c000866d11ea1f843ae8355073e0dbc1b88e9e86ab176c5e0424384864eea19ac5db1241090e11b83b306c600040078335046e0ecc1b1864d000219ac3f0875d001e29d412184e9046e45f4165839315fa0d52274c5db16f50cd632683df0cd61f5c3bf874514ea12fc94f82430c2e293419a43b3a7760004326866b0fae191c11b85e90b6e1e443bf83df076612ee40d863d0a82304c60688e918290ede14e849d1c390ece754929f15be047c4a443558002)) (q (ReplayFast.packedGroup 6 0x11fc02f80491de200c40d880c3030634340e9829f0dee3a2c86c81bf1e06139c370414381c60232098c4dd09ce09fc7a940e982a2393a024c1311e9e121c236902b02623d3c0c68143009203a41ea918f023111b624b80e8881700dc0e74131831a3d340a18f5301d2152421381310972102c78193d500261e22205c131031a050c5dc8049266904c601880491b023ad420381311e0623c4205413182863d4c0c68f4d084e04c47278b3f0d6e432458d440b8092050c7a9818d1e9a109c074854909c235a43b4878d0a0e15340758eec834b07047a5419789ba29020c6d3bf1e9e050c7a990731c9e10bc8398e4f00920e4c75a93bf1e9e014459f86bd0f1a063425c92ca831b050c7a980e90a9213742814143831a050c0cb87631e99065e0cb8eb5090206340a18a7c832f00c40248d80831b050c024818d1e9a132c62e418d81d2154c790814b1c9e031c7a7842b006e28fc03641438a2e03a2024cd951b2603a40a18eb5006201246d84147a0e6393a0a1c197031a3c840a18e4f028e3d3407485331b2a102c7a984cb08960692205c181277e3d3c2178b3f0d7a1be47ee4143828e3d34018814b089a04c40a187fe834b4ac41fd4147828e0304061846d1c9d051e07481471ea60694781814b0302152472785531e42102c37b85a3a23a131e65b8f54834b225c0a3c1471e0606040c68f210262294a0cac49714f9051e0a3876916363d3c235937f1ea1051e0c080e90a921be4205818d1e4103a626380e91e42051c33d88191ea503a67aa81a51d6a06540c086771e9a03a42128a571e9e0f0c52c8f530296393c59f87cf0d6e099486491b91eae180c2d18f4894b313ac33d84c71031295e0c08445088e3d4c529c32b1c9d06960d28195898e065408c9132912f04d47a941a5809247246968d931b2a06920cacf510cee3d340ca8049121906567a884c7259619dc7a6846b032a3ad233bc0e9084a112c226843f1ea6393c7a786771e0613849fa8f510d723ad40ca83928cef4fd47a880e9087e3d3c2268e4f08963d4c212867707263ad426e86b88cef03a40978f21087e3d3c7a8844d1c9e112c7a984250302137452c8fdc81d319dc074814b14a6131c08c81351e0634e47a7924509ce276a33bca531e9a065475a803108d629c45288e8b1ea109361758897244903a67a984c717ee19a47a98a531e9a00c452b8f210a9609345828f4f083e108433b801f0172198c03b80e894af050c0978e4f1e0610d426f89da94a700c40288a531e9e29847a984dd14ad29860a58e4f026a3c0c5298f4f1eaa139c21889da94b3424c8014a5793b610bc52b4a53898e014469347ffa5e6057a263c4c71e9a1ffc7a8803102263604486c46b1d691ffe0188485093e384c26384eb1772436a263d3f500621ffc26584cd098e01447aa80011b26365433d8a530c021a5c8a8810d02263ad41ed90ab1219295e03b8e4e94a73d5433d85af0b02000450e4a41885e1ae248ec42f09c21ae68dd8b3e8b874efc7a745a384d209b47a3891d1e6511b60a18f208543164c00085c284ff04fc781403181a6036475a8e4f1a9a0364727803105424efc13f42a19c9e3d3c147c4311ea909fe7a680bf886e3d52018c0dd1e4206c413f80d900620a3c06f8f4901b2393c01882a104fe447402c80bf08da3d1c4788cb488db02bc23193f51f022ee47a6834d0bd25062150c27f14fa0364147403181a63ad47a880311e9e0a8421f82cc85433d4401882a11e9d00c635b90c900623d5c9cc859324e90a8613f849d1ea600c47ab91db13b6168c33b89df09ea279a13fc27f05423d42166c46b1e9909fe06f8f4901a63ad406e8f2101b2393c0188f5704fe3bc466d8a408543037479080311eae06c405f80df1e92034c75a80d91c9e09fc7788a41088a1af437c86b700b202ac01082a505423d2c7a382cd03a2060407591e2859b037c7a482a51de213ac06c8e4f01a63ad46c882cd193e11ac23688691e9a2c8424e84cb17c509fe35c9107030630745ed827f1e66099483e8f4694833d3c51fc6b7002604d4781403181ba3c840d880d31d6a0364727848301be3d240188f4d00b2477c88e845f1ea912062358f5080634efc7a7848101be3d2415380d91c9e034c75a803100f202fc12480dd03623c8251ccd2b235928de6848d070d2d16ae2d586d09117190c341874d243e084414b8d490596092c4454a3597221a5a4b5cce3091243ca087c10f005d245e2f186430f9522b60c99116809707b4299836905aa012c19446c986ee268a167c91702062cf213ac96b1af5093626e842716361da43c6850684271b24236847b00fa030c5ed88ad03a2084c12682cf04e9222e2f38da2863b0c7444547d58faa28ca517c225280a3612514c04b0445289e0008ff8944b00a433f867d2202465c0534a03842202523d5c6830f5612421a1c54113b507ee331834303f64162162c5650cc2313479180bb058a40ac991459f8efe1cbc2cf8f66936f084403549a1929206ba193c37d064d267e33286470cfe018c1798dac93070004928496389ba139c78d49618a262c124aec74d151d252e1108e8892930d240f786dc928b088410f802c8ae715cc036448f891e290249fc5e5126524ee7b084df1e09081e23f820692674d04899492b93ae0dcc4e243b58dba0d9c067423d80be01f423c90fe822f) (q (ReplayFast.packedGroup 6 0x7fc71a40e9930e25bc10b89ac818350146b84033802200cc50e40bf928a0252056c8e91335026e02983ff0a1e31f204cc5f121723862048d25325821c440298d26811b0dcc46840498abe17b4024408780023a3a038c985143e2714a0293c7133901262ee825105e20c9a020ca1d161e00c201cc039006743a42064031a84e3e3a010c0ad05765182008c01100823d32008c0491de200cc7a984bd0072393c0088f51078a3d540388f3300423c84018846b1d6a063c6734033810e111401940878066021c815801f00823d340088f510062364c6ca846b01363ad2043c487006501069df8032807341cc7a680111ea200cc223903b121900ce0108f21007204dc0108f211c9e00cc7a7842f00823d4a019c0491de200cc04380111ea23d3ca2a9002810f3d3c04880211e42010609d8038807f0d74876403980923bc478180e300223d447a7847900723d342358eb5007e4914046403d807a35a43b4876d204e1b046cc86e0807f008479080410fed00e67818f4f00723ad40da80211e4200fc72781511ea613840248ef100223d4437086e70eda0304801403f80223d4401f891d1ea500fe0088f5100423c842258553010e0a3c35c403980423c840c78392804306c40088f5100923bc40108f4d007a00e401f8099084a11442228e4f1e9e031c036911d0479026e8e48291011e45449e54099807200847a680111ea211ec0d8807d01363ad405f80991c9e01642d190fe817f031c2ba409b80423d340088480813300fc0088f5120763ad409f8106807f3d4c0108f4d0132056c01f80e913b502660088f5100fa00847a6847b036200e404d8e4f00923bc425e83c5084a111c1988f4e807f06fc0088d931b2a13748da8f4f090e34e421083d5237e4e2423881ba807300c401c803f1c9e026409894111e9d026622384511e9e024626e8f52807f00847a680bf004201a414f80491e9a0714018803f1e9e121c05e81bf02ad00fe0248ef1007a026403686b700223d4423d84071bee004c781803f1e92180c2c08f54807302640108f4d0072393c04880bf13b502460248ef100423d3401e80111ea211ec212806d0d6e1af4864878d1ad23d3c2228f530a96472a01cc0111ea200847a683c500923bc401c8425088e11447a78cfd1ea500e601c8f03007e3d2414f80211e9a06fc3528f4f13b6109c09f8f52807f00c415282a71e961b147ab403980223d440108f4d00923bc4550803f1c9e00e475a903b00923bc407180111ea211ec2128447011a3d3a01fd0270d7a026401084c71e99008601090731c9e3d5421885c28043059c0a38f53012206fc01f80111ea211ec0d880491de200c402c8033018e01b435b86bd21921d7c01086f9053e074c05e8489090e3d5c7a783c920064e6429c85ef08b902460a38f53089602444ed414782ce06c40248ef10a96051c01981cf223e3f2a0b3c0491de206040c183931d69056e02481c502b503a62198f54818310b47aa409b80b210d406390a10815025e3f281db0e4500fe09f8e4e802300fc790809719b6004201fc0491de2026c7a6803d012e00c46c98d9501823ad424288c90b6a3d3c21284511eaa059c7ab80e9007d059e242860103420692074d4551c9d030603c809700923bc409d8f0301c606d4719829f02ce3d3c47884e723020304074416799b6025a046c08d09ce0426373876d1ad1026e04b8213090a112c0844097812e3ad40188485013606040d2409b831a025c75a8f530136059c0dc80cd07263c84727832b1e99026e0c68525009244a46ca8031012e3ad47a98ef10136023c6f9839319ce006c7a6854d02ee12f44a3836328d1026e04b8eb5090a3d4c0c78f2108c2152c0248ef107820f341e98f4d1e9e12f421384dd0135063604b8eb5090a3d4c0248ef11f7649cc8188467031e3d347a783c11e4212f42138330812f063404b8f20831b11540ca8b65009209a40c68f4c84d33d4c09b8f031e9e01247788253a13640a458d409788aa06540248ef11ea6030c0d881830a96074c0c686f71e9a43ec58d8096832b393c0608f5100923bc47278033006212140ca849f084a01b435b90c927ea3d4c7a68b1b26fe3d3a0cac4851c9e4c247a980491de200cc7a6843500da1adc8648b1b032a3d3a109c44114f9042600885b51e41041e7818039059a024678193bf1af1021e01882911af100e60d680491de2038c02d8183007201f46c88aa10dbe436481386d90dee0424083846b09723d34023844d07fa0f0410986a680233d3c24280311b2636540438e4f08a2127c0088eb50082024471880cc810f3d3c24280491de200c406382690d6e1af486486f9010e06040c18eb5034b1f8c0474087806209fc7a68f55007e3d5c30181b104a63d247458087034909fe24280310896127c2a48d8a84d3031c0248ef100663d3c147806c84a70aec1638f49010e3d2a0c6c3cd008e113471740c58a3e404204bcb651e9d021e0658d3c802311fc242854900923bc4018807f00720634790855303723a347a9829f09ba004404b81b7036a3d2c78182bf1c2e03c47a38f4904d20314043818102ee0d2c09b8e4f085e15cc35b870f2192357c12940c59ea61b1c87d8b1b08d900467a98079090a09fc0628f490022385c7ab869d1e9511b69fa8f4c84ff137423f805f21fe151c87d851f163640447a6418d80f2) (ReplayFast.packedGroup 6 0x26f2194c6dd0652420404743c99336000496143c58ab216ea1e0c7d9000219b21c2c643052e487c34182cb04221d347e68294857b013c15e43718bb203f21adc3f30b1d0d5e2f192d8869710d420543438ada24d2197c1c106b5092630e906f0d0a1a243438bad14520a1c8c181c10cfa2ea201ac03504910c9e33284ba864713ac24642b18a321c220e5c26d04de062a0e3c1c7064646645ce41c793b62edc19789c711ae0c8c41288291756268c364898d068627640818e77265a0934396872f038e072c7f9875720c20e7c24182b1211637f41934343931a0cbc4e383231756268c28c8531068644bc99643438646146407c912906862772197c323065e14645ce432f920a0c8a193c04f13c10c8e4c68323042227942ed89e700020bea191c9e70646019c04a83b713c10c8e4f3898d00d608444f28001062f176c17dc63d0f550b162f282c485e34d4469d42cd9bde05e215fc64d00ae3672018c2850bd20afc01882c5a5b64cec38883cb05890afe4de89950e62189c32586611ed6084416682bf05e22c6215fc2bf14210b365a98c67057f176c54c4031857e0a144ca803106923f7c1668b5318822f4417d85131a8208441c88cff19190bee5a98c410cbe0a145e889bd0bd2265432189ed094629cc3ab87f9275a181c165917c859b0a144ca8fdf057e273c17d89ed059a196c32e8b40859b26f44ef85e91fbe4f444d58391062e190c2ab86131ed61624539821107be1cec63882cd0e6a13ac42789f8862f27e4251876f065e0f7c3968cb925150bee4ca93d1137a0afc14280310692144c6a0904504220e443258c710e5a1ce416682f196aa0b3e2f68a46859b0c4467f89f8857f0a144e783771355020e5a9837717a100c633982450bd2019c509867b0cea18ac3138f6b0b120afc0418031033e09ee68580fb84f603ec303408387221b3c1b18325010500c60188a0e857f110441842bd99c61224642896b0db90a160048285068e284a142c28519c617ac15e86dd06de289a15ec1dd1c850a1617082bd12d60dc46718489050a0b0405e81dd0fd61b7215ec0090cd225ac4a442bb8abe36e2155c5db2431043e2f2810e84a3085c2ad85dd05da0944638929d0e661a6c3df8e9c85232ee451e8dae851f015c8a5427f84221532134d05b046508f6366804d157508ce58282238bca4b6c388844107960b14960421586ce0b8420842138e2e3baa0f3c86712a1077e707842b1c09073e630907f052906ee4ae8682809f125c027852b0bca06ec49f8528837f28cc53d87d5042906ee25690ea82cf0e0c1c58066815b040c10a40838466181a029c3e313b5013e24b81bb009e189428685e50c4e16249d781db07be162c108864b0c8e088c718805309d600040418bb11336255c9778c1e810713ac00086710fae1dfc7548ffb0a82090a029c647009e18942f286270b1606ec28684970b124ebc0ed82231c62014c0418519069218ac87591bd25f60f7c10884eb143a02b447392ef184223a461941478bca04d6313907480a706ec2868519092e179402786270b1616248198052809f125c2f281bb0a1a013c2c481db275e0ff409a8a25010504d60dd84970bca013c09a81470a1a43ac28c850920de191c31c83170691051e0dd850d092e179402781352286029c87586470c7206ec28c83490bca162c108886305d213ac00086710fae1cbc1808146826b179402785890376143424b90330b161464029c1cf02ce00bc776933502ad013e0dd850d092e17943168569009e1b34029853311da088a029c5650ad217943b38497037618b402781cf00a6059c99a81570106191c31a8519069250740e0817b06ae3952041c50d0bca1b34323822306ce3952029c1bb0a1a179424b804f0d9a15a40b3814d00a606ec0a681350c5a191c31a850d092e013c6d68565057a0aac0df808300cd06fe0dd814d01f214342f284970d9a084428c84eb0f3206fc9768c2118661ecc22c8f9c837f06ec28c8a1d092e2b3c0dd850d0a32266c5768add15ce11641f184091f81014e9528222809f15942b48635037614640e781670bca006c02985910442013c3b38509266a05f40ab825d06ae0d8438240538376146424b802f0376146402984970a1a0f7c00d854f012a0aac2f290eb0c8e0f6c45f92fb256e06fc92641bb8bca06ec0ed8627208a06ec24b801f02ce15542988533039e077c9dd8a6d266a05620efc5e50376076c24b801f0aca107c0e7822100a616a42de80fd13cd076e99f858a837717940dd858902ce15542988497093a14cc62e9335080906ee0b38497039e155429985310bca1b343138567208a159420f85850b52276c4f380010376074e32880011b39073e24b81670bca191c0e7858b277618b431a8627008e4dbc6d641cf892e011424e8076837f256404290708377266c5f08be9023e24e20d2c2f31d3d06562f6899a831f0b3c552418d8d2a0d7c17d943482cf154c2f28933031a1794323901302ce1c0c2378606831b077c0f385e50d2a125c0c7893f031a191c5ad88bf1b9506362f285510aa6125c0c6818f8dfa24cc6e9418d8bca079c0ef8497064605e400d86cc815b02b457641678c8e17942db84950aa228d20adc3852521051e27581470fae4304573854115d9051e17982e90e8a2adc5268aab0a822ab2019c349006504c62c08cca820f))))) (q (q (q (ReplayFast.packedGroup 6 0x40b437686f10f7e0272053c363001602c403c8809111a176c2f39437110249e442c409f80162054058888f013e230c81686ed0f7e1bc403e807b1196176c04e409f809e231c31f800b102a01ec435809f1c56214a04fc86b014e2294324809f117614ac02788c700f622fc672887e814f002c40a842110d5027e2a088b2801b05ac254400b908a02c48cc800b0b9a208c04f800d10420d1403e807b1ede4d3c1b98f8a813f0034005807d00f2102c1c8803f013e21b41bb8ed71be2066c0ce807d00f64ac443d9157250621f204fc00d007e0e44205807d00f20dcc76b8df10336067403d91190e9a1a0c2eb8d1e807f221c29e8882801b002c006833910990036006837d1379003601f800d107e01e403d83530e921a6c3df809f1182177489282771c8e22f204fc03f0a7a01ec1a987490f7e1d34457807d00f6177404ec5d30c121a0a01fc00b08ba14f434e803e801b002c006803f00f614f432a8877210e220a006c09d0b264a2404f8cbb0019027e03c807b1792166c759869d22d63afa04ec00b0c8a01e489b8ffd1ffe4d3c12f90af016e05ac293820b0cc619840969289107e027404f869d1d6e166c76a409f9db23b8475384e70569027600590af0a5e44dc141819b1a3d00fe03e807b110e26f442688c12232177490785d0801b19140cd819d0e321a5a005c193014e059403c807d00f63b0c01f800b1dae4ffc3f5400b80fa059403c80a700161a74773400b814e01e403e8165007e2e8c76b84110fd23a9422e84e709be3b74771800b0a36476a005c07900fa0034005809d013e164c2d38eb9061636cc11d4193882200fc053816500fa01e403d8ec3017602e48774165807e10440538165032601e403d8ba31d7e01ec03c87e91d4240c45e484e708b9064e053807900f6331c01f84110c8a064c1c8832f0cc611920c9c079014e01ec762869d1d7d059601f8411215d00fe05a807d00f2029c03d8ec304b200fc76b816500fa01e434e84891dcd0596053807900fa01ec761835d1dae059433f841106d651a470a81931d963aac1ce88850a76221a22ec88306e621da22ad0151141108e2ed88b884c7176c30540a7833a45545d6867d0cfe32ec01f8263014e02ec23140b181622114194c519120902c60588329084614ec45d4423884614f44534423920a144c28d84eb00fa150444e805320910ca605882c5916a150445540b180f202c43228905058a265428d85131156224c4f687190392203c84c904b169d0b16162864506521c640e4841d8a7a202a194c3610e3250dc194841d0a7a227220ec90509d601e408190990dd61e04262919d0a36014a194c53d10bd0b1620e807d00f201ec1948995137a23044078fc30e921d2c3df86ef0baa449484c883f117a27b45c092a305890ca6194837d8a7a21da194c32906fa01f403d842326ce266a211c07b18d10df619492a300fa01ec634899b10aa0df48868973058a20fa194c4230cfa175c8ab82e126b20d9c9518ce308aa505400e83ff1b6e0ca222ac2e106ce4e742e544238bae108c1708ce30ce624cc0959415194e340a211c3390bba0d5e29e88ae867314f442540b18cfa02c440a852f10d6232c1ab887f1f861d243df91250672231a1abc0b102da2052058c86b00f2190c211885308aa1a0c3f692790de21de4452818906ae02c222ac5e310a5108e21080151149108603c92790bb6232a1abc3df00fa0d5a20ec64506d21c6434f44118a5e19f48aa4387870e246a206d02d10090ff61fe8994881719fc48742938a6a1924149410d821a0562202c64f1c6d0ffe8cd829c876b179c17083b4879b275c47381cd14250ece77e8d3686b7275c4738869142507661e68994800f0764003435599ea33dc34b42998cb6197c4d7423787664e920e9cc7d24ad011614e80451079045e1b4920a822718fc3ee40d5822601aa05fc0d5017e1b0c0434113809e0892043c00111ea02fc0278087081602fc06a804f010e019c29886490bb217745de8a81117e0a3c571860d1705021e04384f70ca2000433685db01aa02fc0898ba70fde0d6c52f4113817e03544cd85310c92177c0279157117e19aa06ac11301aa177c04340d5822613c406a81d31859044e06a800103d6108c62440d5809e02fe10680fd015302a449380bf09fe13d44ed80a30bb6312205fc0a9000226544d592510422025414c40a9800202a407c8113017e07ac4cd811704fe035208bc0f9000232b42ef80a31891035627a865111ee265205fc0a901f200041aa8975195a17642028095042216ca054c001022e02a411b8211017e0d541ff85d901aa153211bc0a9022e2654000829905f502a608b899509d6000404a821105f602a411b411789fe13d44ed8d2f09ea13fc4ed8001017e084420640bf817e13ac32480010a9a17346a383f50eaa104408b80d50afd02fe00080bf083a13fc27a89db0a9a0844697840d8842103417d442193363fdc571441d817e00044ca841b937a153410893ce817f02fc20d91570002021c06a89fa883702fc2758d4707be44a4000863d06d63a5403f84110fa2021c06a87771892106c61b4411881a13d414cc5df053110362ed840b8bbe312205fc4eb1da2000404a841d042225d417d8191096212bc05f440593c213fc1ffc8fb13c10ff689e89bc87ab177c34e8c8e87a71cdc30a43cd98e2) (ReplayFast.packedGroup 6 0x35d40688dc90b21087e52194790b2104562f2858b009e290c19640ed8d523364527935e80c7391c162933b043e15940768063050609f414787d70e5e31c408a86470cca1dfc180861705d212d496d83df097e4f62031c283106609f414787d70e5e159404a82110c8e199410f889f00c61a1c86b863880c7025410f829f042209f414787d70e5e227c8378062853f19a4141802e80c71594323866500c60a7c31c42c5850620ca14fc63705d2490c26a42838aca0a0c63683df04fa025410f80ed1e620a3c3eb872f04220c0417486170c8e19943bf863d0f3e02fc25f8243009e12d449e89ec85070a0c13e828f0fae1cbc04a82110602184430b877f017e4b6c1ef892f12b50a0e14787d70e5e0254108827d060e03e461e86910f6d09f615f899a84ef13fc4f640ed8442025204bc64701d9002e005809684d7002c6984035801600d2134c00b221106ce00581b284a7002c844423b801639d2105c00b1c9507d6005926c83c7002c36a41d180161dca00bc00b002d070e005908a81e7002c8464065a89e377a030c565254e199433a866503a2015c99d8443192601942b283ef07ee388c8de85870686018432384b501e6145c8124065882e1994323856508824cec2218c9307de0fdc71191bd01e6386c13e8065066e0b1c99581c305e907460e892db07ee0fbc2b283431bca191c70d80f71d0d07462b281d108824a9a0e8d2db07e63ea433c804f103103ce0798c78838b1a4c2c5933b0ad21d9a0cdcbb309f22f420c9c36128fe0d7a0c3c3e5069d05ee2f0821724524e42022d03b0089059673b8103265d050e10b866e827f19cc2f281e3282a0b6c30340e38cda1f5c3978c71123e038c5bb4137800219b43eb872f18e203be1b68b8a81c7040c2d940c386ca03ba058cebd03ea09ac79b409f81b2002c81d8ed300ee246497980431e7a3e6477980b11f4211fc04f86c70dee04dc7d4813f02a23c2c6668f2b1a26038c27380c3183a2f6c0e891811efa09941cd829f05cd04de1e184bd084e094c1988f0b026e3caa058c077003e40ac9798f9920763b4c242846b1f4d027e87d90d916363ea409f81431e1502767298e790b363a0a03ec7db133901ee1e0904e80f305ec0bc801b080900fe48380851465002e005809d013e1f5c3ba803f0416228a01fc00b0bbe01f403c8775230e1e4c03d8d89007d01ee04e807d094212b429188b8807f02740b2400b801600fc1cd8067013a01ec14787d70e8a446443e86e9118a013c460853b205a22e40b68812813b002c01f839b057e019a01fc00b013a00fc3eb81870162064c00a88390f761c6c03c807b224a066c42841938f761d143748193224a071411d88751f86217211dc775041701f489041c580f205b4409899b2132228a0c9c07910ca082c450909902da2042058c7d70f26002c03e81c50162064c11d808908aa22da11dc07d00f246a41c08b630afa08946f79291016a06e466a88ad02f102c63eb87930f76002c11d80b1011108ee03d88b7118a126430982aa8163002c00081c504221eec3a287a3224a0f2405884770cfe21446f78a450ed60b42105c8651f8621ea0c9c7930e8a01f40c9820b1f8608ea105c7930e8a21d47e18192838b01ac0054187830e0714105826904ee002c04a804f0bca0a0c14082148507179400580010c8e496c03e80790a4a3b9213bc17514b909a63eb879304ee002c04a821104d109de03e885b10c109a63c9872f00fa4e4443892070a45098e02785368417002c2f280b50416041c04a420b8016000403e807b1ee907160058095070246a41b0857d2405061e32387d70dd201e40c385e5009e26f442b81c506ce14ec43c81c9286e082a0e2c00b012a212438d807900f60844a3e41878c8e013c00587d70e8a3f0c4ca87c10dd21f6431e807900f614ec43081c9100a061c1a981c506de1b7482788468417082c43a423ba02a21e20c9c07d0325082e84c88068327217480a88608163266c7e1887c807f002c033803f009e2224005888d224a1ef43ec828e813f002c04ec0012295002e00580b11045002e04e8817001601e403d8193038a073441a809f0dda1a6c0278839033729dc40e409f801601e404f882d2132207204fc09f0a32467a0c9c00b00f2061c0c9881f0dd6410c0cd8211272220720cdc6eb2086064c40f800b013e207473b93a5105a350441c400b8016200204ec19b04160274162420b813a01f403d820b009e098c04e807d00f64b9c45b420b91721504457419b813a002c0cd853b1019066e04e819b205a1bc429d88610c86108c341419b813a02c429d88848327416c04f40b78c7e1ea2053c52b1a3d027642080a70162064c04e807b10ae446442c409d8326029c03e807b1f860274973887a813b029c0c98fc3016221cc05b804f137a176c04e4193814e02dc04f807d00f61d243a587bf0dde44942ea883f0336064c134887a8337002c0588859081a219402789948327027c33080b100f242640c98889114240b47b288bc832701ec2f492c104224c1a05bc00b00fa01ec4038813016e179c3a487bf224a1754408883f258208449838804816f002c058807b100e446440440a7814e0d8c04f800b20de02dca34852b02cb0d5c46040b786c602dc2ed809f001641bc03c94690a5614b440789ed24f2265205bc00b0bb6107404ec07d00f6)) (q (ReplayFast.packedGroup 6 0x2e6a026c0250122013c019804c80c726544cd8ac31562241c1b9889080c30a3c04a87d704221cbc3cf872918e20cd4183404d943a0d5ca03804d0bb64c02026d2fb0d06411c3a68a8f0045010602080d925e501062f4800d0122013c32380410ace209c1e78b9f17ee1d4408c830527f20582020c04d20660094339804f005a29c4020404d801a19cc048804f07f22de40168b9f27ed010600d81768067003401286730bd2191c2b292db267619940ed8033016616b447584410bf630f4020808d07d612d2020c565047e075c08540338bd219cc012800d00820c642b281db0cca018c0278647006501062b281db0cca018c99d92db009e0184475802f19e2324c03086650aca191c193851d012e0384019c4b52049003601286730122013c2f48067069200348b082451472473496d8b0f27ea3db47c88f8b0b924c02006c04d0442084404880250692019c339804f0bd2191c1c88b0f204a0034259803325b601044a280af092624fc29481710d2a385409f849b082502be2b2809106923e3c02782bd015e0b1472d84391426275c1e686b0815f02bc9d185eb01e1010641383ef023214746ee833a80670e445878dd70082199c17e8032809b0244012834900ce19cc99d943b048a159c019c011143a0e4458780411f1e16fc2cb8f90804b0244027802518da00cc02680b911d61984332806701c503c64d9899d20a2275a071ca130a7a280205cc0250066013463683df0bd2162c10883630cfe024402788310172019c07180f1104e03dc85f80fb05e20d7c16d862b208a0484027819b02da0822090c353061503de1a4851d17ee3ba450e40f186c617a40ed858b01f638da071c091017200cc9e086cf009e127a05cc033004a31b42f4858b0cfe013c32382f30172038c41383cf07a2259c6ad8321005e147408c833a81c70e342f481db18da162c1b1867f0122013c323894501c605a407b80f101d6226417d82e313ed038e2f480fb0b1502e617985e9004a09ec2c5404d86c619cc026824505e622c2026c5e903b631b41b18673009a4734630835f1c6e0f2c207404d8bd2076c6368673133d00ce0128c6d07de17a42c58363043a00cc4a5817311b20bda019c21d004a013c70480e2804b17a431a8565004a342c07d86270ace0094019867f0c8e159431986351a16095c026833302ce29740ba804f00aa098c812404d8c6a159401280330172024431385670cfe191c3198d0b04ae0ccc0b3804d20b641142f4851306c642fc02782f1059614f4198838901ea04848d588da82cf024403381a512960252026c09106c6013c2f48167044216441fc804d074e2fdc14e82cb0db6239a0b3ce89204902e62b38565006618d40128d0b04ae189c319867f0ce6024402785e90c8e0ccc05c9113067e019c509904501f6144c36640b9809e088404a80b9208a284a05cc04f0bd208842c883f913da0f7c28e905b09d6013c4ca88df07620bac198403386c615942b386270aae19cc048804f0bd205b471681690442022c52e87f50b220a7401783df20b6411427580330172265404189ed27d61c9c3be84a503564f9205cc0f506ee0cc2019c04f09d60b2c2f4859107be0244019812126d202e407ac53d139502e614b839f0eae1dfc52a403393da4fac3c3875d073e273a012c09100661b3c05783630ace17a482d80b9004a05d41ae8945053638742c840b9843a00ba012c647117e013c01280a30a6d0096323856500660244367905b117e02bc1b78567016a013c2f4841f004a13ac28e84c926364eec165821f042203ec07a8d1b204a226c498805708ae438c5e9402581720244057804f03e6191c45f86cf0ace17a42448607043e06f40128536806718d42b286270cfe191c834856506c618d419286270122013c2f4860705c6081470a838b02ce29c43988032861713ac090838925de0c2c46d4389809e0b46168899486fb26f4a368c6a86db176c5ee43578caa26544838ac31562065417743058a3a321a167c655059d0bee48c81f302ad0af657a8c04835f176c63586b117b903d630185e90146013c98d40e38c8e14dc45f408d809e02442f5821101ea015c326808d01c64f3c245408d932a14ec55c808d155903d60279024811f104ca0a801d011e0ffa048c199009e0a145ae82e106ce17a407a809111b20af424d82f708260e240d742bd8bd2013c10a8009068206be805809186ce03d41da809119c60b042244091835e0d0417d80150bd2024415e42fb8bd20b8402789a1263508ee830848306ee0bac3ae87370d660e7c1d09391206e032c0d8823a85cf015c17d419b809e0b2c173821106ae272455f8bbf03362c74182892886af084402782cb05ce0d5c1b6894325be26521b6cb5309e62d121abc211009e0b2c1ab8b530db6244a1abc943132a1b6c4814353853e0f7c2f2821f069e013c661835106ca18ec38682e90c56411427581210662225432e8ad90abe27fc29e8a10853f179410f834f0b1218b431a829f0d2a0d7c661434f9fbe1794a1e804f038e180c35584d706871a8c37d429f8bca23b4392829e84c70d8c33f826328d10ce62a58f2e866f280c6384331809e0cbe4d3832d8a7a26aa185c04f05eb14f446f42e7965a24dc5668be7180246ac5d242d18a7a2642162c91925e6163214fd2af0c0d04860278120850702ac85c931a81a3) (q (ReplayFast.packedGroup 6 0x373470f845f0d8a1afc9aa8df481af0064324854b06960cac4f689950d7a040c37c80d7026633cc1ce86c519f1019604380190d1603846e080651a9e037c24d80e31bbe03c421f8dd90c0e0d2c35f86c50e561f946ea40f19bbe039c6ed40e3893600646e080590d1611143038ddb08fe1b140058dd481bf021c323864901c5019604380e10c8e192409d8ddf01be04ec6ef868d0d1e1a2c24b812f06aa019426e8ddb277e376425e937f13810386690808701e2137c2738ddf1bb611149df80e081e3187c30d86230c4203c4275815f02ba0b5c6e780b504c103c604380f10c8a19246ef851d088a112c6ed8cb11bb103c63238649092e038e1fd80e1838e524c6ec40df87f6071c21a8dd8810f037c63d808718563292043c0df18f606d40438425088a112c64e8c9909ce11fc6b48769204e1b84a4a8c76810f1914324851d010e1924322864707f632643d281c709d6101c32680010879021e3238649092e071c1fd80871951037e648868d0c8a19240a081390266329463f855518ee152ca2789ed09ba12f45fb8c9d087e326206bc1b103a903468da8a6f02b103062cc8a1c80430acc81540198c06030401081c70c8e191400c82351952035ca3c80771c0a007c20f8e0f084e522470f401981820084323864507460344654800100320894a028c8281a3035ca0840c181a20084323861f0c3634e47ef84870056006430185ad056e31d495787410181034601081c70c8e19241fd806980d2021c0ef40c3887210d470240bb9c0610dc70f4087810e0a2c64e4087885210c464c402181be021c05d8087004219145f880c3003217c46cf90fd07461a6450e40c38032030a043c4250d1a1a3c34580e10612015c0688de3010e05540a9814d028232a46b283b3146d038624b8647124e2834323892706fd0306347834101820b7c16c838703ba0ee2068c3411bc5008601080bf0002111470f4021804202ee24b80bb01a2038432380190c8a192429e8c4b15ce305c6fe8a8481c3191c3228019280a19244ca89ed18ca31ac3e384a681a3191465940bb8c8e191400c9405044a125c16e85cd04be35b4369906701820eac1a08d732602123c12894068043037c05d8bf10c3e186c311868f017a386415c802106be19143248019153902ee5f880bb0d49021e04380011c3d03063238645044a0302061c6470c8a28ba05cc95d016d02ce2058a2521a244c2058c79f0d061fe411d40af8cfe030c2e640a98c7e1a0c39b879f0ff21cec32a8559171a4184912837714b6323c53480e50bee17d4271820a813f13f413b409d8ac615841468016812f055404f408d844e074a031cebd016234447634061850e01aa026cdef00d501061b48238806301045118031221a0d1c0a386748083416c02780310082366c2f28233287a010401890b9271617c4334856f084a146c39880d1127e44ec315862720ee389c2c48725020e1f2470d812d089a015402682b503f23d7c030806300f313746c3404da8720d7c34a804c80c7166c2ca8f69042602744b18a4080c31a747708e7b0b8a3f6a02ac27513fa0d0c5104041808200c42f2860720b608cc244804f040217341d79275016a0c9434a804d0a364c6a026d13b208a389c31492b4808300c42f2905b046601041a38a23221a04d433a40418062416c1c885e50c0e17ac027804d0a361cc489d86270422389ca3b83af008101362f286070912013c0264041825a015413a804113210156030819e80830e446618275139641444d34031809e17940488025008200c431686270aca23b433a813f068a1cc402a8a7114a216141c7829f05e101562f485910ce60dac6d4823c809b29442ff4041809a0dac018c025006214f40208990809b02446368025009a01540318a5d009e112c839849b1bba03ac4804063809e40cc47c40558bd2015423a878a80ab17a463684c9009a009427490450cc6024409f8391286e013c5388078809b009482d85e90122162c1088031127e102c958804d00a9018629e82b480ab2c1429e89fd13fe272c4c882cf1375013682d851b044631b48398091072217a4027813f05e20b6c1a981f9069d00c6012804f00610106027804d008200c682d8030809b02442f48b5f124a0134108859122760f7c275811d1a822722026c0911782176c90f8b5e8083010404886430bd20bb402a877b0422013489d405585da01540e6837307421abc3ab82110e5e2bec6a0824280ab176c4a7404d89d614f407a89ff11b6176c8f54041804a013c4de804100aa190c012804f137a013401985e900c213ac822913b0cc608443e59043272214f4581406180aa190c012804f137a0134019809100c20b2c03191eb052e416c290406380c626f2030c055004a013c4de804d006602442f486070256084403080638a7a2d7a030c643009e26f48f5877b05d6416c4844055804a2622026c0910c7a019c14787d90f9619a4019804f012a0844012800d051e1f5c39781d9000218f403080a90c9a09f466c80418bb614f45c24033804a024402785e9012e1a041b6808d00c60dcc0268033143a02bc108859100aa010427585db0fa606ba057c37305da0b3c1be93170d5d025e0278025012200342f48033009a28741ab86430d061d34a03921f042250ec2c886350c4e0fe474281271ca2420c1b7824b067e0714317408d8bb6) (ReplayFast.packedGroup 6 0x15c018808d24c63142046c05723320062043c2eb06ee1aba039c373070901a60188057941207ac505403d8bbe00d63b883d3016d006601e804f140a264c01e803500ae00645058bab0a3226a458280a9140d015e00c8057007a177c03440578062177c502403787ce071a00cc057003207ac62c401980e600641478037010e1f5c2cf8371183d021e02b8019051e1f5c039843b12a9006601e804f003101ce01e83bd00e500de1de803d00e600f4027803d0a62000c00c828f0fae1cbc01e854d04220b9c63882af117e00da039c04f15d501a60278c5a80cb000c45f4057809e00f601e8797132900f601e8031072a00f482d85df11ba00d432186830eba015c5a48059815202c202bcd35135100d601a89cc807b00d401e8bcd006a2ae40338057179500f601a803d132a315c0338c5500af1064147403d9416015c01e805900ca009401a8067051e1f5c41581eb14962a32032c03500ce0a3c07787d680b300d4033828f0fae20ac3cf935b0bb246c202bc03d105600d4556806713360a3c3eb879f00b217640128aea807b00f447f8aed039a0004389403d807a084402b921f0bb6317a02bcc710e6e1f8401a828f00cd00f62a692ac803300d400c83bd169500de0278b88806b015c01e8035006e282c14787d70e5e19342a68211060204dc1748361235207fc713825c80af00f401a803714160a3c3ec882b209e28aa01ec035007a015c01b8a0b0a9a29140dc804f059900f601e809115d600dc50583b70069015e0328995006a00dc505805701b60e0420d406580ca00d401b8a0b051e1f5c29e809107b230da032c549006e282c05f825480b3266c2ee8a2a807b00dc505864d04fe04da01bd2a3006b00dc01e8035077a2d2c00085a4806f00dc01ac035141500de01e854d0422024402c8983009e2d2401b8a3a80b3013c048854d04221934000925116662d2451d82ad169900f601a8aed077a2bac01e804f132a2b4c27d8091284228aa01ec04f132a02445158037a84213fc05181c6806b241428c80350f2e00c401a8037007a30dc5a58db512a900f65118031183500de51189eb006a44340e3890509d60f9c35083b105d626a201aca23221a071c4ca8953169227b40b28c3480431d4c3cd81e303ea017418640198612019a009c0cb0362070a005c6431339000e06b800b00260064001814f02aa1a342aa8cf1004219143248447103200da00cc00300161144010801300160064323868f0c8a1a2c01e80591b0600dca02829518c236f40a78341006a275a02cd44f0006125c200403d8006111c00540379b42387c30f861b0c8a38342d880c08007002c00c868f0d1600dc20a8002806f51740054003801640ec00580130292055401b81c700421a3434786450c9206a401e800300b234fc65e8d8303061bd4a2740598042191c3229404800700646748cf304da000a01ec1c70c8a192453d87d51a0a13bc54240378026053c00540218026002c0a78020806b00646fa8dcd073a3582010c0130016008401a81550c92002c0a4820d1a0900d601a800b0d1a1a3c07c81a92076004c00581550042109400586470c92111c226803d00ae249c8da82c91a66335c6b08e0309ce2a8423f8108806b0084005803508a2111c01b803d9c3e039c7074037802600dc32485eb00160064323868f0c8a015c1de813d0592322c95c8ad4806f052400540358042002c06c8489093d0086009800b0d1a05542aa40138016004c0108451014100866f180130c8a071c32480211bb610b401a4021802619140e386490042376421980358a3a377a010c00b0c8e192464b40138c8e19143248497038e378c1fd8dd90002183a005c6470c92021c00981c7001600841fd92d68043002c00981c7010e4efc06180ba8017004c323864907f60194009808700161924323834c80171914324851d006e002c23d937f1bfd002e0a98d55006e125424e80191b8a01640108e07001637ac16381c1017900860d880191b8a032432382a7006a00846bb403780d2071a009c065010e00dc00c868b0c0e112c2228425028205340a9808d007a2da435f872b0f6a0a840098d590fca01cc6f6401396d21afc395911d0d6e032402c847f040e004c68a8d0f03621f9465a8d25063a346201ec68d0d1e1a2c7078e051a6e00f451b408d803237146e38d1d19e600f623f84e7007900de10d808d006e10940438059003237346fa8e0d01920a940db847f03a21adc5b440d780321a2c303403780321a2c3038073006d023600c868b0c0e01ce16381c105ed00de24b86450c9200dc40c8df4806f10fc24b86450c9200dc40c8e02806f021c0db8497084a016400c86470c8a192401b80731c3e37449a480c9054a0fa403689ed0d6e14fc0e8407380e6125c00c86470c8a19240468d1d1b9a137c9a483e9182e015c493408d810e00dc0db8621092e109434686470c920324152845f19ba094c35f826508f61ed4150808d251235fc2948579072901ce00c868b0c0e126c362808700ca126c24b80190d16181c03980d70272354206bc08700ca126c24b80190d16181c03980d700ca037c09c8d6481bf021c00c842500ca037c09c8d4a81bf00dc0db80c9054a117c12986bf08f61ed415081392512357206bc43f02723552039c43f084a006406380d71b8a1b140398deb26aa1afa06bc01901ae)))) (q (q (ReplayFast.packedGroup 6 0x25406d80dd82da035a06dc00125f62a5c05d40d7811e05ca069d2fb06de1a0c80286f10236008c0c440bb817627b2067c52f02e502f6012800101aa092ca3940bb939221a4076408f8bce0d8c06f817880af013c06e82f7005e07ca00ac5e70f89001e2f38367000e012c1708ce3273e125424e82c1017a07840ad808e800f0054048800702ea000417085e701aa035c2ad8ce3042a4c6c2f5824b01a6173c6b782d4802b066400a836700ae14c40b180bb01aa001c0f88a2500320d9c170839b0bce0994865844f039e40ec2338c930e0e1b8c3a783ad0546017422d910f0b5603ca02bc057000e01cc2279081093d015e36e800703de0b842f3931a808314f4084400799c6036c1b382e10bce124c87986dd000e32fc067400786ce010402b800703463904a1940db892e051c06d8172828f179c24d8ce30bfa124c05e82e106ce023c0ee815a80e733440b940618bce06bc06a80010bb201840dc80730a7a2652039c0d5035e0004030836b0bce17640dc81b7028e01cc0d441478a7a051a0dcc36b029a272c0398153036f05b40b941af821e00ca073c1cd01cd00060008a1881b7000406d400b8002002a0d5c00109d900ce0008032807f000401f41a98002501a0c7c001031d01f6000807c834b00041e641a180020d6a0cdc00103cd064e00081be80e300040384191800228720c5c0012809060e000892a82f300044314177800248aa0bac0010f4905ce000902482e300044b2416b80021d92011c001004505a6000940082cf00045cc416580024ada0b0c0010a01057e000850482bb000460b415380022e1a0a6c00115cd051e0008bd482830004473413f8002257a09dc001158504e60008ab0826f0004552413580022b72097c001142504ae0008842824f000453d412180022a5208fc00116f9046e000892c82330004491411580022712085c001150904260008a00820f00044c240fd8002241a07dc001133903de00089d681eb00044d940f180022542077c00113e903b6000894681af000404888ee81ab000450f40bf8b72071a04ac00111dd0236000804f07d22862045c16b003101ee256801880cf24840e3400da2664f4a000c08b0002009403d400180f6019c2a485cd000223342f180fc8003019c31e80fd0002003414787d7011a4e9c9d98b5d011624fc53240018116025410880fd0c7a02fc000914b0fae03549d983f30522023206ac00122961f5c033863d274e023205fcb5d00cd022e033840306fd01ee201807b06fe019a03dc3f100f6022c006828f0fae1cbc033833711a61f7c3ce80bf0c7a292c5fd8971012226d2045c0bf07e201ec04580d5000219c43eb872f066d03561f8806711a64e9c4dc408b817e0fc403383f30002025433882110fae0a44397801918e214e44dd407b80ce152403d820d012a08441f880010ce21f5c3978c710c9a12442ed89c280f719a4087406780ce01ec20182bf142d01ee027807b12fa100c5068067132a025410885e305cd01ee2018a0d00ce0a3c3eb872f012a084401281d880cf01ec0338285009e022a03dc06701aa18f44be89ab0ca601ea05bc0f900d736bc00c406180821daa026c529003101061b4868500820b8414a81e5045a402c1dd404183ca09240f286870cfa19fc1b483bb00820a043428bad01222aa2025c1ed0a660da415886c31596024402587a5009a01ac1a081e904f2018414480b68097024456586c307f6035c025903b0e3903a627781c681cf039c139818a81b7060406d40e784e24c7c37586ef20861d6c18381cb0749038e32187e681b71d942f380da81c30f940e3400380062caa06fc0030b6d036e001869e81af000c71840c38006278a060c003034102ee0019116816f000c8c140ab80064f2a054c0031ca9027e001860480af000c34b400f92163094074400d809a19a40e3804f001e027c0178001001a02a402b935e8153000404f80a9023e27cc2b889768153000408d935e811b266c1eb896c80af19a40068a30801f0134334808d005e013c007933b25b6389c11581fd0e3e17ec984849f015629940bc400f809a1794413808d009e071c00780670002107c05480571232189c2c282030646095202bc04d0bca023400780670152041c413841f00020844326804f0b120454365931b00ae064c076819111e9015e00183ab0752015c2648fa881530b949fd408d809a19a40064057809a071c275808d00ad02868be826727b5005e7378016809b013403340898196070a026c741016e02240e3808b009a153410880a109fe260c5a840a18a9a084404490c10fae1cbc050934327222d4459b801516b902862a682111a8a2442026c1c701160134149809f0006071c04590c10fae1dfc2f380a9039202844f6408b800602ec2999117017607b41b380c101f237ec030808b1b763bd438484eb23922dba060c00122961f5c39780b701121e5458489b7269502ee05b8089000215341089251062e2d6205bc089132d02a600183690bce14ec34f801881430cf400c408d812a036448c4069809e08d202bc46910de10b421c8e5e8033023405480570032288c7c289ec803302840e383e30972015c00c836903ca0d1c1df806907f60b841128a0506ea3cea054c05705620062050c057221a02364e68993011a028402c85df0119016632180588143015c82d89a8811b) (q (ReplayFast.packedGroup 6 0xca403e8140800b14cc07c8369009604446f48005003601c4a07809e80e314cc07c8111009637a400d8005092a12740278ef503820e0c055804d0c522504038406994462e7a017c02f12c2002a02bc0a5009900be0178497007b0104097402f805e000402b803d07be01a452480f280d303dc07d853100ca02e408a403d8002177c69180f70c7e0f7c09780fb010200f492681810a6a08440c5807f02d645ec2f3809f0539015e0178007031600041ef8007020e17843b8855b01a900be839800b07be013c622802f14e2294402b800701e5015e99d82110bca3114017804f01ee015c0d286d1064e03d404380fa8017002c09c8069025d01869278120801704e40058061046a04ac04880f6825708d401783df01e7041c07d947b0281018609c819107be0fcc000855900c205c40794061801604e400380f6801704e41ef8061046a00bc0058141249e06bc0834061827201a41ef83f3000203ec01e808100c2062a040c5df025618fc1cd814103420694927837b06f249341ec80810eae14fc0e183a4827301a409c813d089624140a3814d0a7a273c4ca814f8bbe01620a6c147027a112c09c89051396177c02c8990828f00c403484c2827b01a409dc13b017e135a09dc031098504e66768069065d04de03d80a509a101a624b854500d104c64d780bf1359049624285a080db1094036411b884a0582087c42502bd040621581c681bf10bc0e340db886a071a06cc427038d033620481c6816b13cc0e340ab8a3e05fa054c51f02f900660b68018814f14bc00c40a58a5a006204cc52b0031025e33e80188107190c30c40798062043a02dc05b04d501160228007027604e41b980830bd6179c03c8baf00c6024c00c807501be40141658aae812715040a64083800e04ec03c8baf00c6011409c837325fe1ad203cc04f00eb01d44ca40778f3e049203ac53d0299018e2ed80d4808b03540128001175e17642ad80450fa21efc031824b00ea0aac00c4075800e0114012800101aa018c12582a9175e03f409d85e706c6037c4ca81cd07a9018e0038baf000217643f686ef0f9603f42ad813b0bce034c1b1835f05d20bcc09b865906ee1f0c40180630032299406f80db132a0844982901e80c70d8c33f853b094a26540b18134808b05b400c83630cfe179c055853b132900e64fe897913f60f144c8401d80c6020c022905b20e600c400e85eb007201d4822867b0c52192c0a484d313a628544d789810c820ddc2f086b480eb146426b4039806200e422880970a3201560e385b900aa14f45064039803a00e4031867b029241cc822862909a6192c2f5804520b600c43208079012501562dc89fa80933ef42708f108073020c052801d0cf604f401c848921e609d201cd05b00c64114314862b0912020c661832519861a5405a85290a82006200ec06301060294022905b20e6015401c90450cf618a4315814909a6007424b813d009201d403b407993960ddc4d340778062173403b897913d227ec08088da80ef01dc03c8147062901e62ca896280ef01e418a84df1fb101d678f8aaf058501261c88cc304ea012200ec0d920b6020c02a80390cf641cc8228629029e071c3158063014a011400e807700ea474c318407786de330c31890b9013206342aa401d81b201dc00d801d038e41cc05380751986294424f86ff090a2abc69d85290b9a0972053c6cf093d00e605280d908a2055403b82f90071020e5828155247501564fe8083092e0152041c06301b2274c022898120b626bc1bb8031142a178431f89fd0532029483981c700aa14648d08075029e474c32b407582e63ef47db84271f65018e022905b01b224142288155038e01dc48c903b0a3248ec00e80a5048a020c04b80750062180c12d806309ae16e44bf404992f226ec4d3804913fd020e482815520b603642288077003a48ec12280a502a20d841df86030a3201d609884d680ab14f45074045801a00240aa8904801b41cc82d800d08a2055491d80a50bce50f406c8919019a0d8c81d829d0c0619fc054849f0d9e04c40ad808313f9003606c867b029241cc822862909a6416c2f38b05287a0294066806506c619fc018813d00ea071c03b8045003e0b2c30180b5014e127c3678055023600640068175139627f446d89f90db61b5c40d4175838e2c14a1e808308120c547e381479276137c2cb8fd6810714f404140a7814e006408dc54113fa3d7c22c89fe80eb416c06c8b05208a18ac83980cd06c602942f3849300ea046c192860703824e2a08dc3630c560d7c18f8259016a0f7401640cd8236114433d813d00ea125c82d85e7088e0e440188147019a0054661836b0c0e17ac822864b04ea272c4fc88db05de26ea066c11b08a2411431280cd033a45520a3c11b08a219ec09e844720b6180c2f38b05287a0e4466180548237416c839803101b201dc48c903b003a007c0218b17028e180c3f9817511fa046a0bac5af0722025c0aa815b0b0207e208dc7f30b5e0e4433d811b027a16bc02a41738e1610cc372415b838e025c0aa86f31f11051e2f385c70c0d046e0e382b512f617041f0820e81e7062c3b840ed932a26f42c1921e806700c401940d7a4ae019a069c0d3011f023c03940d3804a025400383630bce0d740768295053601fc16580d702da034a076c00706de023c10880d5004a) (ReplayFast.packedGroup 6 0x2584000402ba52a0002014c98f001200144e4814f134a007e82d80008013000401889ee800b00041a38001000a00944fe910d006227ec05f8044800b14f40008009003e0ca4014890509d6001401540098002007c194890509d60024016800513da26ac25181fb012100b629e80098002007c88680090052241427588db13d2269c0fd89bb00a60472015d20113d9001600280090052007c3904019807227ec05f89fc801300041b492a300120ca408b81e5077e0ae417285cd089e369c00083292546045c1b481e500121734015801902ad00ae000836903ca0efc172811705724a8c004802b120a40ec0a581c108fa02bc3a3402ba21a0002014c001221a000401880010052007c1a3890509d626444c78997253e1e0c3d3923b133202fc1274029803e061c1ac4025a476000200fca230001007609d8000803307046e78746802b005400c8e6701b63ed200cc0d9020239a200acfb11cca037c7d7400d80020074000801f208a18a4012800d099a1a5401880190cc614d41c98493002a0b6c068401f8002411431480250032003401885350a6224146918229173e007a012c001208a198c05285350a621a4448280250506009c8da93e9173e0432012c0010062089405285350a6201c46f98027004a114c01780c51e8a3ac47a08e4d032e3d0a012c001120a126c2498025208a198c31586950d224efc3e488fd005603e4014860723b2474c1af4029800200c42f59157001d0096000801d004a029429a8531000241143318031044a01c4249802d0f9200a4054402d800224141c88453005e3d1479f8f4109ba0ad2012c001208a198c482839100620894052853100e219840128cc300aa3cfa013c01d0001008e5828000803f00341c980010d2a1a4414e8ced006200342668531003e4ce4a3c815914e204b200fc00d07da124c34a8691053a00643178e15003e00b40b79178803f0294013825901510036267918f09a649dc00c8001000e0c6c05286950d22241400680150596411431586630002241407c803502262c1406b82b3005604a4011801e806b23844e88a0d135a17cc4cb40238bbe0004482802311d22752011ca6900ee26c200fc999135e274c0a78a14803719ec00040198002007c00c8b0507ea134c02192568033006c26980430031006e0008bd90a6a14c400d84cd008e01a453890450cc61fc200cc001003e01445828066800f00c4000c019000206bc0034019807a03dc000804f00ea008c01a864302ca001c00c803f00ae04fc1ef808500d603e48b6403f8d061bc4003853d00c2066c07883df016e4c7a01ac00700f2000600080238a820422000c095007e000401e8023000e01f401a403f800e01cc000c00700f600d47388001092e00d2000c019000218fc34186f1000e01ec052926f000e01ec05280350116000407e804b007e4c7c07c8511026d00d60208035025d012e0318994808b177c0224035806a012c01e818280e7025c3b5404b800e14c404580010c7e177c28686ac806b03ec000804b042e001c01e807302e2038401a404b800e00f40398171000205dc025408b807a03da031c00724de0482025c63f0f96001c0858541009500f600386c30079018629e819b2499015e030813e8097029403d91ae808b038438a403380f6015a00cc0b90241001e07d8019000e018c01e804f000a023200cc01900ea03dc00c804b008a00cc97d80630fce1d0c4a6875705da487c04580a1024d022e031921f25f61fb43c287e70e8625343ab82ed01164a7c05081aa81170284085404b8032023c025808b0351023e00c803300c603bc0568093027d011600c8045004606a2022c045013203da022c023003203dc97d8063023e05a402280ba803303dc97d8063003204d40478127004602aa047c019026a013c000803300c6023a00cc0fb01ee00640318cc501c500660278001013e013c00c8114813f00cc03180ad006a046410b80230325023e10b8034806700cc07b408d8316242a019c03301dd01161b98063111500ce07d80450096022c031808d01c61ee42f383df07d2000496d8591032232bc06a8167057600ca046c0450096022c031808d011e000401b849700c603b2047c04f025d022e1b2808a811b15240db83df011a487c29e8152811b08449dd818a808b0f7c02280ef011a027c07d808f017314f4085408f811e024a046c08d01dd027e4ca813f0242018c6fe8ce1000208449dd4045a5f6018c0118045013e02ae0dd811e8133018c0229047008a179c0318098813f008c02285e700c60454823809982060dcc0b58384811719fc9588018806700cc04584a88123130490983fc811f040c073407d80f602942888137099e0fb403e40258a8227f2011c025000203542ec863f01ba008c04787cb0f0201140398091027e24544f6409181ba0244049c53d01e10246000853d139603542ec863f0d061bc402281cd030a0572039c02300e6023e04c80648047034c01182f3017a342a011c025000203542ec80dd008a023c01185d90c7e1a0c39b92852621008e0c780590045020617586590a8501fe7c381011f1101f6075812307b501c629d8582801f044c3f3800f1fe6262c8308986809714cc06740198032000406a863f0096024c48b821720860c0430b9310809706dc06e80d5009e00040c58a971492049a002c6c3000a))) (q (ReplayFast.packedGroup 6 0x9625284a3008a00944bc40218ab2005c05f8037046e00840258979003a1294012c00f0022040c0134021802e0bac01a401d80162a247b140178002001c00b898f132e264407484b6802f125c1684011812e004200ac07906ee26b2007c377244a0934396872f1fe61ce43ab906114b60e7c1d0800b09060a9c0da80cb04d2008412085f8801b07dc00b4001805a00e400a8001008201ac0264001801e00940008007005e0034032801c805f010401e401d80820074038822500850036020800c801f01ec006801509a2022c042800100ca03e405191570006003a012c0332512009403d845307da44ca012c033014a28b400a80250082133a012c0071cb1005631480410115000600f80250062000403980a900f6003404580150c5200bc26740318082022c03e803d001a18a4267800100e600bc00a809f015602d47eb401586723ef2000c00101424dbc00080a100ae01fa000c02d008e00c403989fd1fbe000402b8095002a26fc0178e6b1f7a037c7db4001809626f45a08995000247844ae87fc808f01cc018807b001a12e404586292216133c03a8053005e11347de8f111cd63cbc08d80c7035a1e2402390cd1b2d00c6039805100f6003402480750061012603d800d011618a4267843f005e0122028c07300820034045862900fa133c268803d005e0142024c0491f6d01467db8075009100564df8014804b010403f400380a2002c2f5802500fa008c0158091015a13ac020864100be019c00182d080cf012c03b803709464a7c3c280690106156c29e806680bf009401580230082190403e8091015a014400585eb00be01b4037c53d0095017e9c1800386ee01f417580b10bae181c165839f0eb21cf481b822f0b5e25a4001402580162854028800b133201840128a1a80bb266403089810bc2016202dcb57005602e45a84051801626bc009c02b065d002e00f80010bda26c2000c1950d3a0004175865500261cec188804b09c6000404380130caa0bac39d804b0ab2190c35d8a890e5a489418080f9001615ec3e5400b80de150456c800b00ed004e04380010caa0bac32185590f9a1cbc91280f9011a012c255800b808204da000c00100ba0224043855905d6190c2fa85f70caa0ddc0098a5b01021d5c3e684e300b50006044808705d6190c2fa85f7000240dc02f873b0e7a1cbc9c885770f95000604382eb0002002c03b804b006b00dc2ac80e90ec1002e0438001017e156417586430caa012c066859d0f5a1ec43e686b3094212ac18980a509b600d40208fd68003021c2ac82eb0c860c242f686550b2617ac0058051228e012c02286bb0f9a1e8439d87ad06261674270824f00ee023c314807b001a3da4267800107be181c2eb8472808b012c25584a300ee01ec09b804500ea02647eb84db1e2d026627284d91e35014632a830f0e761cfc3e687af0b3a012c29e84e50956128c26c805100ee3c6c03a81368017021c2ac82eb0c86195434e830f0e761f34250800b011b01dc251804a8017164c03d800d0016133a044d27d010f001c2f68a1681030e84040839e80b70bac02583770bea17dc32a808d00b6165c187882f0025016e025865506ee02342ac82eb0c8617d42fb805f00ba08c40098a5b010e250c1cf8219036a1d5c3d1872f0f9a0c0c072805a810f17d4025865506ee02342fb805f00ba004c52d8081036a0bac1d087570e5e0c0c32185590f9a039404387a3043208c402dc05b078e22a2040c1ad0111004e39e87590742004c1cf405f8ab20bac1bb865501020c3c0d8873f0e7a1ebc3ac859d073e017c044408d8ab20bac9d2817b0e5a165c9c2407f80a60034018c03109a10006061800080eb04cc000406b82920002029c14500010146046807b13d9013e2bb8058804f2394012c5d900b1006e4678075029e2382000c01f000100662a08050800346d40004011814e0262002c5e102850006012801b00a6009c0028001000e0044035804f00fe0d3479d85830a7a006203fc35100e602a47ef807e809f001c027801a80d7001c649818104ca179c3b5809907f60d3472e806b034e02da035ce5d1926060464f815701823b3a008c001000a009c00380af0022324c0c0801b044a0acc132876b0132026c1a680a71cba3c1c0358d75016f327c767406b9cba3de415180c905a61cac5288a71083e0494035807f1f263e5423c81b2815f29441234005803601040038001015e02dc00240b98a7a2d0a002c01b09d600a40028037164213142ec87870e6e0b4491289b0816f000401480b302060b42059c2f511b502be029801a80ff01fc72d404d801a134201aca7d009900160028034801f001400740ad800a02ca055c00512f500068d080008137026c00040a9800a330a050c005033d027e00282b48133455400040959b560002049d31d000102463988000811f4194000408d8a2a0002045d04500010216331800080fb1984000407b8a1e000203cc00513a101de00289c880eb001446a4073800a0e42036c005179d01ae002839680d300144c54067800a2f4a031c005139d018600289d280af142c0004055a8e20002029c51b0001014629d8c3e809f01041fd404b800a272a023c06d0f1e043a022c001160a4a2401940439e8a393406f8f408083144c000403f8a32000201ec00d20f20e6201cc545000100c63808000805b) (q (ReplayFast.packedGroup 4 0x2426b4003892e000600380010006007c50b8017003a002c3218009016217744bf40038006008c01f801500220064000c0010006008c2758015000a004425288f2800b000401b8003004613ac00b80050006002c006801f0025003600b8643001215ac0584001804e002c00b8001003e176402c8028800700240158009142a007c0018015001600dc00f8017001226bc41d82eb001e1964608906120a21fec02e810501fe0a8c3fc8011001a12942ae82fe802b002c00d801f004a008400a4001800227ca015c00113e100a600089a4804f00044f74025800200a2010c01f0036008403e80930165008600b800b020600ac007832e80370004014800b002e007c00d801d1cee1cb47f9800320c10076004805a8037007c00d8910802b00040048029002e238c4d78103001d002e005802b00120182005c06f00c5002600a8021002e0024003800b003e26b2005c007106e01e4005826520c241443fc872f1cee4894470803b01fe004404e84a50039005601080170c861954005800700f225fc00f89ad002a3044828826f0d69002600080090043000401480210ade164c00f802502621e42012c01f134e125c1964021801600842ac8017004a009c251804b009e4142013c01d0096125c29e8062804b0fa432e82eb0ab208dc01285df08e5) (ReplayFast.packedGroup 0 0x80550006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36870 : (runProg 6 (evenMask 217) (s36870,get4 s36870 0) p36870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u40 := (R u104 Z2030 104)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4051 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,Z5688,Z1762,Z1762⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6608,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u38 Z262 38),Z4431,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1108,(R Z5279 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5972,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3188 62),Z6880,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z458,(R Z4946 u90 90),Z458,Z458⟩,⟨(R (R Z1310 u28 28) u30 30),Z5421,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2263,Z6146,Z2263,Z2263⟩,⟨Z3495,(R Z7200 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z652,(R (R Z5068 u20 20) u84 84),Z652,Z652⟩,⟨Z1580,(R Z5552 u107 107),Z1580,Z1580⟩,⟨Z2585,Z6380,Z2585,Z2585⟩,⟨Z3710,Z7714,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4135 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5194 u90 90),Z909,Z909⟩,⟨(R Z1816 u107 107),Z5766,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2952 121),Z6698,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4567,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5317 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z3318,Z6905,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u12 12),(R Z4975 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨(R u47 Z2306 47),(R Z6194 u28 28),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3534,(R Z7413 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z692,(R (R Z5089 u20 20) u84 84),Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6434,Z2655,Z2655⟩,⟨Z3775,(R (R Z7752 u28 28) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),Z5220,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,(R Z5797 u107 107),Z1846,Z1846⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6756,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4659 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5348 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u46 46),Z6050,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3359,Z6975,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z582 76),Z5015,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1426 76),(R Z5474 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6296,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3579,(R Z7550 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5110 u20 20) u84 84),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1659,(R (R Z5621 u107 107) u117 117),Z1659,Z1659⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6494 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3808,Z7797,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5242,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z5838,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z3046 121),(R Z6844 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R (R Z4915 u20 20) u84 84),Z387,Z387⟩,⟨(R u120 Z1223 120),(R (R Z5383 u90 90) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2198,Z6102,Z2198,Z2198⟩,⟨Z3425,Z7021,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z598 76),Z5042,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1530 126),Z5513,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2521 57),Z6334,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3633,Z7614,Z3633,Z3633⟩⟩,⟨⟨Z794,(R (R Z5132 u20 20) u84 84),Z794,Z794⟩,⟨(R u38 Z1713 38),Z5664,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u62 Z2790 62),(R Z6556 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4071,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z5696,Z1773,Z1773⟩,⟨(R u57 Z2935 57),Z6628,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z287,Z4447,Z287,Z287⟩,⟨Z1115,Z5286,Z1115,Z1115⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5980,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3199 126),Z6887,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4952,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨Z2279,(R Z6164 u116 116),Z2279,Z2279⟩,⟨Z3503,(R Z7253 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1585,Z5560,Z1585,Z1585⟩,⟨(R Z2607 u116 116),Z6400,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3725,(R Z7734 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4143 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5199 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,Z5772,Z1821,Z1821⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4594 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5330 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z6022 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3324,Z6939,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z525 76),Z4986,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1378,Z5447,Z1378,Z1378⟩,⟨(R Z2342 u111 111),Z6202,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3548,(R Z7446 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z704,(R (R Z5094 u20 20) u84 84),Z704,Z704⟩,⟨Z1634,Z5596,Z1634,Z1634⟩,⟨Z2659,Z6452,Z2659,Z2659⟩,⟨Z3782,(R (R Z7764 u28 28) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4199,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z5226 u107 107),Z969,Z969⟩,⟨Z1853,(R (R Z5803 u107 107) u117 117),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6763,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4694 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R Z5356 u90 90),Z1177,Z1177⟩,⟨Z2173,Z6060,Z2173,Z2173⟩,⟨Z3376,Z6985,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z586 76),(R Z5021 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5481,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z6304,Z2454,Z2454⟩,⟨Z3594,(R Z7578 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z762,(R (R Z5117 u20 20) u84 84),Z762,Z762⟩,⟨(R u1 Z1672 1),Z5627,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6508,Z2735,Z2735⟩,⟨Z3830,(R Z7806 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,(R Z4306 u90 90),Z141,Z141⟩,⟨Z1079,Z5252,Z1079,Z1079⟩,⟨(R u38 Z1930 38),Z5845,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R Z4921 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5390 u90 90),Z1235,Z1235⟩,⟨(R u47 Z2208 47),Z6114,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3452,(R Z7032 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u77 Z631 77),Z5049,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u126 Z1542 126),Z5519,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6348,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7628 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z798,(R (R (R Z5148 u20 20) u84 84) u107 107),Z798,Z798⟩,⟨(R u38 Z1729 38),(R Z5668 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u126 Z2816 126),(R Z6568 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4099,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z5174 u20 20) u84 84) u117 117),Z864,Z864⟩,⟨Z1790,(R Z5755 u107 107),Z1790,Z1790⟩,⟨(R u57 Z2941 57),Z6650,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4478 u107 107),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1121,Z5292,Z1121,Z1121⟩,⟨(R u104 Z2061 104),(R Z5990 u28 28),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3207 126),(R Z6891 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4960,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),Z5431,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2283 76),Z6176,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3519,(R Z7263 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z681 77),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u77 Z681 77),(R u77 Z681 77)⟩,⟨(R Z1601 u127 127),Z5570,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2612 u116 116),(R Z6409 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3733,(R Z7740 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R (R Z5204 u90 90) u117 117),Z932,Z932⟩,⟨Z1828,Z5781,Z1828,Z1828⟩,⟨(R u121 Z2960 121),Z6740,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5338 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R Z6957 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z574 76),(R Z4993 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1386,(R Z5464 u107 107),Z1386,Z1386⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,Z7461,Z3566,Z3566⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨(R Z2663 u116 116),Z6466,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3792,Z7772,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4239 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5231 u117 117),Z1032,Z1032⟩,⟨(R u104 Z1862 104),Z5817,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z3021 57),Z6811,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4906 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R (R Z5373 u90 90) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2185,Z6070,Z2185,Z2185⟩,⟨Z3386,(R Z6997 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z590 76),(R Z5027 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z5488,(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨(R u104 Z2495 104),Z6314,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3611,(R Z7591 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5121 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),Z5633,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2743 u61 61),(R Z6526 u116 116),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3840,Z7819,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4339,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1092,Z5269,Z1092,Z1092⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z5874,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6859,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4928 u107 107),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1248 57),(R (R Z5399 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6124,Z2245,Z2245⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z5059 u20 20) u84 84),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1554,Z5526,Z1554,Z1554⟩,⟨Z2564,(R Z6362 u28 28),Z2564,Z2564⟩,⟨Z3658,(R Z7665 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5152 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,(R Z5674 u107 107),Z1746,Z1746⟩,⟨(R u63 Z2839 63),Z6577,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4125 u20 20) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z884,(R (R Z5181 u20 20) u84 84),Z884,Z884⟩,⟨Z1803,Z5761,Z1803,Z1803⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6666 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4506,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R Z5299 u117 117),Z1126,Z1126⟩,⟨(R u104 Z2074 104),Z5998,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z6895,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R Z491 u90 90),Z4966,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z6186,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3527,Z7277,Z3527,Z3527⟩⟩,⟨⟨(R u77 Z685 77),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R Z1605 u127 127),Z5579,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2623,Z6422,Z2623,Z2623⟩,⟨Z3754,(R (R Z7746 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4167 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R Z5213 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1838,(R Z5791 u107 107),Z1838,Z1838⟩,⟨(R u121 Z2964 121),Z6749,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4635 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5344 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨Z3352,Z6965,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z578 76),(R Z4998 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1390,Z5468,Z1390,Z1390⟩,⟨(R u47 Z2402 47),(R Z6228 u116 116),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3572,(R Z7522 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R (R Z5105 u20 20) u84 84),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R Z1655 u128 128),(R Z5617 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2669,Z6478,Z2669,Z2669⟩,⟨Z3801,Z7781,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5238 u107 107),Z1054,Z1054⟩,⟨(R u38 Z1879 38),(R Z5824 u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6832,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4911 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1210,(R Z5377 u90 90),Z1210,Z1210⟩,⟨Z2191,Z6086,Z2191,Z2191⟩,⟨Z3413,Z7008,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z594 76),Z5034,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u77 Z1481 77),(R Z5495 u117 117),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u57 Z2509 57),Z6322,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7598,Z3616,Z3616⟩⟩,⟨⟨Z787,(R (R Z5128 u20 20) u84 84),Z787,Z787⟩,⟨(R u65 Z1703 65),Z5641,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2777 62),(R Z6538 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,Z7829,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5273 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),Z5960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u116 116),(R Z6867 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5406 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z6134,Z2253,Z2253⟩,⟨Z3472,(R Z7150 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u63 Z1562 63),Z5545,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2576,Z6372,Z2576,Z2576⟩,⟨Z3677,(R Z7689 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨(R Z2848 u56 56),(R Z6594 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4058 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R Z5165 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u102 102),(R Z5689 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6614,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4435 u107 107),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1112,(R (R Z5281 u107 107) u117 117),Z1112,Z1112⟩,⟨(R u47 (R u7 Z1997 7) 47),Z5974,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6883 u116 116),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,(R Z4947 u90 90),Z459,Z459⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5422 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2264 u12 12),Z6148,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z663,(R (R (R Z5069 u20 20) u84 84) u117 117),Z663,Z663⟩,⟨Z1581,(R Z5553 u107 107),Z1581,Z1581⟩,⟨Z2586,Z6386,Z2586,Z2586⟩,⟨Z3712,(R Z7716 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4139 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5195 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z5768,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2953 121),Z6700,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4575 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5320 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z6008,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩,⟨⟨Z519,Z4977,Z519,Z519⟩,⟨Z1375,Z5444,Z1375,Z1375⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),(R Z6196 u28 28),(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,⟨Z3545,Z7416,Z3545,Z3545⟩⟩,⟨⟨Z693,(R (R Z5090 u20 20) u84 84),Z693,Z693⟩,⟨(R (R Z1630 u30 30) u64 64),Z5592,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2656,(R Z6442 u116 116),Z2656,Z2656⟩,⟨Z3776,(R Z7753 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4181 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z5222,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,(R (R Z5798 u107 107) u117 117),Z1848,Z1848⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6757,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4667,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5350 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),Z6052,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z583 76),Z5016,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,(R Z5475 u107 107),Z1427,Z1427⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6298,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3589,(R Z7555 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5623 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6500,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3823,Z7799,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4287 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5243 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z5839 u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z3048 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4916 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R (R Z5384 u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u47 Z2202 47),Z6104,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3427,Z7023,Z3427,Z3427⟩⟩,⟨⟨(R u77 Z626 77),(R Z5043 u117 117),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u126 Z1535 126),Z5514,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2522 57),Z6336,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,(R Z7616 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5133 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u38 Z1723 38),Z5665,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6562 u28 28) u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4087 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z5170 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z5703 u117 117),Z1787,Z1787⟩,⟨(R u57 Z2936 57),Z6632,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z290,(R Z4453 u117 117),Z290,Z290⟩,⟨Z1116,Z5287,Z1116,Z1116⟩,⟨(R u71 Z2016 71),Z5982,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z6888,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4953,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨Z2280,Z6166,Z2280,Z2280⟩,⟨Z3505,(R (R Z7255 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1590,(R Z5562 u117 117),Z1590,Z1590⟩,⟨(R Z2608 u116 116),Z6402,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3727,(R Z7735 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4150 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R Z5200 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5774,Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z6714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4595 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z6024 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6940,Z3325,Z3325⟩⟩,⟨⟨Z531,(R Z4987 u117 117),Z531,Z531⟩,⟨Z1379,Z5448,Z1379,Z1379⟩,⟨(R u126 Z2377 126),Z6206,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R (R Z7451 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z705,(R (R Z5095 u20 20) u84 84),Z705,Z705⟩,⟨Z1637,(R Z5608 u107 107),Z1637,Z1637⟩,⟨(R Z2660 u116 116),(R Z6454 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3783,(R Z7765 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4219 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨(R u104 Z1855 104),(R Z5805 u107 107),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3018,Z6786,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),(R Z4715 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5357 u90 90),Z1182,Z1182⟩,⟨Z2177,(R Z6062 u28 28),Z2177,Z2177⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z587 76),(R Z5022 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1447,Z5482,Z1447,Z1447⟩,⟨(R u47 Z2461 47),Z6306,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3595,(R Z7588 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z772,(R (R (R Z5118 u20 20) u84 84) u107 107),Z772,Z772⟩,⟨(R u65 Z1689 65),(R Z5628 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2738,Z6512,Z2738,Z2738⟩,⟨Z3833,(R Z7813 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4307 u90 90),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1082,(R Z5254 u117 117),Z1082,Z1082⟩,⟨(R u38 Z1931 38),(R Z5848 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3092 u64 64),(R Z6854 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4923,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u57 Z1239 57),(R Z5391 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z3454,(R Z7036 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u77 Z632 77),(R Z5052 u117 117),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u126 Z1546 126),Z5522,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6350,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7633 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z799,(R (R Z5149 u20 20) u84 84),Z799,Z799⟩,⟨Z1736,Z5670,Z1736,Z1736⟩,⟨Z2825,Z6570,Z2825,Z2825⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4107 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R (R Z5176 u20 20) u84 84),Z869,Z869⟩,⟨Z1791,(R Z5756 u107 107),Z1791,Z1791⟩,⟨(R u57 Z2945 57),Z6652,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4487,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1123,(R Z5294 u117 117),Z1123,Z1123⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5992 u28 28),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u126 Z3208 126),Z6892,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4961,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),Z5433,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2284 76),Z6178,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3521,(R Z7270 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u77 Z682 77),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨(R Z1602 u127 127),(R Z5573 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2613,(R Z6410 u28 28),Z2613,Z2613⟩,⟨Z3735,(R Z7741 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4162 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z5206 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1832,(R Z5784 u117 117),Z1832,Z1832⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4615 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5340 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6032,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z6959,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z575 76),Z4995,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1387,Z5465,Z1387,Z1387⟩,⟨(R u126 Z2390 126),Z6218,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5100 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,Z5612,Z1646,Z1646⟩,⟨(R Z2664 u116 116),Z6468,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3794,(R Z7774 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨(R Z1868 u116 116),Z5818,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3022 57),(R Z6816 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4907 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5374 u90 90),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2186,Z6074,Z2186,Z2186⟩,⟨Z3388,(R (R Z6999 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z591 76),Z5029,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),Z5489,(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨(R u104 Z2498 104),Z6316,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3613,(R Z7593 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5122 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5634 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2744 u61 61),Z6532,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3854,(R Z7821 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4371,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1095,Z5270,Z1095,Z1095⟩,⟨(R (R u38 Z1949 38) u46 46),Z5954,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6861 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4931,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z5401 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,Z6126,Z2247,Z2247⟩,⟨Z3469,(R (R Z7135 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z5060 u20 20) u84 84),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u63 Z1557 63),(R Z5528 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2567,Z6366,Z2567,Z2567⟩,⟨Z3661,(R Z7671 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z808,(R (R (R Z5153 u20 20) u84 84) u117 117),Z808,Z808⟩,⟨Z1752,(R Z5675 u107 107),Z1752,Z1752⟩,⟨(R u63 Z2840 63),Z6580,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5183 u20 20) u84 84) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u107 107),Z5762,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2949 121),Z6670,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4554 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6000,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u63 (R u47 Z3230 47) 63),Z6897,(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨Z493,Z4967,Z493,Z493⟩,⟨Z1370,Z5437,Z1370,Z1370⟩,⟨(R u76 Z2288 76),Z6188,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3528,(R Z7288 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u77 Z686 77),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1606,(R Z5582 u117 117),Z1606,Z1606⟩,⟨Z2632,Z6424,Z2632,Z2632⟩,⟨Z3756,(R Z7747 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4169 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z5214,Z943,Z943⟩,⟨(R Z1839 u40 40),(R (R Z5792 u107 107) u117 117),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2965,Z6750,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),Z4643,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5345 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6044,Z2145,Z2145⟩,⟨Z3353,(R Z6969 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z579 76),Z5000,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,(R Z5469 u117 117),Z1391,Z1391⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6230,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3574,(R Z7523 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u128 128),(R Z5618 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2674,(R Z6486 u116 116),Z2674,Z2674⟩,⟨Z3803,Z7783,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u69 69),Z5239,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨(R u57 Z3032 57),(R Z6839 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1212 120),(R (R Z5378 u90 90) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2193,(R Z6094 u116 116),Z2193,Z2193⟩,⟨Z3415,Z7009,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z595 76),Z5036,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u77 Z1485 77),Z5509,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u57 Z2512 57),Z6324,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,(R Z7603 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z788,(R (R (R Z5129 u20 20) u84 84) u107 107),Z788,Z788⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6542 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3861,(R Z7832 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4399,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R u47 (R u7 Z1992 7) 47),Z5962,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6868,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z446,(R Z4937 u90 90),Z446,Z446⟩,⟨(R u121 Z1280 121),(R Z5410 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6136,Z2254,Z2254⟩,⟨Z3488,Z7154,Z3488,Z3488⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5065 u20 20) u84 84),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u63 Z1563 63),(R Z5547 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2579,Z6374,Z2579,Z2579⟩,⟨Z3679,(R Z7693 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u102 102),Z5681,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2857 120),Z6600,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4059 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5166 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u102 102),Z5691,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6622 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4439,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1113,(R Z5283 u107 107),Z1113,Z1113⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5976,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3197 126),Z6884,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z460,(R (R Z4948 u90 90) u117 117),Z460,Z460⟩,⟨(R Z1312 u28 28),Z5423,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2266 u12 12),Z6154,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3500,Z7220,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R Z5071 u20 20) u84 84),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1582,(R (R Z5555 u107 107) u117 117),Z1582,Z1582⟩,⟨Z2596,(R Z6394 u116 116),Z2596,Z2596⟩,⟨Z3713,Z7729,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4141 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5196 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z5769,Z1818,Z1818⟩,⟨(R u121 Z2954 121),(R Z6710 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4583,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5325 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z6014,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z520 76),(R Z4982 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1376,(R Z5445 u107 107),Z1376,Z1376⟩,⟨(R u77 Z2330 77),Z6198,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3546,Z7427,Z3546,Z3546⟩⟩,⟨⟨Z695,(R (R Z5092 u20 20) u84 84),Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5593,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6446,Z2657,Z2657⟩,⟨Z3778,(R Z7755 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4183 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),Z5223,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1849 104),(R Z5800 u107 107),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6760,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4679 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5353 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),Z6054,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,Z6981,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z584 76),(R Z5017 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),(R Z5476 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6300,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3591,(R Z7562 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z758,(R (R Z5113 u20 20) u84 84),Z758,Z758⟩,⟨(R u1 Z1666 1),Z5625,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6502,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3824,(R Z7801 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z5841,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1228 120),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2204,Z6110,Z2204,Z2204⟩,⟨Z3428,(R Z7025 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u77 Z628 77),Z5045,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u126 Z1536 126),Z5515,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2535 121),(R Z6342 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7621 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u38 Z1724 38),Z5666,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4091,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z5172 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,(R Z5753 u107 107),Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z6638,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4455 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1118,(R Z5288 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z5984,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),Z6889,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4954,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1362 u28 28),(R Z5427 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2281 76),Z6168,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3506,Z7258,Z3506,Z3506⟩⟩,⟨⟨(R u77 Z679 77),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1591,Z5564,Z1591,Z1591⟩,⟨(R Z2610 u116 116),Z6404,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3729,(R Z7737 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4151 u20 20) u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5201 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1826,(R Z5775 u117 117),Z1826,Z1826⟩,⟨(R u121 Z2958 121),Z6719,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4603 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5332 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,(R Z6949 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z545 u107 107),Z4989,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1381,Z5449,Z1381,Z1381⟩,⟨(R u126 Z2380 126),Z6208,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3563,Z7454,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5096 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5609,Z1638,Z1638⟩,⟨(R Z2661 u116 116),Z6460,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3786,(R (R Z7768 u28 28) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,Z5228,Z1024,Z1024⟩,⟨(R u104 Z1857 104),(R (R Z5807 u107 107) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6804 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4904 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z5358 u90 90),Z1184,Z1184⟩,⟨Z2180,Z6066,Z2180,Z2180⟩,⟨Z3384,(R Z6992 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z588 76),(R Z5023 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1458,(R Z5484 u117 117),Z1458,Z1458⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6308,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3596,(R Z7589 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z774,(R (R Z5119 u20 20) u84 84),Z774,Z774⟩,⟨(R u65 Z1692 65),Z5630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2740 u61 61),Z6518,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3835,Z7814,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4315,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1088,Z5256,Z1088,Z1088⟩,⟨(R u38 Z1934 38),Z5855,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6855,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4925,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5395 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6120,Z2243,Z2243⟩,⟨Z3455,Z7046,Z3455,Z3455⟩⟩,⟨⟨(R u77 Z635 77),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1547 u90 90),(R Z5523 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7643 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z800,(R (R Z5150 u20 20) u84 84),Z800,Z800⟩,⟨Z1740,(R Z5672 u107 107),Z1740,Z1740⟩,⟨(R u63 Z2836 63),Z6574,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R (R Z5178 u20 20) u84 84),Z873,Z873⟩,⟨Z1794,(R (R Z5757 u107 107) u117 117),Z1794,Z1794⟩,⟨(R u57 Z2946 57),Z6658,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4490,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1124,Z5296,Z1124,Z1124⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5994,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3209 126),Z6893,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4962 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1366 u28 28),(R Z5434 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2285,Z6182,Z2285,Z2285⟩,⟨Z3524,Z7274,Z3524,Z3524⟩⟩,⟨⟨(R u77 Z683 77),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R Z1603 u127 127),Z5575,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2619,(R Z6412 u28 28),Z2619,Z2619⟩,⟨Z3738,(R Z7742 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4163 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z5210,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1833,(R Z5789 u107 107),Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z6744,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4623,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5342 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6034,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R Z6961 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z576 76),Z4996,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨(R u126 Z2393 126),Z6220,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3569,(R Z7502 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5102 u20 20) u84 84),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1649,(R Z5613 u117 117),Z1649,Z1649⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3799,Z7778,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z87,(R Z4255 u90 90),Z87,Z87⟩,⟨Z1046,Z5235,Z1046,Z1046⟩,⟨Z1871,(R Z5819 u117 117),Z1871,Z1871⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6822,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4908 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1206 u56 56),(R Z5375 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨Z3390,Z7002,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z592 76),Z5030,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),(R Z5490 u117 117),(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6318,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3614,(R (R Z7595 u28 28) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z5636,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2745 u61 61),(R Z6534 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3858,Z7822,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4383,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1098 u30 30),Z5271,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5956,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6863,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4932,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1276 121),(R Z5403 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6130 u28 28),Z2248,Z2248⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z5061 u20 20) u84 84),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1558,(R Z5542 u107 107),Z1558,Z1558⟩,⟨Z2572,Z6368,Z2572,Z2572⟩,⟨Z3672,(R Z7676 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z811,(R (R Z5155 u20 20) u84 84),Z811,Z811⟩,⟨Z1753,(R (R Z5676 u107 107) u117 117),Z1753,Z1753⟩,⟨(R u63 Z2842 63),Z6586,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R Z5185 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,Z5763,Z1814,Z1814⟩,⟨(R u121 Z2950 121),Z6672,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4555 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1128,(R Z5308 u117 117),Z1128,Z1128⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6002,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z6899 u116 116),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4970 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,Z5438,Z1372,Z1372⟩,⟨(R Z2289 u107 107),Z6190,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3531,Z7289,Z3531,Z3531⟩⟩,⟨⟨(R u77 Z687 77),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1614,Z5588,Z1614,Z1614⟩,⟨Z2637,Z6426,Z2637,Z2637⟩,⟨Z3762,(R Z7748 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4170 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,Z5217,Z958,Z958⟩,⟨(R Z1843 u40 40),(R Z5794 u107 107),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6751,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4651,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1167 71),(R Z5346 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6046,Z2151,Z2151⟩,⟨Z3355,(R Z6972 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z580 76),(R Z5012 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,Z5471,Z1392,Z1392⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6232,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3575,(R (R Z7529 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5108 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),(R Z5619 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2680,Z6490,Z2680,Z2680⟩,⟨Z3805,(R Z7792 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5240,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,⟨(R u57 Z3033 57),(R Z6840 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4913 u20 20) u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 Z1217 120),(R Z5380 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u47 Z2194 47),Z6098,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3422,Z7016,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z596 76),(R Z5038 u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u77 Z1487 77),Z5511,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u57 Z2515 57),Z6326,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3619,Z7604,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5130 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1706,(R Z5648 u117 117),Z1706,Z1706⟩,⟨(R u62 Z2781 62),(R Z6548 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3862,Z7839,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5277 u107 107),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z447,(R Z4942 u90 90),Z447,Z447⟩,⟨(R Z1282 u90 90),(R (R Z5413 u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z6138,Z2256,Z2256⟩,⟨Z3489,(R Z7156 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5066 u20 20) u84 84),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u63 Z1566 63),Z5549,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2581,Z6376,Z2581,Z2581⟩,⟨Z3707,(R (R Z7695 u28 28) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u102 102),(R Z5683 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2858 120),Z6602,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4067,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z5167 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5694 u117 117),Z1765,Z1765⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6626,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z268,Z4443,Z268,Z268⟩,⟨Z1114,Z5285,Z1114,Z1114⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5978,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3198 126),Z6886,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4950 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5424,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2267 u12 12),(R Z6162 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3501,(R Z7249 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z5073 u20 20) u84 84) u90 90),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1584,(R Z5557 u107 107),Z1584,Z1584⟩,⟨Z2605,Z6398,Z2605,Z2605⟩,⟨Z3715,(R Z7733 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4142 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z5198 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z5770 u117 117),Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R Z6712 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4591 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5328 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z6016,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,Z6916,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z522 76),Z4985,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1377,Z5446,Z1377,Z1377⟩,⟨(R u77 Z2339 77),Z6200,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3547,Z7437,Z3547,Z3547⟩⟩,⟨⟨Z696,(R (R (R Z5093 u20 20) u84 84) u107 107),Z696,Z696⟩,⟨Z1633,(R Z5594 u117 117),Z1633,Z1633⟩,⟨Z2658,Z6448,Z2658,Z2658⟩,⟨Z3780,(R (R Z7757 u28 28) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4191 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z968 u84 84),Z5225,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1851 104),(R Z5802 u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4687,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6056,Z2171,Z2171⟩,⟨Z3375,(R Z6982 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z585 76),Z5019,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1439 76),(R (R Z5477 u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u47 Z2423 47),Z6302,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3593,(R Z7568 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z761,(R (R Z5115 u20 20) u84 84),Z761,Z761⟩,⟨(R u1 Z1668 1),Z5626,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2729,Z6506,Z2729,Z2729⟩,⟨Z3825,Z7802,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4299 u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5251,Z1077,Z1077⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5843 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6849,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4919 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),(R (R Z5388 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u47 Z2207 47),Z6112,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3430,Z7026,Z3430,Z3430⟩⟩,⟨⟨(R u77 Z629 77),(R Z5047 u117 117),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u126 Z1541 126),Z5516,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z6344 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7622,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5136 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1726,Z5667,Z1726,Z1726⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6566 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4095,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R (R Z5173 u20 20) u84 84),Z859,Z859⟩,⟨Z1789,(R Z5754 u107 107),Z1789,Z1789⟩,⟨(R u57 Z2940 57),(R Z6646 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4463,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1119,Z5290,Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z5988,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),Z6890,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z473,Z4956,Z473,Z473⟩,⟨(R Z1363 u28 28),Z5429,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,Z6174,Z2282,Z2282⟩,⟨Z3517,Z7261,Z3517,Z3517⟩⟩,⟨⟨(R u77 Z680 77),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1600,(R Z5568 u117 117),Z1600,Z1600⟩,⟨Z2611,Z6408,Z2611,Z2611⟩,⟨Z3732,(R (R Z7739 u28 28) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4153 u20 20) u84 84) u107 107),Z35,Z35⟩,⟨Z917,(R Z5202 u90 90),Z917,Z917⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨(R u121 Z2959 121),Z6724,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4607 u107 107) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5334 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,Z6955,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z573 76),Z4992,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1384,(R Z5450 u117 117),Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6210,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3564,(R Z7459 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5097 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5610,Z1640,Z1640⟩,⟨(R Z2662 u116 116),Z6462,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3789,Z7769,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4233,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z5230,Z1027,Z1027⟩,⟨Z1859,(R (R Z5812 u107 107) u117 117),Z1859,Z1859⟩,⟨(R u57 Z3020 57),(R Z6808 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1196,(R Z5361 u90 90),Z1196,Z1196⟩,⟨Z2183,Z6068,Z2183,Z2183⟩,⟨Z3385,(R Z6993 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5025 u107 107) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5486,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u104 Z2491 104),(R Z6310 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3609,(R Z7590 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z778,(R (R Z5120 u20 20) u84 84),Z778,Z778⟩,⟨(R u65 Z1694 65),Z5632,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2741 u61 61),Z6520,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3837,(R Z7817 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4319,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1089,(R Z5268 u107 107),Z1089,Z1089⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5858 u117 117),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6856,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R Z5397 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2244,Z6122,Z2244,Z2244⟩,⟨Z3456,Z7049,Z3456,Z3456⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z5058 u20 20) u84 84),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨Z2560,Z6356,Z2560,Z2560⟩,⟨Z3656,(R Z7646 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5151 u20 20) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1741,(R Z5673 u107 107),Z1741,Z1741⟩,⟨Z2838,Z6576,Z2838,Z2838⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4123 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R (R Z5179 u20 20) u84 84) u117 117),Z882,Z882⟩,⟨Z1797,(R Z5759 u107 107),Z1797,Z1797⟩,⟨(R u57 Z2947 57),Z6660,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4498 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,Z5298,Z1125,Z1125⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5996,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6894,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z484,Z4964,Z484,Z484⟩,⟨Z1368,Z5435,Z1368,Z1368⟩,⟨(R u76 Z2286 76),Z6184,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3525,(R Z7276 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u77 Z684 77),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨(R Z1604 u127 127),(R Z5577 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2620,Z6416,Z2620,Z2620⟩,⟨Z3739,(R Z7744 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4165 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z5212,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1834,(R Z5790 u107 107),Z1834,Z1834⟩,⟨(R u121 Z2963 121),(R Z6746 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4627,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),Z6036,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,Z6962,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z577 76),Z4997,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨(R Z2396 u102 102),(R Z6226 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3570,(R Z7512 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5103 u20 20) u84 84),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1654 u128 128),Z5615,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2668,Z6472,Z2668,Z2668⟩,⟨Z3800,(R Z7780 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,(R Z4259 u90 90),Z88,Z88⟩,⟨Z1051,Z5237,Z1051,Z1051⟩,⟨(R u38 Z1877 38),Z5821,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6827 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4909 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5376 u90 90),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2188,Z6080,Z2188,Z2188⟩,⟨Z3412,Z7003,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z593 76),(R Z5032 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u77 Z1476 77),Z5494,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2507,Z6320,Z2507,Z2507⟩,⟨Z3615,(R Z7596 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5125 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),(R Z5639 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2772,(R Z6536 u28 28),Z2772,Z2772⟩,⟨Z3859,(R Z7828 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4387 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1101 u30 30),Z5272,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R Z3120 u128 128),Z6865,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4933 u117 117),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1277 121),(R (R Z5404 u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z6132 u28 28),Z2250,Z2250⟩,⟨Z3471,Z7148,Z3471,Z3471⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z5063 u20 20) u84 84),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u63 Z1560 63),Z5543,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2573,Z6370,Z2573,Z2573⟩,⟨Z3675,(R Z7688 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1754,(R Z5678 u107 107),Z1754,Z1754⟩,⟨(R u63 Z2843 63),Z6588,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4131 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R (R Z5188 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R Z1815 u107 107),(R Z5764 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2951 121),(R Z6694 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4562,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z5315 u90 90),Z1129,Z1129⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6004,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6900,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4971,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,(R Z5439 u117 117),Z1373,Z1373⟩,⟨Z2295,Z6192,Z2295,Z2295⟩,⟨Z3533,Z7404,Z3533,Z3533⟩⟩,⟨⟨Z689,(R (R Z5088 u20 20) u84 84),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6428,Z2652,Z2652⟩,⟨Z3763,(R Z7750 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4171 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z961,(R Z5218 u117 117),Z961,Z961⟩,⟨(R u104 Z1845 104),(R Z5796 u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6753,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R Z4658 u117 117),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5347 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u46 46),Z6048,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3357,Z6973,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z581 76),Z5014,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1393,(R Z5473 u107 107),Z1393,Z1393⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6294,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3577,(R Z7537 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5109 u20 20) u84 84),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1658 u128 128),(R Z5620 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2687 u56 56),Z6492,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3806,(R Z7796 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5241,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z5833 u117 117),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u57 Z3034 57),(R Z6841 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4914 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1222,(R (R Z5382 u90 90) u107 107),Z1222,Z1222⟩,⟨(R u47 Z2196 47),Z6100,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3424,(R Z7020 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z597 76),Z5040,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1495,(R Z5512 u107 107),Z1495,Z1495⟩,⟨(R u57 Z2518 57),Z6328,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7612,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5131 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1712,(R Z5663 u107 107),Z1712,Z1712⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6554 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3863,(R Z7842 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z247,Z4415,Z247,Z247⟩,⟨Z1107,(R Z5278 u107 107),Z1107,Z1107⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5970,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6879 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z450,(R Z4944 u90 90),Z450,Z450⟩,⟨Z1296,Z5419,Z1296,Z1296⟩,⟨Z2259,Z6142,Z2259,Z2259⟩,⟨Z3491,Z7195,Z3491,Z3491⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z5067 u20 20) u84 84),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1574,(R Z5551 u107 107),Z1574,Z1574⟩,⟨Z2582,Z6378,Z2582,Z2582⟩,⟨Z3708,Z7701,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),Z5687,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6606,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36870 ok36870)
