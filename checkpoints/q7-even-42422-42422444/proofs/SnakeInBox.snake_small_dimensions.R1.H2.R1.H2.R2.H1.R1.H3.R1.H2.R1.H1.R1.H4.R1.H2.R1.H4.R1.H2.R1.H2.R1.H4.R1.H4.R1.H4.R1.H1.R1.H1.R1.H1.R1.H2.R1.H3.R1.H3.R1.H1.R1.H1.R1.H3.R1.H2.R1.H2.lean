import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23253 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150485864056349065240) (lf 90117) (lf 90117)) (node (lf 59926672416781) (lf 136347495530560) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098995421161226388) (lf 936836693758705690) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162383)) (node (node (lf 1155085) (lf 125351037075496) (lf 1155085) (lf 1155085)) (node (lf 12416639155) (lf 134700912934920) (lf 12416639155) (lf 12416639155)) (node (lf 12913153249393756454942) (lf 855777393594843178) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178833)) (node (node (lf 12282175635) (lf 1116992771199516724) (lf 12282175635) (lf 12282175635)) (node (lf 125907571875973) (lf 134701315325990) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720617126) (lf 100059182333963)) (node (node (lf 2886000675) (lf 8412616117599299239990) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 6272559594774731063308) (lf 44535388872717) (lf 44535388872717)) (lf 958565) (lf 1035944469373550603))) (node (node (node (lf 1597587) (lf 819749693805658152) (lf 1597587) (lf 1597587)) (node (lf 846773498580123788) (lf 1008916274136842312) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 66526963769417) (lf 91270203375654) (lf 66526963769417) (lf 66526963769417)) (lf 3227941)) (node (node (lf 1433739) (lf 819749693805723692) (lf 1433739) (lf 1433739)) (node (lf 1414164371814629418) (lf 1103489670241091596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709890896033) (lf 936856486981271620) (lf 123709890896033) (lf 123709890896033)) (lf 3277151)) (node (node (lf 12416393365) (lf 126450682822708) (lf 12416393365) (lf 12416393365)) (node (lf 127007486189767) (lf 134703328591940) (lf 127007486189767) (lf 127007486189767)) (lf 16040681643) (lf 9328607284)) (node (node (lf 55528894341157) (lf 8412724203990356328502) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448523) (lf 891800696545394700) (lf 14027448523) (lf 14027448523)) (lf 16577781943) (lf 83566776352792))) (node (node (node (lf 10000375941) (lf 100059853537320) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 981901273039798348) (lf 16040468655) (lf 16040468655)) (node (lf 122610379350219) (lf 104464342777918) (lf 122610379350219) (lf 122610379350219)) (lf 3424565)) (node (node (lf 14026940557) (lf 954857684640202796) (lf 14026940557) (lf 14026940557)) (node (lf 105015575691422) (lf 1103512760522489876) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859779) (lf 891817186803892286) (lf 1859779) (lf 1859779)) (lf 3342703)) (node (node (lf 119857170497674) (lf 1026937269984591924) (lf 119857170497674) (lf 119857170497674)) (node (lf 57729796874309) (lf 747685508200841224) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055) (lf 100064886784054)) (node (node (lf 127005875364007) (lf 1117002666804314170) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448521) (lf 891789697939456012) (lf 14027448521) (lf 14027448521)) (lf 2007261) (lf 83567984410648))) (node (node (node (lf 79791760605869320014209030) (lf 109955995140136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3557187619) (lf 8486511196778003169364) (lf 3557187619) (lf 3557187619)) (node (lf 6510321741) (lf 828759099599880230) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 12013756563) (lf 9150566939844758159404) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 1103473179177041956) (lf 15235342531) (lf 15235342531)) (lf 1892455) (lf 3416479)) (node (node (lf 12819095707) (lf 981884780365168694) (lf 12819095707) (lf 12819095707)) (node (lf 110514207752328) (lf 7305766411889671651336) (lf 110514207752328) (lf 110514207752328)) (lf 811059) (lf 136347495383051)) (node (node (lf 10920940892388331913224) (lf 1117015860944044090) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1728707) (lf 792714904183635988) (lf 1728707) (lf 1728707)) (lf 3252619) (lf 954846689523875864)))) (node (node (node (node (lf 286731) (lf 8043735262827291246616) (lf 286731) (lf 286731)) (node (lf 11068532859376786243596) (lf 1035944469373550656) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728711) (lf 7010528444612839030810) (lf 1728711) (lf 1728711)) (lf 3293455)) (node (node (lf 774698310208405636) (lf 1008922871206674472) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388647) (lf 1103489669972656136) (lf 12282388647) (lf 12282388647)) (node (lf 14967070927) (lf 891813893100847152) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 1499289) (lf 116553870164020) (lf 1499289) (lf 1499289)) (node (lf 1026930679425286276) (lf 134701986283568) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 57731273498665) (lf 125353654517800)) (node (node (lf 15235063971) (lf 981884780365316150) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939107644646129676) (lf 7231790286609372577804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007269) (lf 1117012563684425818))) (node (node (node (lf 872488965) (lf 1026915279751708712) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 8412670170690432434248) (lf 3288719403) (lf 3288719403)) (node (lf 12691792317210304249880) (lf 96767761383472) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309863)) (node (node (lf 1695919) (lf 1026915279751774252) (lf 1695919) (lf 1695919)) (node (lf 1548460) (lf 134699570495500) (lf 1548460) (lf 1548460)) (node (lf 1153045214564941984) (lf 108864000032838) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490145)) (node (node (lf 88520954912905) (lf 1008916274136809524) (lf 88520954912905) (lf 88520954912905)) (node (lf 1646665) (lf 134704133767248) (lf 1646665) (lf 1646665)) (lf 15973564586) (lf 116557561364532)) (node (node (lf 94569074278532) (lf 5100798010) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 738667310608580620) (lf 13893198023) (lf 13893198023)) (lf 1693419988264583272) (lf 1008889885857480728))) (node (node (node (lf 13221666949) (lf 1008906378532012072) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 1008926169741606988) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 111061412544586) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 11879587985) (lf 1116987273641459756) (lf 11879587985) (lf 11879587985)) (node (lf 175926223028272) (lf 134701181567012) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 891820484265033796) (lf 57731139018789) (lf 57731139018789)) (lf 3252619)) (node (node (lf 156136825372684) (lf 1026940568519524404) (lf 156136825372684) (lf 156136825372684)) (node (lf 57729259970569) (lf 936836692550746120) (lf 57729259970569) (lf 57729259970569)) (lf 17248690353) (lf 4295442443)) (node (node (lf 126456052433063) (lf 125351037075514) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027399313) (lf 693635712381304852) (lf 14027399313) (lf 14027399313)) (lf 7986864223) (lf 1026904284635496472))) (node (node (node (lf 109960827576452) (lf 123151745286184) (lf 109960827576452) (lf 109960827576452)) (node (lf 100067571941522) (lf 9150621005030519259220) (lf 100067571941522) (lf 100067571941522)) (node (lf 761933) (lf 909828290939273254) (lf 761933) (lf 761933)) (lf 3178821)) (node (node (lf 5704458261) (lf 8486529189186280128556) (lf 5704458261) (lf 5704458261)) (node (lf 1613893) (lf 1103489671851704356) (lf 1613893) (lf 1613893)) (lf 57731273252903) (lf 3539325)) (node (node (lf 14966841503) (lf 1116992771199549494) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 882780299661443080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007267) (lf 116553870213127)) (node (node (lf 10994520702000933650442) (lf 109956263641152) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1744981) (lf 936849887495585812) (lf 1744981) (lf 1744981)) (lf 3547567) (lf 1035911484024504344)))) (node (node (node (node (lf 1138821) (lf 9150539907251877609496) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 1117012562409111616) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023623) (lf 101165405241370) (lf 2023623) (lf 2023623)) (lf 3490073)) (node (node (lf 253969) (lf 1008926169741606952) (lf 253969) (lf 253969)) (node (lf 12416630936) (lf 134699302060040) (lf 12416630936) (lf 12416630936)) (node (lf 53332690018385) (lf 909823887658270768) (lf 53332690018385) (lf 53332690018385)) (lf 3178841)) (node (node (lf 100066162573458) (lf 126450682773556) (lf 100066162573458) (lf 100066162573458)) (node (lf 1630279) (lf 134703731900490) (lf 1630279) (lf 1630279)) (lf 66527500738633) (lf 136348770959400)) (node (node (lf 12013887651) (lf 8043735279319965663286) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 666609716570521612) (lf 5436465223) (lf 5436465223)) (lf 8121147447) (lf 1117015862219309152))) (node (node (node (lf 1409392645) (lf 4295393320) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 8412697192288196706376) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 108864000491590) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 3288473613) (lf 8486322023603420708908) (lf 3288473613) (lf 3288473613)) (node (lf 4362592311) (lf 134702523645972) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 114361558040656) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 828750302635262088) (lf 116553870311476) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (lf 7315497005) (lf 126450682724363)) (node (node (lf 1026915284114751620) (lf 125351036977210) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 855785093665898508) (lf 16040714439) (lf 16040714439)) (lf 1153058410315284664) (lf 7379472332187444281368))) (node (node (node (lf 581639) (lf 4295442472) (lf 581639) (lf 581639)) (node (lf 35737416605737) (lf 1026943867054456908) (lf 35737416605737) (lf 35737416605737)) (node (lf 990912328639266970) (lf 765702102512386084) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035)) (node (node (lf 1812111379) (lf 8486403088396713525292) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 134702926397502) (lf 5033730115) (lf 5033730115)) (node (lf 107598678058756990325784612) (lf 107759119564868) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3449251)) (node (node (lf 4228112411) (lf 1117015860944044084) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745161) (lf 828753600028393480) (lf 57730333745161) (lf 57730333745161)) (lf 140753461969072) (lf 5100748811)) (node (node (lf 57727112241189) (lf 1026937269984591930) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 936836693356052500) (lf 6107603027) (lf 6107603027)) (lf 210014640521278) (lf 7379517368183718068248))) (node (node (node (lf 106507) (lf 109956263641128) (lf 106507) (lf 106507)) (node (lf 1387172460461588500) (lf 9150612001129799385178) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 101166210678822) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 117108257235091) (lf 100059853537332) (lf 117108257235091) (lf 117108257235091)) (node (lf 55531042086981) (lf 134701180977188) (lf 55531042086981) (lf 55531042086981)) (lf 127008828350631) (lf 3441023)) (node (node (lf 1008894837821472912) (lf 981884780365217846) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14698537163) (lf 891787499989942280) (lf 14698537163) (lf 14698537163)) (lf 2023635) (lf 123151745286155)) (node (node (lf 783720904639398026) (lf 1026930672914726976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726248130400632900) (lf 855765298966937620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227913) (lf 954846689523925016)))) (node (node (node (node (lf 1204363) (lf 9150593950447406153752) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 1117018059967332416) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287332377) (lf 101166076919844) (lf 53332287332377) (lf 53332287332377)) (lf 3391773)) (node (node (lf 1302673) (lf 1117015860944044072) (lf 1302673) (lf 1302673)) (node (lf 136351858475160) (lf 1103472078054785036) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401323098192) (lf 999903583229689918) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391835)) (node (node (lf 153937533673480) (lf 116553870213172) (lf 153937533673480) (lf 153937533673480)) (node (lf 12027736546106405347334) (lf 134702925807678) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 13282128667113555558440) (lf 94567328596012)) (node (node (lf 29140078370853) (lf 8265123229802647207990) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989323) (lf 6051225687487578062860) (lf 6375989323) (lf 6375989323)) (lf 16712130791) (lf 1117018061242564708))) (node (node (node (lf 9463472261) (lf 125351036878888) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 9150593976835685220424) (lf 7449600047) (lf 7449600047)) (node (lf 12765570287955625001034) (lf 122058140024926) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211569)) (node (node (lf 5436219409) (lf 1008900880973905964) (lf 5436219409) (lf 5436219409)) (node (lf 105015575691422) (lf 1103496267847827476) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 130854232637528) (lf 15369789603) (lf 15369789603)) (lf 3342697)) (node (node (lf 120407194820755) (lf 126450682921012) (lf 120407194820755) (lf 120407194820755)) (node (lf 57730333745223) (lf 828743704423596040) (lf 57730333745223) (lf 57730333745223)) (lf 1958095) (lf 100059450884103)) (node (node (lf 88859811084653856798556166) (lf 954873077803057210) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553310987325458780586000) (lf 936849886958714892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 208914994790492) (lf 819738698689445912))) (node (node (node (lf 79790579942186610048679940) (lf 123151745237032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318457409680) (lf 1117019159478976588) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241869909) (lf 101166076461092) (lf 6241869909) (lf 6241869909)) (lf 3522875)) (node (node (lf 14161191059) (lf 8412670155297269645356) (lf 14161191059) (lf 14161191059)) (node (lf 14161584323) (lf 16442982488) (lf 14161584323) (lf 14161584323)) (node (lf 134155788370116) (lf 108858631192646) (lf 134155788370116) (lf 134155788370116)) (lf 3187075)) (node (node (lf 1319071) (lf 100059853570102) (lf 1319071) (lf 1319071)) (node (lf 114912455598217) (lf 891813890416492552) (lf 114912455598217) (lf 114912455598217)) (lf 974947) (lf 123154631229498)) (node (node (lf 26940786647049) (lf 1026940568519524410) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698586323) (lf 828753600833699860) (lf 14698586323) (lf 14698586323)) (lf 2105569) (lf 9150404799263056248856))) (node (node (node (lf 1155211) (lf 1035937872303685672) (lf 1155211) (lf 1155211)) (node (lf 1396180759832092722) (lf 9150621011627589025888) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 6510338127) (lf 792726998811541546) (lf 6510338127) (lf 6510338127)) (lf 3162443)) (node (node (lf 116558434312338) (lf 981884780365135924) (lf 116558434312338) (lf 116558434312338)) (node (lf 125907571876035) (lf 101166210785318) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846534) (lf 83572212269080)) (node (node (lf 123156108083344) (lf 1116992771199598646) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928820162635) (lf 5682263784414951669772) (lf 59928820162635) (lf 59928820162635)) (lf 1728691) (lf 126450682920971)) (node (node (lf 59926672416811) (lf 119852807848000) (lf 59926672416811) (lf 59926672416811)) (node (lf 117112149942421) (lf 936830092259754004) (lf 117112149942421) (lf 117112149942421)) (lf 3178765) (lf 7822320290746845429784))))) (node (node (node (node (node (lf 286725) (lf 981868287690899480) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 981901273039798336) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 87971265708058) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211535)) (node (node (lf 5167521805) (lf 126450682921000) (lf 5167521805) (lf 5167521805)) (node (lf 12819308727) (lf 1103472077786349576) (lf 12819308727) (lf 12819308727)) (node (lf 15101321435) (lf 891806190613872682) (lf 15101321435) (lf 15101321435)) (lf 3244369)) (node (node (lf 1253523) (lf 4295442484) (lf 1253523) (lf 1253523)) (node (lf 125908377182341) (lf 1103512761730449446) (lf 125908377182341) (lf 125908377182341)) (lf 9076870067985174806694) (lf 3892641803)) (node (node (lf 11208532131) (lf 8486403093894271664182) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140365) (lf 6493920523659648335884) (lf 51132727140365) (lf 51132727140365)) (lf 958549) (lf 1117009265149542484))) (node (node (node (lf 1597603) (lf 94562295316520) (lf 1597603) (lf 1597603)) (node (lf 846771849111306380) (lf 1026930672914759752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287234073) (lf 101166479573034) (lf 53332287234073) (lf 53332287234073)) (lf 3162407)) (node (node (lf 1695883) (lf 94562295382060) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629402) (lf 1103490769752735756) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 141302345375905) (lf 107764488273988) (lf 141302345375905) (lf 141302345375905)) (lf 3318163)) (node (node (lf 10805780617) (lf 136347495432244) (lf 10805780617) (lf 10805780617)) (node (lf 15503794375) (lf 134703462678598) (lf 15503794375) (lf 15503794375)) (lf 15235375275) (lf 4295393291)) (node (node (lf 88255274378863047984037892) (lf 9150593966940080570422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448519) (lf 936836692819181580) (lf 14027448519) (lf 14027448519)) (lf 2023607) (lf 900803493189976088))) (node (node (node (lf 11074117765) (lf 900819985864507432) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 1008922871206674508) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350171) (lf 107762877661252) (lf 122610379350171) (lf 122610379350171)) (lf 3473717)) (node (node (lf 10805715081) (lf 981879282807078956) (lf 10805715081) (lf 10805715081)) (node (lf 105015575691422) (lf 134700913082394) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859747) (lf 909831584239665214) (lf 1859747) (lf 1859747)) (lf 3482023)) (node (node (lf 981871590588432522) (lf 1035944469373550644) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120437257) (lf 792721504474628104) (lf 44535120437257) (lf 44535120437257)) (lf 16040911023) (lf 981884783653765174)) (node (node (lf 100067236438178) (lf 116553870311482) (lf 100067236438178) (lf 100067236438178)) (node (lf 15101206735) (lf 909804096448970764) (lf 15101206735) (lf 15101206735)) (lf 2007229) (lf 954846689523826712))) (node (node (node (lf 110511187435657) (lf 5100797992) (lf 110511187435657) (lf 110511187435657)) (node (lf 3959873587) (lf 9150593983432754987092) (lf 3959873587) (lf 3959873587)) (node (lf 794717) (lf 855785095410728998) (lf 794717) (lf 794717)) (lf 3506497)) (node (node (lf 14161240211) (lf 8412724198492798189612) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 1103475378200330276) (lf 14161633475) (lf 14161633475)) (lf 57731273482279) (lf 3441021)) (node (node (lf 14966579355) (lf 1008906378532044854) (lf 14966579355) (lf 14966579355)) (node (lf 114362699792520) (lf 7674701293364533772296) (lf 114362699792520) (lf 114362699792520)) (lf 679987) (lf 109955995140107)) (node (node (lf 1400875) (lf 1035953265466703930) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 855785094202769428) (lf 1728659) (lf 1728659)) (lf 3318163) (lf 981868287690752024)))) (node (node (node (node (lf 548875) (lf 8265096191712208519192) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 1117009263874179136) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716423) (lf 765696604954247194) (lf 16577716423) (lf 16577716423)) (lf 3326223)) (node (node (lf 79174300680324) (lf 1026937269984591912) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819292327) (lf 1103490769484300296) (lf 12819292327) (lf 12819292327)) (node (lf 14967070879) (lf 101166881636400) (lf 14967070879) (lf 14967070879)) (lf 3424597)) (node (node (lf 1302675) (lf 119852807700532) (lf 1302675) (lf 1302675)) (node (lf 8412670170696942895236) (lf 134702926594110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500755017) (lf 126450682626059)) (node (node (lf 11476983971) (lf 1026920777310109750) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114897932) (lf 7305577262904345001996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007253) (lf 1026943869671735392))) (node (node (node (lf 1409359877) (lf 1116987273641295912) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 8486457146985404858440) (lf 3288719399) (lf 3288719399)) (node (lf 12691900407449987481624) (lf 96767761514544) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3326247)) (node (node (lf 927837191354318986) (lf 1035922479140732972) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1564735) (lf 1103466581033435156) (lf 1564735) (lf 1564735)) (node (lf 1153045214564843680) (lf 1071965575314260038) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3514795)) (node (node (lf 101715631349909) (lf 1026930672914726964) (lf 101715631349909) (lf 101715631349909)) (node (lf 44535120453701) (lf 134704133898320) (lf 44535120453701) (lf 44535120453701)) (lf 15168258218) (lf 123151745187851)) (node (node (lf 125355869642914) (lf 116553870213178) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 828753600296828940) (lf 14966972619) (lf 14966972619)) (lf 1693419988264583256) (lf 1026904284635398168))) (node (node (node (lf 13221798021) (lf 1026920777309929512) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 1026940568519524428) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867210) (lf 114359947427920) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408183)) (node (node (lf 14027071633) (lf 900814488574951468) (lf 14027071633) (lf 14027071633)) (node (lf 21475369008) (lf 134701986873392) (lf 21475369008) (lf 21475369008)) (node (lf 59930162274341) (lf 891820485338775620) (lf 59930162274341) (lf 59930162274341)) (lf 3375481)) (node (node (lf 1279072873453092876) (lf 1117012562409111604) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 57730333810761) (lf 87970057748488) (lf 57730333810761) (lf 57730333810761)) (lf 17181819088) (lf 9328656442)) (node (node (lf 1035927981531652258) (lf 136347495530554) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101206673) (lf 101165808386068) (lf 15101206673) (lf 15101206673)) (lf 7449862207) (lf 1035911484024455192))) (node (node (node (lf 109961364447364) (lf 125351036977192) (lf 109961364447364) (lf 109961364447364)) (node (lf 1387172460461703204) (lf 8412724223781565628506) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305051) (lf 936849888703545382) (lf 15101305051) (lf 15101305051)) (lf 3195205)) (node (node (lf 46732801155093) (lf 9150611975841031946284) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734412161093) (lf 1103490771363348516) (lf 46734412161093) (lf 46734412161093)) (lf 61029808136231) (lf 3359103)) (node (node (lf 123705863954585) (lf 900819985864589366) (lf 123705863954585) (lf 123705863954585)) (node (lf 12175202411205714526218) (lf 882780300735184904) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007251) (lf 116553870213131)) (node (node (lf 11745468587) (lf 954873077803057216) (lf 11745468587) (lf 11745468587)) (node (lf 48933972369429) (lf 101165002588180) (lf 48933972369429) (lf 48933972369429)) (lf 3383707) (lf 1116976278525132824)))) (node (node (node (node (lf 1204357) (lf 9150566928849641881624) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 1026943867054456896) (lf 103915460059277) (lf 103915460059277)) (node (lf 135254830104774) (lf 7231979445490303877146) (lf 135254830104774) (lf 135254830104774)) (lf 3195163)) (node (node (lf 647185) (lf 1117012562409111592) (lf 647185) (lf 647185)) (node (lf 16644513974) (lf 1103463281961631756) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457348696) (lf 891817192172601406) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211609)) (node (node (lf 1253401) (lf 136347495383092) (lf 1253401) (lf 1253401)) (node (lf 12027628456416746422278) (lf 134704134553680) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 66527500738601) (lf 94561490010123)) (node (node (lf 15235113123) (lf 8265096208204882935862) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 8191020978444014092300) (lf 6376005711) (lf 6376005711)) (lf 974951) (lf 1035953265466703883))) (node (node (node (lf 2483134469) (lf 109955995041832) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 9150566955237920948296) (lf 4228243499) (lf 4228243499)) (node (lf 51133398212635) (lf 111063023747146) (lf 51133398212635) (lf 51133398212635)) (lf 3391789)) (node (node (lf 5435957261) (lf 900814488306401324) (lf 5435957261) (lf 5435957261)) (node (lf 4362592303) (lf 1103486372243030036) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 114361558171728) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 1269787) (lf 119852807847988) (lf 1269787) (lf 1269787)) (node (lf 48933703852103) (lf 720652915320127496) (lf 48933703852103) (lf 48933703852103)) (lf 1957999) (lf 136347495333895)) (node (node (lf 125355869642884) (lf 126450682822714) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040845519) (lf 882806691430170636) (lf 16040845519) (lf 16040845519)) (lf 136905708437688) (lf 7822194189957278826520))) (node (node (node (lf 1122313) (lf 109955995090984) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 1117015860944044108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999919527894007962) (lf 828759099465662500) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391803)) (node (node (lf 1220755) (lf 954857684640301100) (lf 1220755) (lf 1220755)) (node (lf 5033746499) (lf 134703329050692) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 909835982286176326) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473785)) (node (node (lf 6375596059) (lf 1035953265466703924) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614661) (lf 828759097586614280) (lf 114912455614661) (lf 114912455614661)) (lf 17181573296) (lf 9328754746)) (node (node (lf 26940786663433) (lf 1035944469373550650) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107586627) (lf 87970863054868) (lf 6107586627) (lf 6107586627)) (lf 210014103650366) (lf 7822239225953552613400))) (node (node (node (lf 221195) (lf 954873077803057192) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 9150621008329054142554) (lf 1499191) (lf 1499191)) (node (lf 53332690034767) (lf 1071957877524906022) (lf 53332690034767) (lf 53332690034767)) (lf 3260743)) (node (node (lf 117108257235077) (lf 900819985864507444) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926090784102505085681668) (lf 1103503965503078436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805726941351) (lf 3506559)) (node (node (lf 123156108132504) (lf 1008906378532094006) (lf 123156108132504) (lf 123156108132504)) (node (lf 14698504387) (lf 936823495189987336) (lf 14698504387) (lf 14698504387)) (lf 2023603) (lf 125351036977163)) (node (node (lf 1417261) (lf 1035937872303685696) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 882786896731209748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260681) (lf 981868287690801176)))) (node (node (node (node (lf 1335435) (lf 8486529178191163850776) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1117019159478976576) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426865737) (lf 90170691616804) (lf 66526426865737) (lf 66526426865737)) (lf 3440925)) (node (node (lf 1433745) (lf 1035953265466703912) (lf 1433745) (lf 1433745)) (node (lf 16644513944) (lf 1103473177566429196) (lf 16644513944) (lf 16644513944)) (node (lf 123710025212113) (lf 104465953521726) (lf 123710025212113) (lf 123710025212113)) (lf 3440987)) (node (node (lf 1261056275853246472) (lf 119852807749684) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12027736546106338197510) (lf 1103490773510832196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13282196222757233557544) (lf 94562295316491)) (node (node (lf 55528357437477) (lf 8412697182392592056374) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989319) (lf 7010456379322219577356) (lf 6375989319) (lf 6375989319)) (lf 2040055) (lf 1117019159478976523))) (node (node (node (lf 10000343173) (lf 126450682724392) (lf 10000343173) (lf 10000343173)) (node (lf 11879702699) (lf 8486529204579442917448) (lf 11879702699) (lf 11879702699)) (node (lf 12765570287955625000986) (lf 12349341800) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244337)) (node (node (lf 9731940489) (lf 1026915279751823404) (lf 9731940489) (lf 9731940489)) (node (lf 12819284142) (lf 134700107235348) (lf 12819284142) (lf 12819284142)) (node (lf 1892579) (lf 130854232637544) (lf 1892579) (lf 1892579)) (lf 3162479)) (node (node (lf 86871821664394) (lf 136347495530548) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933166964745) (lf 666607517547266056) (lf 48933166964745) (lf 48933166964745)) (lf 1958063) (lf 100059450884107)) (node (node (lf 88859811120682653817520134) (lf 981894675969933370) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396576851988690042896) (lf 101164465717260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105589) (lf 83566776451096))) (node (node (node (lf 79791760533807327459983364) (lf 125351036928040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 8412697198885266473044) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 891802892078989348) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 1269907) (lf 8486457131592242069548) (lf 1269907) (lf 1269907)) (node (lf 15235326147) (lf 134705073881182) (lf 15235326147) (lf 15235326147)) (node (lf 134155788370084) (lf 936859779073704010) (lf 134155788370084) (lf 134155788370084)) (lf 3219847)) (node (node (lf 12819112095) (lf 900819985864540214) (lf 12819112095) (lf 12819112095)) (node (lf 114362699792580) (lf 936849886690279432) (lf 114362699792580) (lf 114362699792580)) (lf 974931) (lf 125351036928011)) (node (node (lf 57727649128485) (lf 1117012562409111610) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916739) (lf 828755799856988180) (lf 14295916739) (lf 14295916739)) (lf 3187075) (lf 83567179153432))) (node (node (node (lf 1269899) (lf 1117002666804314152) (lf 1269899) (lf 1269899)) (node (lf 1396180759362289702) (lf 9150621013826612281444) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510338079) (lf 855785095679164458) (lf 6510338079) (lf 6510338079)) (lf 3342667)) (node (node (lf 954846693886673028) (lf 1008906378532012084) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182403) (lf 134702523793446) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720846502) (lf 83572212318232)) (node (node (lf 1335331) (lf 900819986133090358) (lf 1335331) (lf 1335331)) (node (lf 44535388921869) (lf 720657313635139596) (lf 44535388921869) (lf 44535388921869)) (lf 1108019663920054450) (lf 136347495530507)) (node (node (lf 24741897609229) (lf 123151745384512) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 101165808435226) (lf 121510330671253) (lf 121510330671253)) (lf 3195149) (lf 8265042148516679974936))))) (node (node (node (node (node (lf 548869) (lf 1026904284635693080) (lf 548869) (lf 548869)) (node (lf 11068532859376786292772) (lf 1008922871206674496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1098999269653250196) (lf 999887088542007322) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244303)) (node (node (lf 5167751181) (lf 136347495530536) (lf 5167751181) (lf 5167751181)) (node (lf 12416639143) (lf 1103478674856214536) (lf 12416639143) (lf 12416639143)) (node (lf 15101321423) (lf 909820589123387434) (lf 15101321423) (lf 15101321423)) (lf 3342673)) (node (node (lf 12282224793) (lf 109955995090996) (lf 12282224793) (lf 12282224793)) (node (lf 1026937276696404162) (lf 1103496269324222506) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 66527500755045) (lf 9328607272)) (node (node (lf 11476967587) (lf 9150485880549023481910) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162573) (lf 828743704692031500) (lf 59928820162573) (lf 59928820162573)) (lf 958517) (lf 1008926172627337306))) (node (node (node (lf 873787397950750852) (lf 94563100622888) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846773498580074636) (lf 1117002666804346952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526963769369) (lf 93469226500138) (lf 66526963769369) (lf 66526963769369)) (lf 3211559)) (node (node (lf 1433759) (lf 900814488306352172) (lf 1433759) (lf 1433759)) (node (lf 1414164371814563866) (lf 1103496267310956556) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1153045214564942032) (lf 936857586492899398) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408225)) (node (node (lf 12416458905) (lf 109956263641140) (lf 12416458905) (lf 12416458905)) (node (lf 15503777987) (lf 134703462809670) (lf 15503777987) (lf 15503777987)) (lf 15973761226) (lf 9328656436)) (node (node (lf 125905692565667) (lf 8486529194683838267446) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 87970326183948) (lf 14966989007) (lf 14966989007)) (lf 2039929) (lf 83567984312344))) (node (node (node (lf 13221601413) (lf 100060658843688) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 1026937269984591948) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066955) (lf 936857584882286662) (lf 122610245066955) (lf 122610245066955)) (lf 3506485)) (node (node (lf 11879456905) (lf 1026915279751872556) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028272) (lf 134702523695130) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 936853182003937342) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 1812111373) (lf 1117009263874179124) (lf 1812111373) (lf 1812111373)) (node (lf 57730333745221) (lf 101165808287752) (lf 57730333745221) (lf 57730333745221)) (lf 17248936113) (lf 1026920779927552054)) (node (node (lf 126455515504802) (lf 119852807847994) (lf 126455515504802) (lf 126455515504802)) (node (lf 15101206729) (lf 828747003763834900) (lf 15101206729) (lf 15101206729)) (lf 1810621) (lf 981868287690702872))) (node (node (node (lf 83572548509828) (lf 116553870213160) (lf 83572548509828) (lf 83572548509828)) (node (lf 12282388643) (lf 8486529211176512684116) (lf 12282388643) (lf 12282388643)) (node (lf 6241820749) (lf 882806693175001126) (lf 6241820749) (lf 6241820749)) (lf 3522881)) (node (node (lf 1220629) (lf 8486511174787770613804) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 134702523777060) (lf 15235375299) (lf 15235375299)) (lf 61029942616135) (lf 3473789)) (node (node (lf 1564831) (lf 1026920777309962294) (lf 1564831) (lf 1564831)) (node (lf 114362699776136) (lf 855758701897170952) (lf 114362699776136) (lf 114362699776136)) (lf 13651122103079349665842) (lf 109960491499584)) (node (node (lf 10994466657705893576714) (lf 1117018059967332410) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 891813891221798932) (lf 14698569923) (lf 14698569923)) (lf 3449251) (lf 1008889885857628184)))) (node (node (node (node (lf 548899) (lf 8412670144302153367576) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 1008926169741606976) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827015) (lf 855785094605422618) (lf 1827015) (lf 1827015)) (lf 3408153)) (node (node (lf 94567664820362) (lf 1035944469373550632) (lf 94567664820362) (lf 94567664820362)) (node (lf 9076653869361651925158) (lf 1103496267042521096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 101166881767472) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490133)) (node (node (lf 1499283) (lf 123151745237044) (lf 1499283) (lf 1499283)) (node (lf 1026937276495052932) (lf 134703329247300) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 66527500754985) (lf 126453166161960)) (node (node (lf 12013854883) (lf 1035927976699068470) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 7453151215494289850380) (lf 1695823) (lf 1695823)) (lf 991351) (lf 1035951066443415563))) (node (node (node (lf 2483101701) (lf 100059182432296) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 9150539933640156676168) (lf 4228259887) (lf 4228259887)) (node (lf 12691900403601361141784) (lf 104465953980478) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3457321)) (node (node (lf 1187857) (lf 1116987273641361452) (lf 1187857) (lf 1187857)) (node (lf 35738356244535) (lf 134700913033236) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214430625952) (lf 936859785516154954) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3539297)) (node (node (lf 101715094446217) (lf 1035937872303685684) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933166964805) (lf 16442523736) (lf 48933166964805) (lf 48933166964805)) (lf 7315693645) (lf 123154631229492)) (node (node (lf 1026915284114751620) (lf 119852807749690) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 765688908372852748) (lf 16040714443) (lf 16040714443)) (lf 1693419988130267224) (lf 1035911484024356888))) (node (node (node (lf 73735) (lf 1035927976698888232) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 1035947767908483148) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867162) (lf 130852622024792) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424567)) (node (node (lf 14027202705) (lf 7822320301741961707564) (lf 14027202705) (lf 14027202705)) (node (lf 1597507) (lf 12349341813) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 936856480538820676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408249)) (node (node (lf 156136825323532) (lf 1026943867054456884) (lf 156136825323532) (lf 156136825323532)) (node (lf 48933703852041) (lf 87970057879560) (lf 48933703852041) (lf 48933703852041)) (lf 17181819056) (lf 109960491499578)) (node (node (lf 26940786663461) (lf 981901273039798330) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229322158224) (lf 855771900063236116) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 210014640652382) (lf 1116976278525083672))) (node (node (node (lf 109961364504713) (lf 126450682822696) (lf 109961364504713) (lf 109961364504713)) (node (lf 1387172460461703188) (lf 8486511200076538052698) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853205) (lf 101166210547750) (lf 14832853205) (lf 14832853205)) (lf 3162439)) (node (node (lf 5704425477) (lf 9150620983040286703660) (lf 5704425477) (lf 5704425477)) (node (lf 55530505183301) (lf 1103492970386636836) (lf 55530505183301) (lf 55530505183301)) (lf 108203214782563847118798886) (lf 3383707)) (node (node (lf 123705863905425) (lf 100060658925622) (lf 123705863905425) (lf 123705863905425)) (node (lf 12175256455500754599946) (lf 7674737322161552801800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007219) (lf 116557561364544)) (node (node (lf 11611234467) (lf 981894675969933376) (lf 11611234467) (lf 11611234467)) (node (lf 51133264076821) (lf 1071957876316946452) (lf 51133264076821) (lf 51133264076821)) (lf 3178761) (lf 900803493190172696)))) (node (node (node (node (lf 1335429) (lf 8412724187497681911832) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1117015860944044096) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287332425) (lf 7453340374375221149722) (lf 53332287332425) (lf 53332287332425)) (lf 3277083)) (node (node (lf 81605370723245044590002182) (lf 1026943867054456872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136351858475160) (lf 87970326421516) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457348688) (lf 936853188446388286) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277145)) (node (node (lf 48929945329673) (lf 109955995140148) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217785703672605851654) (lf 16443179096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731139051561) (lf 819749699509993516)) (node (node (lf 1351717) (lf 8412670160794827784246) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 666609717644263436) (lf 7449747535) (lf 7449747535)) (lf 974903) (lf 1035953267949748324))) (node (node (node (lf 4630618117) (lf 116553870114856) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 8412724213885960978504) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 114361558630480) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 3288473609) (lf 94563100737580) (lf 3288473609) (lf 3288473609)) (node (lf 4362592287) (lf 1103489670777962516) (lf 4362592287) (lf 4362592287)) (node (lf 1876195) (lf 122058139484248) (lf 1876195) (lf 1876195)) (lf 3457383)) (node (node (lf 6107389979) (lf 123151745384500) (lf 6107389979) (lf 6107389979)) (node (lf 57729796874311) (lf 828739306377019400) (lf 57729796874311) (lf 57729796874311)) (lf 1648378493358686254) (lf 136347495333899)) (node (node (lf 56628540153895) (lf 136347495432250) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 891813890684928012) (lf 1712209) (lf 1712209)) (lf 140754200461496) (lf 8264916047727113371672))) (node (node (node (lf 22541666230281) (lf 5100748840) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702701) (lf 1035953265466703948) (lf 11879702701) (lf 11879702701)) (node (lf 1810525) (lf 792723700276658212) (lf 1810525) (lf 1810525)) (lf 3440955)) (node (node (lf 10403094675) (lf 1116987273641558060) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 134703731703882) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304034852) (lf 936857580050448454) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3506553)) (node (node (lf 6375858207) (lf 1117018059967332404) (lf 6375858207) (lf 6375858207)) (node (lf 110514274869385) (lf 855785093397463048) (lf 110514274869385) (lf 110514274869385)) (lf 974965) (lf 116553870163979)) (node (node (lf 57727649128487) (lf 1117009263874179130) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107586579) (lf 999887088139354132) (lf 6107586579) (lf 6107586579)) (lf 2105593) (lf 8264961083723387158552))) (node (node (node (lf 352267) (lf 1008916274136809512) (lf 352267) (lf 352267)) (node (lf 1396149973036711974) (lf 8486529217773582450784) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 6510338139) (lf 7305766428382346068006) (lf 6510338139) (lf 6510338139)) (lf 3293511)) (node (node (lf 83572884127876) (lf 100060658843700) (lf 83572884127876) (lf 83572884127876)) (node (lf 97926681115941660810297348) (lf 134701181108260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407143297191) (lf 3539327)) (node (node (lf 123156108132496) (lf 1026920777310011446) (lf 123156108132496) (lf 123156108132496)) (node (lf 981897982089117834) (lf 936823496263729160) (lf 981897982089117834) (lf 981897982089117834)) (lf 1859795) (lf 136348770959424)) (node (node (lf 26941055131685) (lf 1117002666804314176) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 891794095985967124) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3293449) (lf 1026904284635594776)))) (node (node (node (node (lf 1597579) (lf 9150611964845915668504) (lf 1597579) (lf 1597579)) (node (lf 846773498580123812) (lf 954873077803089992) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933972287513) (lf 792724804620124198) (lf 48933972287513) (lf 48933972287513)) (lf 3490077)) (node (node (lf 1695889) (lf 1117018059967332392) (lf 1695889) (lf 1695889)) (node (lf 34638576115739) (lf 1103475376589717516) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345490641) (lf 891820490707484740) (lf 141302345490641) (lf 141302345490641)) (lf 3490139)) (node (node (lf 10805780629) (lf 123151745286196) (lf 10805780629) (lf 10805780629)) (node (lf 113812943986883) (lf 1103496271069052996) (lf 113812943986883) (lf 113812943986883)) (lf 16040878283) (lf 100064886702132)) (node (node (lf 29139809902597) (lf 8486484158687564480566) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449731143) (lf 101165808320524) (lf 7449731143) (lf 7449731143)) (lf 16712130743) (lf 1117019160754192486))) (node (node (node (lf 11074084997) (lf 136347495333928) (lf 11074084997) (lf 11074084997)) (node (lf 11879702695) (lf 9150611991234194735176) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287955624935450) (lf 130854233047150) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3375413)) (node (node (lf 10805715085) (lf 1116987273641410604) (lf 10805715085) (lf 10805715085)) (node (lf 12819284126) (lf 1103503964429336596) (lf 12819284126) (lf 12819284126)) (node (lf 15504007363) (lf 7674737351848366751806) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 981871590588432522) (lf 981901273039798324) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57729259986953) (lf 720660611901636616) (lf 57729259986953) (lf 57729259986953)) (lf 16040911055) (lf 100064886734902)) (node (node (lf 88859811120685952419553286) (lf 1008916274136809530) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396644407632502259728) (lf 7453340366678639755276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105565) (lf 83567179104280))) (node (node (node (lf 79791760605864921497911300) (lf 126450682773544) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 9150566961834990714964) (lf 3691421747) (lf 3691421747)) (node (lf 761947) (lf 909817290588504100) (lf 761947) (lf 761947)) (lf 3375425)) (node (node (lf 1466515) (lf 9150539918246993887276) (lf 1466515) (lf 1466515)) (node (lf 13624729795) (lf 16442982504) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 114356189331536) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375485)) (node (node (lf 14966595743) (lf 100060658876470) (lf 14966595743) (lf 14966595743)) (node (lf 936859236700815496) (lf 101164197281800) (lf 936859236700815496) (lf 936859236700815496)) (lf 974899) (lf 125353654517818)) (node (node (lf 57727112224777) (lf 1026943867054456890) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 765693306419363860) (lf 14295916691) (lf 14295916691)) (lf 3195139) (lf 900803493190123544))) (node (node (node (lf 1400971) (lf 116553870311464) (lf 1400971) (lf 1400971)) (node (lf 1396180759832092710) (lf 1103458883646619656) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6376087631) (lf 891813892698193962) (lf 6376087631) (lf 6376087631)) (lf 3457357)) (node (node (lf 116558232961156) (lf 1026920777309929524) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377215173) (lf 1103490771497566246) (lf 125908377215173) (lf 125908377215173)) (lf 1071983720075411622) (lf 954846693215076376)) (node (node (lf 2617548835) (lf 7822320307239519846454) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (lf 2007157) (lf 136348770959436)) (node (node (lf 26941055082509) (lf 125351037075520) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364932) (lf 855771900465889306) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244301) (lf 8412616101106624823320))))) (node (node (node (node (node (lf 286727) (lf 1116976278525280280) (lf 286727) (lf 286727)) (node (lf 11068532857727317475340) (lf 1026937269984591936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827027) (lf 828753601236353050) (lf 1827027) (lf 1827027)) (lf 3260687)) (node (node (lf 81000834017446539126980612) (lf 981901273039798312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819292339) (lf 134702523547656) (lf 12819292339) (lf 12819292339)) (node (lf 15101321375) (lf 855785096081817648) (lf 15101321375) (lf 15101321375)) (lf 3375445)) (node (node (lf 1302681) (lf 5100748852) (lf 1302681) (lf 1302681)) (node (lf 954873085387358340) (lf 134701583630378) (lf 954873085387358340) (lf 954873085387358340)) (lf 57731273498697) (lf 116557561364520)) (node (node (lf 12013838499) (lf 954863182198439990) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 7010429357724455305228) (lf 59928551661581) (lf 59928551661581)) (lf 2040053) (lf 1035947767908483083))) (node (node (node (lf 1089541) (lf 1008900880973791272) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 8265096218100487585864) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 101166882226224) (lf 66526426767385) (lf 66526426767385)) (lf 3227943)) (node (node (lf 1695903) (lf 1008900880973856812) (lf 1695903) (lf 1695903)) (node (lf 1414162721943142426) (lf 134699570364428) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1013431976714698912) (lf 108863999901766) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440993)) (node (node (lf 12416393353) (lf 954873077803057204) (lf 12416393353) (lf 12416393353)) (node (lf 1035941177416278210) (lf 1103512763877933126) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15973761194) (lf 116553870114827)) (node (node (lf 125905692565637) (lf 109955995140154) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 999887087602483212) (lf 16040730831) (lf 16040730831)) (lf 13872496543863466164312) (lf 954846689523728408))) (node (node (node (lf 11074183301) (lf 954863182198259752) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 1117009263874179148) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 108862389289030) (lf 122610245066907) (lf 122610245066907)) (lf 3522869)) (node (node (lf 14026940553) (lf 1035922479140831276) (lf 14026940553) (lf 14026940553)) (node (lf 21475369022) (lf 1103489671180615706) (lf 21475369022) (lf 21475369022)) (node (lf 59930430971941) (lf 999903577189843006) (lf 59930430971941) (lf 59930430971941)) (lf 3391859)) (node (node (lf 156136825372692) (lf 1008926169741606964) (lf 156136825372692) (lf 156136825372692)) (node (lf 48933166948361) (lf 891800696276959240) (lf 48933166948361) (lf 48933166948361)) (lf 16040730801) (lf 1116992772475125814)) (node (node (lf 126456052375714) (lf 123151745384506) (lf 126456052375714) (lf 126456052375714)) (node (lf 123709085524113) (lf 7010456383720266088468) (lf 123709085524113) (lf 123709085524113)) (lf 140753864720572) (lf 1008889885857579032))) (node (node (node (lf 900803498022609028) (lf 119852807749672) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282388627) (lf 9150611997831264501844) (lf 12282388627) (lf 12282388627)) (node (lf 761941) (lf 891813892429758502) (lf 761941) (lf 761941)) (lf 3547567)) (node (node (lf 3556974613) (lf 9150593961442522431532) (lf 3556974613) (lf 3556974613)) (node (lf 8338874188302428700867) (lf 1103486373316771876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616103) (lf 3506557)) (node (node (lf 1826975) (lf 1035927976698921014) (lf 1826975) (lf 1826975)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (lf 2023669) (lf 5100797963)) (node (node (lf 10994520702001000833034) (lf 1117019159478976570) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698569875) (lf 909828289731313684) (lf 14698569875) (lf 14698569875)) (lf 3514795) (lf 1026904284635545624)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486457120597125791768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 1026940568519524416) (lf 103915460059301) (lf 103915460059301)) (node (lf 2023647) (lf 936849887898239002) (lf 2023647) (lf 2023647)) (lf 3424537)) (node (node (lf 94567463469188) (lf 1117009263874179112) (lf 94567463469188) (lf 94567463469188)) (node (lf 136901614297241) (lf 134699301928968) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 891809489148756016) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 1499295) (lf 125351036928052) (lf 1499295) (lf 1499295)) (node (lf 1026937276696404100) (lf 134703463465030) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 57731273269289) (lf 136347495235591)) (node (node (lf 15235080355) (lf 1116992771199696950) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 7674512144379207122956) (lf 5436465227) (lf 5436465227)) (lf 8121147495) (lf 1117015860944044043))) (node (node (node (lf 4630585349) (lf 3892740136) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 8265123239698251857992) (lf 7449485359) (lf 7449485359)) (node (lf 12691900407449987383320) (lf 107764488863812) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195179)) (node (node (lf 1140957193) (lf 8412535047308448284716) (lf 1140957193) (lf 1140957193)) (node (lf 4362592315) (lf 1103472078591655956) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 111063023157322) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 101715631349897) (lf 1117002666804314164) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259987013) (lf 134706147213416) (lf 57729259987013) (lf 57729259987013)) (lf 7315693613) (lf 125351036878859)) (node (node (lf 125355399856260) (lf 123151745286202) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 792710506137124876) (lf 14966972615) (lf 14966972615)) (lf 140754200477940) (lf 1116976278524985368))) (node (node (node (lf 319495) (lf 1116992771199516712) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 1117012562409111628) (lf 1450033) (lf 1450033)) (node (lf 999920078253801626) (lf 828753601907441700) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522871)) (node (node (lf 1204243) (lf 8412616112101741101100) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 16443179168) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 936856481612562500) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424633)) (node (node (lf 1302559) (lf 1035951066443415604) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 828752500516749320) (lf 57729796874249) (lf 57729796874249)) (lf 15973613744) (lf 5100748807)) (node (node (lf 22542605918217) (lf 1008922871206674490) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 891800697082265620) (lf 1728595) (lf 1728595)) (lf 210014640652350) (lf 819738698957897752))) (node (node (node (lf 1138699) (lf 136347495432232) (lf 1138699) (lf 1138699)) (node (lf 11363716796102272647188) (lf 9150593986731289870426) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305045) (lf 999900283486847014) (lf 15101305045) (lf 15101305045)) (lf 3211591)) (node (node (lf 5704687637) (lf 100059450884148) (lf 5704687637) (lf 5704687637)) (node (lf 55531042054213) (lf 1103496268921569316) (lf 55531042054213) (lf 55531042054213)) (lf 131407143526567) (lf 3408255)) (node (node (lf 88521290481808) (lf 954863182198341686) (lf 88521290481808) (lf 88521290481808)) (node (lf 13893198019) (lf 891787498916200456) (lf 13893198019) (lf 13893198019)) (lf 2023651) (lf 119856096297024)) (node (node (lf 11745452195) (lf 1008916274136809536) (lf 11745452195) (lf 11745452195)) (node (lf 48933972254741) (lf 7453340371076686266388) (lf 48933972254741) (lf 48933972254741)) (lf 3211529) (lf 83567984508952)))) (node (node (node (node (lf 1597573) (lf 8486511163792654336024) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 1035953265466703936) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 855768597501820954) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 1187979) (lf 1035951066443415592) (lf 1187979) (lf 1187979)) (node (lf 136351858475160) (lf 134700912967692) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457315920) (lf 104465953390654) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 153937533673492) (lf 5100798004) (lf 153937533673492) (lf 153937533673492)) (node (lf 12027736542807803314182) (lf 16443179112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 66527500509225) (lf 94561892663307)) (node (node (lf 29139809902627) (lf 9150539923744552026166) (lf 29139809902627) (lf 29139809902627)) (node (lf 5302214727) (lf 8781316788803793485836) (lf 5302214727) (lf 5302214727)) (lf 7986798647) (lf 1117018059967332363))) (node (node (node (lf 4630683653) (lf 123151745187880) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 8486511190180933402696) (lf 7449468967) (lf 7449468967)) (node (lf 50033349713947) (lf 12349341784) (lf 50033349713947) (lf 50033349713947)) (lf 3178801)) (node (node (lf 5435957257) (lf 981879282807029804) (lf 5435957257) (lf 5435957257)) (node (lf 4228341815) (lf 1103492969312894996) (lf 4228341815) (lf 4228341815)) (node (lf 15369789635) (lf 12348883032) (lf 15369789635) (lf 15369789635)) (lf 3309929)) (node (node (lf 85232590957989897410068490) (lf 125351037075508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535120453641) (lf 720657313366704136) (lf 44535120453641) (lf 44535120453641)) (lf 1958119) (lf 136348770959412)) (node (node (lf 88858040197222780681601030) (lf 109956263641146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 909828289194442764) (lf 53331750395977) (lf 53331750395977)) (lf 893021) (lf 9150359763266782461976))) (node (node (node (lf 40134926082057) (lf 116553870164008) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686289) (lf 1117018059967332428) (lf 11879686289) (lf 11879686289)) (node (lf 6510321755) (lf 101166076330020) (lf 6510321755) (lf 6510321755)) (lf 3506491)) (node (node (lf 12013707411) (lf 8265096202707324796972) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 134704134357072) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 936857581124190278) (lf 125909316706469) (lf 125909316706469)) (lf 3539321)) (node (node (lf 10805829787) (lf 1117019159478976564) (lf 10805829787) (lf 10805829787)) (node (lf 114912455614601) (lf 882806691161735176) (lf 114912455614601) (lf 114912455614601)) (lf 958515) (lf 116557561364538)) (node (node (lf 57727112241161) (lf 1008926169741606970) (lf 57727112241161) (lf 57727112241161)) (node (lf 1745107) (lf 828752501322055700) (lf 1745107) (lf 1745107)) (lf 17249018081) (lf 8412535036313332006936))) (node (node (node (lf 614411) (lf 1026930672914726952) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 9150612004428334268512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034719) (lf 855775195645329446) (lf 53332690034719) (lf 53332690034719)) (lf 3342663)) (node (node (lf 954846693886673028) (lf 954863182198259764) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111478853827) (lf 1103512761596231716) (lf 117111478853827) (lf 117111478853827)) (lf 135805189808295) (lf 9328656391)) (node (node (lf 1008894837821472912) (lf 1035927976698970166) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388921925) (lf 74773770731528) (lf 44535388921925) (lf 44535388921925)) (lf 1859763) (lf 1035937872303685643)) (node (node (lf 26941055131661) (lf 116553870311488) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400518164) (lf 909808494495481876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326217) (lf 1116976278525181976)))) (node (node (node (node (lf 1335443) (lf 9150620972045170425880) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 981894675969966152) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865689) (lf 101166211137574) (lf 66526426865689) (lf 66526426865689)) (lf 3522845)) (node (node (lf 1302667) (lf 1117019159478976552) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 134702523580428) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 909834889216999492) (lf 123710025113761) (lf 123710025113761)) (lf 3539291)) (node (node (lf 10268876937) (lf 125351036977204) (lf 10268876937) (lf 10268876937)) (node (lf 13490512067) (lf 134703328460868) (lf 13490512067) (lf 13490512067)) (lf 16040878251) (lf 3892740107)) (node (node (lf 55528894308389) (lf 9150566945342316298294) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 855771899526365196) (lf 7449862223) (lf 7449862223)) (lf 2023655) (lf 83566373699608))) (node (node (node (lf 13221568645) (lf 100059450884136) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 9150620998433449492552) (lf 12819243183) (lf 12819243183)) (node (lf 12765561280206010400794) (lf 909831589071503422) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391797)) (node (node (lf 11879456909) (lf 94563100786732) (lf 11879456909) (lf 11879456909)) (node (lf 12819218590) (lf 134700107366420) (lf 12819218590) (lf 12819218590)) (node (lf 15504007331) (lf 891817185730150462) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 119857371897994) (lf 1008922871206674484) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933703852101) (lf 7010456377123196321800) (lf 48933703852101) (lf 48933703852101)) (lf 16040911023) (lf 100059853537291)) (node (node (lf 127005875298467) (lf 1026930672914726970) (lf 127005875298467) (lf 127005875298467)) (node (lf 123709085573321) (lf 855760900920426508) (lf 123709085573321) (lf 123709085573321)) (lf 2105533) (lf 900803493190074392))) (node (node (node (lf 79791760605869319544422404) (lf 136347495383080) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3959857203) (lf 8412724220483030745172) (lf 3959857203) (lf 3959857203)) (node (lf 6510321749) (lf 828755801064947750) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 1728659) (lf 8412697176895033917484) (lf 1728659) (lf 1728659)) (node (lf 14161600707) (lf 134706147623022) (lf 14161600707) (lf 14161600707)) (node (lf 134155788124324) (lf 1071971067906162768) (lf 134155788124324) (lf 134155788124324)) (lf 3391869)) (node (node (lf 1302683) (lf 954863182198292534) (lf 1302683) (lf 1302683)) (node (lf 936859236700815496) (lf 101164197412872) (lf 936859236700815496) (lf 936859236700815496)) (lf 811091) (lf 126450682773515)) (node (node (lf 57727649128457) (lf 1035951066443415610) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794259) (lf 828759098391920660) (lf 1794259) (lf 1794259)) (lf 3227907) (lf 83567984459800))) (node (node (node (lf 1663115) (lf 123151745384488) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578662) (lf 1103463281693196296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087583) (lf 101166478983210) (lf 6376087583) (lf 6376087583)) (lf 3490125)) (node (node (lf 116558434312324) (lf 1035927976698888244) (lf 116558434312324) (lf 116558434312324)) (node (lf 117111478853765) (lf 1103496269055787046) (lf 117111478853765) (lf 117111478853765)) (lf 1108012517094375590) (lf 1116976279800709144)) (node (node (lf 2885984291) (lf 8265042165009354391606) (lf 2885984291) (lf 2885984291)) (node (lf 59928551710733) (lf 6124985642184786214924) (lf 59928551710733) (lf 59928551710733)) (lf 991349) (lf 1026937272601968724)) (node (node (lf 59926672416805) (lf 126450682921024) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269653364884) (lf 891800697484918810) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326221) (lf 8486403077401597247512))))))
set_option maxRecDepth 524288 in
private def p23253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e22efc6e30b7115963628564801f177c00745dd8bba003a6b9c04f1ae536962c28da48bcf166c2f345b58b0e16d2696c07d1a590dd603f8374811f01e404744db8b12136a0f8c07d03e10ffe2c583fe811701e4045408980f20222046c0790119137e2c484de89bb162426e44058b161012200c58b08010ff62c583fc8807162c20145b38b0e16ca2d8c5870b61038e03d80e2827701ec09d414180f605022ccc5990b5d384e1268d9c977b05145de4e1182b204940884e0f82b204746bd4e0d89820092705c15902dd37e60ac81231bf138262468e0787be1142700c0791c0119ee32d867a9c0b00f46954df7807637da701c159050a0442317c1590155181e011830c812b025430386bd0d421202314c62f03d110de01e8068886710dc21986289b3300e46cc4d79807635e26e9c607012936660938d989083374c4204e018072022a6ffc0cd074602aa6fec0cd1bf70e9405545e38bc6021a6fcc1110026367a6fbc11f00c937d601c8d988d0319b42f64601812a1a043004df3849a0afa6f3c2731bcd35ce1188d729be301f411d80aa9bdf03240b74ded809a025430086d90bda017400181b28ce3095c0554605812a180430286d90d9217b4338805b000a0c4a6f5c3b50aa537a61a183b89bcf044c0884de584e60b0a6f1c029010d3786092816e9bbf17c43184ddd871e013416983370629376e6ed80948d031b6434083ba9bb718142f8805c8c17182c04a4dd98132029412c4dd78be21a0a2f0c04d0bc137563008094836706cc0dc46c78dc21b1c2b24dd3855e20fa31dc5f10c75360e00780951b0617726e8c185044119de32d86768bc7178c04a4dcf830a06a2301c60301293736120854a9b9736f41654dc982560a6a6e3c5f10bf936c62bf8db09b8b09441654dc3855e0b126e0c6ef0ca71b843294dbf817e085c12c4d7d80f202fc10b8d7c9b7b1b3c3304dbb855e36526dcc5a91b6f16e436686e10dbd18b6361862c8b5715fc1e8841f08b216aa6dac23d1ad936ce69984929b6316342d446998dc21a626d7c6e10ca636826d6c5910b5209dc0ea82c49b57093c6a8c5330a9919466a886508d9f1b443674da9878a12b2344c6e10d11369e2c2825f04d9369612f826a9b4714146784da184c60adc15146eb8dda1bac6b04d9f8186048c0324d9d874e02aa6cdc3b3091936562c2825f1b2918be04a8d830c5d366605d80648c4f1b243134d97818605ba2f8c6c90be136561358d490545363e37686509b17029c1614cf38b0a09ac6af85a88c7318bc31c82528bf71b6c2fd46378c6e094a314c5650b7233cc36245eb8bd61742311c6db0c5d17e60278d8e8bc7180436c85f88bb7188c31485db0bc617b433a8d8a9b27181404a45e1812a180430285db0bc217b43388d8b9b1601726c8c6c90ce1363e0c081b88c731b6c31c4d8d80fe0e840554d8b800a0c526c4c0591ae302546b885ec8c2b1af430a4d8786a60c226bbcd770c45361636c86228cdb1b643364613812a184c6c1c6db0c05360611f82be9aff056c15f4d7d808602226bdc0d3022135e609680649aef1b642f64d7586ae104a304c5e30c5106ce31480950bc618220d5c1ab002a06ca09fc07b027d35ce0c081b68c6f025431b8d718db218026b7c09901360b0a6b6c183038535ae0c181c49ad3026404d82be99fb16342e78ce90b4d33b600b802303511b7601f8cfc8bd71bac2f5864f8dba16e20a1c07b02850af62c68cec85770af405282ba8bd317a43274d499a9219422f3c58b0b6106360c6818f0af516ae1f9868d0b56179c36a4d6788c6124a6b2c58f0a16169a6b1c135028d35862c685d09a7f34fc3284d5f8d9a18fe370863e9abb032c0ba4d5b876a1542320c5b9092a190436f4d598cc60b1a6abc5a30b5f161c2ea85ae9aab06240124d538b2a17426a8c5eb0cba0b1a6a7c2c704f2353632e86498dda1922320c6e10d49179632082c70bca19826a5c6eb1a931bb431e4d4784da345e2dc8d170c8135162bf85aa9a87186c345c6d10d1518462f38610835b011c0d64d418d3a1aac32b46978dda1a5a69fc6ed0d9534f606482589a77161c2d74d398bca193413c4d378c3634d636886409a671b3c36886a689b3162426c4d318b2a0ac413b4d2f802600841834d2d830a083c0f84d2b818a0192251c2dd094534a608e8d2781a603d25b6cb6d16e60cd45b745b58bae16d25b6cb7116ea0ce45b64d25813202742464d238b3616ca690c09d014e05c25b8c34b06662dc268fc59f064d347605180249a37160426a8d198b721ac468bc6d10dc506260c381890af534562cd85ae9a27030c0ac8d11824605ba687c54b0aa60904686c3b30155342e23a84949a13030c0ac812302e105e6061812f00c905ce0bc809902e5341e2c385b49a0b02940ba4d03877219b436c8680894701fc1d48374893b128c25085c68937127424d85c699f301fc16b8cf89a030e8c1a98cff85aa0c9a67ec0c706b201a267dc3a5091933e61d0837499ef16e416286df0dc2197a67ac591084a16aa679c6ed0db933c62bf85a9099e1b34357c6e10d5d18d62dc86350d861b92677c45708750efe1df83c7015533b62d48ceb8b9e33a6365813d8dda1baa071c0e30279339e2bf8517084216b2672c57f0b2216aa1eec3db07ba0092671c263055a0a82670c18b0486072a2d3c57f0b4d) (q (ReplayFast.packedGroup 6 0x6404f81111c1e048476c474580fe01f429787449dbf097c6a34ed19c1e006404f811102423b4276ec47508753b6e03f807b1c0d3b463a18ed10edd3b6603d8bfa9daf00a402d8dc70d851d1671587449a9f164413182ad1a9d3b5603c807b17d51c16382874a9da71b5c2d44719828a2e92382c73d0e0a1c84158825d00f201f42ca82790c96193431f866104d60b140ca8199049e087c38c4ed1856230b25f5cbeb182205145dd4ecf8486062c0e24d6b86920774264887690fb08f46b54203911621f417688728327161431f86bb040609c20c8c191032615ea766c6990d4a124a765c4eb06313b260ef8c709d8f08d40aa8d929d8b058409d4ec38b26173a0adc0c902b602aa760c0c91d7f05740554ebd8476082c75dc18503e138560618e149d731bac3654eb78532166c0ad8eb697df2fbc1894eb782ee175c7594eb58b363ace14885b084fb032c05e8b8e84eb09d42ae827c9d6310d41b44eaf808e03ea756cdd707753aae35486e29d5301f412280aa9d4f0d1c752c3ef08513a8e16885dd0bdd3a8632f82c69d3f012c0124e9d873a139418a430f87520c3a74ccd350cc13a3615b8ce519d21742161c23f05853a2e23785c68f3711bc1fe40ff81aa04ea07cc0ff002603e23c6c2471a591c2e385879b0baa1e32187c2dd064d0c161828017061d1e4e16b83068f1b1c2c35f879a8f0f1a34371478188ea115c249473188da0f641ff470b8f021b346d887310e161e4a3c0c7310f263a342bf86bb1d321e3434c87871d16119c74987809d33118c2bf86ba8ef30f642014777855e0a92398c7770d9a194c39847779d321ddc2c687790f1a10846a24e998ef21e34745858d1a8a105c3c08e9785fa39a61eb84008ef33a2c3bc8e971d323a6c3c084651cd13a6e17e84049d130324252815d1a1d39a67448e689b5317646d44e9988aa1e1c34f861f1cd13a5e2c687771d2e351216cc57509b6136402582d9060d3a5e745841b0f023a562378e9387ae0ffa385c5130e153a2e74584690ef13a4632a8e8f9a6a369a746c52d0ef13a2e072807300e2052c744c6171b1e1cc2743c4b50a493a1630e86e29a6734cc6a24e8385fa1362740c475087939fe2c68d448d4f1a9435386890d9e0fcc2ad8d449cf739ec1364e7d897212dc0124e7b8aba351273cc3d9089539de1ef844c8e6301cc03a87308ce309543384e6788b2399a73acdbd058d39ce077814a8f0f01cc03b845508d611bc3c38e670f0139c66c786168ebf193c12f8d8f054d1cc63af87311cdf097c1534e6d9b6e3512735c4631cd301cc03881489ccf0f4421f4e6580f202f40554e63802606a2730c045011538d60658e349cbf0b4c19e8e5d862a1a0402e4dfb82ba032c6fd4e5b8b1206ba72cc02f016a077c1a4805c9caf12ec2924bef8d02016a5decc15177a2fba255c48907be112a223c15f01b604ea071c44701c5129e25585bd094d395609081109ca70f7c23584830895394606a81570275393e05980350702021a726c0c91bc138362618e0c814b02940b742df85c20b7c2bd4e4b8cee0c4a314c07504660a7c3144e49867a13a402f8d779aee06e2723c041011539161d183269c870f5c1fe4e41847e096271fc34d00b617dc34283bc8db7011c36d4de182b2378271ec167022138ee25a84d89c73049c70245498a92171a71bc0a9079938d624f81749a1b05a46864e338a7202aa718c04b060d384e0b28e129c5f11942dc41bd84e606f2716c22b09ce14d2686c24d1a1938ae25a852a9c53097c1504e2787460f32712c0c10115388e16a83069c43008c1844e1f8b7e154a70ec1b90c5619dc18b4639817218e270dc043011538660fb8638836306240d84cff876233fa70bc043017a022a373c0b5069a1b9a70ac03d00c9380e1e285529bd309346f1c3b1015518e611486389bab34642694d2381820222185c2d506153456020808e8c7318e40f24b718b721bb633282c68dd30b6c16c857a8dcf0e541dd46e5818604a4370c03b00c91b7e06583cc8db7034c36cc12101e9178e03885e28367013c0d945db80a2176a368c0b71bd11b262c38d228d8701c46f146c1869a2dc202ec04d00b90166026805880bf013402f405b809a016a030c04d00c113462c084d089a7160426941b7809e06da043c071010d079603a81e4826f01cc09b431780a20c5a18ac05106290dae03b836a86270144189431b80a20c6a18cc051063106ee02781ba8373013c0dc41bd809e06f21b4c07706d109be2c2826e84db161413642718b0a09c21fbc58307ed0fd62c183f487e7160c1f9426b8b0a09aa0f4c07503d10db603b836c8b5315fc2d445ad8afe16b21f8c58307e1079e03a81e689ab160426a44cd8b021332267c581099d1afe2c38d148d7b0494701464d8da21932307c6d10c1d1ac636886b08d771b8436f46338dc218ca30cc6e10c31003e364800e8c431b2431046ab8db2375233cc6d90d75199e36c86788ccb199c33246598cce1962323c6670c8d187e333861e8d531aac354469d8d561a72346c6ab0d1919fe355867e8c3b1aac30e46b58d861ad233ec6c30cf91ace36186b28acb1bb42b2465b8cb61b0235cc65b0d711a1632d86848d471a8c35f46b78d461ada350c6bd0d411a5635e86948bbb1b6c2ee466b8db619aa2dcc6e90b711b8e37385b88dbf1b7c2dc46c58dca) (ReplayFast.packedGroup 6 0xfd27c5c5010d993dae1f1857a96db2db42b18f6a96db03bc1fa46c196da1b027c4c04b035d3e1e3868e9905953e1605c86009f070b2c6de85a88b5703a42d54f81802e06ba75cceb91a893dfe15789e49efb105c7bd4f199e3233927bdce7519c93de60d384dc9eef1b3c6d84f759a6a09b27b9cabd1566172c5604f718afe160c4a24f6f809608927b6c6bb0d9a36c27b5c0ef04d93da620a841714793d9e077827088a703bc1fb845304e13d966e085ce9ec72b642488ada9ec30fcc7afc56304d936de6db85ac9ebb055c0ba4f5b85262c52793c415082e24ba773c41708321f3276ac4691da93a362ca8e8c9c93075c724462982a218a2610c5051dcd307660e8c209d8f013c76340878066021a664cf27199104de0a981369dc311bc7704ee58b163b92765c39d1d95056e11f815a9eb3115c7404e038bb2380a15ec57f0579342e22b8d0a9e77058c79d4f3582c63cd271ac2b11aa505760ae8e348d8702bc3614cf58afe33d2775c0391dd5038e0b180e29eaf01047124f5589d6176a7a9c07300ea39ba7a8c1a1040d3d3e24184a497df3b4470741c9847a0722302c01f002606ba005c6050002002c5f74e5d8306071a0ddce5d03753d362bb84fe9e9712d426d4f49818202322edce5d0bb53d1e02380fc8cab195460b47198e32300a7a2c46f07fd200e7a2845908ca200a7a2c45d1011335e06680c9094d2db666b8b6c8d83335c5ba86c116ed3c9649580ef1451335e7928cd69e870bc417788709c0302ec70040f78076034c08f80f69e830f6422640ff82c603fa6b1c45d1ac53cfe2bd86e91e7b12fc0124f3b875611242464f39802e03d272ac0d305023952778c59f09f100d619f8381006a02cc1c882cf1dea19bc6c8866b0d060bcc20c83b8899b14b42664ee78b1e12c477385a88d8f12c428285a90d8e1b32310c4eb1de1068e2fe8621034533a62e68ce91a893cde0728e949d573aac24c4f358892050a799c1a909b93cc623184989e5f1aa43314f2d8e620c1a795c3491635021e0fe80869e53191c1384cd98b52332e6af826c999333646648351199533661a3834919b13c9e198833d06763342792c33b066e0cf466e41b3830206ca2fcc2310bf13c8e0f18ce29e433ae46d84f1f83fa18da3cdc3d70f353c76769870c8e871d0c6d34f1b8aba09b278cc6cd1e2f18fc3864cd799ae0d341a78cd899af33541a88cd69e2b12cc26d45018c7e09c227ec5010ade13f2789c33b19512ffe1988ca097432ffc0a28ba09e2316242e34f0f8b1a1732786c2af1ac13c2e3668b9f8c7e09aa59bcb9f0b592cce59b8b33028a2cf2784cc9d16b13c1e2f28da69e0b117c2494e5d801a000c72e4f038cd617ba64ec33706863272321c5ed0cda0c4a31dc64304d5094e31d82529e03166c2d74eff8562354c1628efd8cca1bd25a1c63f04d92d065a081d5168530760eb81df18393bee105825898a7074c0e78c529df312cc27f476f8b861dba77bc5210a4613e22edc5db03713bd6167832d06253bce0be8ef1846e06e2777c0390176019a615c3b1064d308661581d318413bb616b8374831b06340e14137886a04da775c0bb00d13ba677480e701de2032774c7c901d22502773c6cd0d5e1332772c3d71dc7168c2bd468f8ab615743474ee187b2127c2268e510e611e3625a8e2b0f1a149276dc4b309b11e4e26d84d900961e4a76cc4b503d6149a76ac531010a0e2e362867d07153b462d184129cbf115c23a84389aef0be418080249a730ac41634c3f808a023a37ec5850df930262598bfd864613fa5e6cd7700b92f1e2bf842108c639b200dc01b03852efe29985ce977b14dc2a64b9f8d9a18fc6d3474784da1d0e32386d71a891d0603c801100fa006c0d782228e53133c321c6b30c851c3612e826c8e131c1438485050e191c1628685130f291bf668b8da48def1b3431f8da4857301fc03d846d05711b2636486f901de1bf2364c0e901ce1ca2347c3f304da114e323868e85730f6422840318e8200c43828019013e044405082b90dee2e7c364874308a6115422e8edb0f11114e131809f012e01fc03d8bbd0cb20a8c09a878907be394c3a3845302ea1e443be86ef0de611c435d86a9092a0de461f4bbd80f61bd43a38789026a30323a3c07f00f60f7c22984711aa51d0e2c287368def006404f8111012e1d1c5cf8d070b7a175c76d81750dee1d0a5cfc12502422cfa3b7ce5b04451d1636286b3099900c601887418e0a0adc15787408e3b0e5c72f4715896615ea037c011003606ba018c0310e0a01bc3a084550afe2dc42e2807900fa1d1438a82210446093c0ca82c50cbe18fc6d2871c80df027c05082b90e0a0064088809700fe1dbc0378e5302ea2cfc0908c2c967f01e403d827f84fe2ff23b7c59104c634e237bc07b026a2ff2018cedb006201ba32acbf1028a2efa13fcbcd028a2e7a037c7050e86353c3b74031813e00647688e930e0a028403d82b900621d0409a82af17fa384460640318032027c08881131daa0adc09a845d0b22098c03f807900de01f403d8bbd05462f1c6048b9b0caa195c018864d0d3a353c5fe827f0eda1bdc689823107a2106c59f843b015e016c1cc847f1ae13b5600c81351db2384476a4ed38c8e3b4a76cc07b180517a62f486d69a7304d41518d390ca93b4604f80a105723b6c7688705026a))) (q (ReplayFast.packedGroup 6 0x431625a8f150a6e430e75e8526a0b3026482c50a7896a429c26d50c18096136251bca370a1a21d285fc15f01b60442731c01f1cc542f616b8024a1770b5c7e68374a15f42bc4de841b139d42be20b90aea06f105c3f042e385c60dd24bfd037084225fa2f2c5e504d542e629985269ee316147b850b7855e0b1a85acf271d323692859c4b5214f3a1c2958185214d42c61b98e8696df0cbc5b7497f92fa25fc20b8984a153154c854854ca12f21ec44c83b71109424e2d090a30af5416e849905a90a30abc4ad484190a22102629d097169e314c62750af884226e2856ca0b055e275262bcc8b18ae07d463f50ab866a0d3c5ac4f6b8b463daa67ec50b19f9429e295853b03e1428e13290a6a12f428c84b50a9874e0f32853c267004942961d283cc90a30ac415b8850944f092c0e247fb8ff61fe42128a268ff7107c20b87fa99d716346754ce98b1a33a281ac4612069416e4da82b712f140d61db8498947328e481a905b14c5428e0ec81cd16a132365af8c8d03a631c2850cd77213f168c1f1c3e304ce15ea466c471119942760b3848c94f3174c7618a7308ea29e27b2c2af1eca0a923afc5850ebd40ee81d8996a137105c4af5039a07227d45058415142940e681c841b082e27ba848cf9d2122173a84cc2af0541425e6308c5316a5002e028800aa12b26ac15b896ea1270ac4848c2af12d1423e50884751429423606b80d90af5422e06e857aa10b421463081d716a535266d282af1a91422612f825d12c5421e37b8db0a0cb41947ce4d31836a34c2314c1810c5142160ea81df16a13dde0da88ee919b3ddc78747b1919a106c20f87b0919b233421387b2a107167c27d4e3d9c7a104a840c1a1173d41fe409845b100d41f615882c4a0f73bf42e7480d884a203283cc25d07fe03946a3463b8c76133a83bc59f0af63cf625e8f3ca0eb107c3d450738ac610ea75cc58d1d7106c602581b0a0e33fac4bc506f817208bc31b506d8a0a144c44b506b90fe116c448420584a20812834c55b19dd419e71a90659a963faa147c28f0b6117ae2c985eaa0c70b1c830ce9904d9417e31f860c863b06d427642e7863a0b9a82ec04101f50636125818c99d733ac6a2505b884628b282cc0a707990f861f0831f05cd415e09e8bbea0ab0f842bd50539aee13622d9c28f0b654146230845f1261413e35d86ef0ba54136259904497fb167c5fe504b8496070a824c32306c5411e12e8d469ff7107c7fd504586463bc2821c25d04f141061e88ceea07f005401183068e2b162438a4edd87a23b7251cca39206940f620b841b083e1fea51cc419083a28e281dc9a3082a261281cd03914093c9e12882c4925324a44978951082a2512494c9291e4e108449349299252106c49f5039884227aa81bc993083625fa81ac819100210544084db78afe36da6a3c5851a8d332e6658db09ebf3d7c21d5033833209aa818c24b09fd40be35d902d8cbe0b2a678c1fd04e12e7e6d88cf10d9a15845cf463b8aba18ea815cf8b0b5940a60728e92a04f118c0a34c3d987a172c61c48278342067c413502581ce3e32811c5a1097e15ea7fac5851fe940860d0819f1055407e231845d14dd407602b811a9b1702a46c5501188c611744a34e6d8afe39b2358c51110c1134e69a86b104de4044269501b88da0f641fe873120330b5c7bac049061139b673685df0aba3dd280bc3d908da0ff280ac4b9034a136a809c19911293cfe2cf8f3ea0230ba407284029ab318746ac500f88d2118c529500b88c6402a806c0e50e61402e2348a50a013168479f500788c611a449a500588da0f6402580470805400e299824f0aa13e862cf8fa0a00314bc35d48238342067c41146a38d4619d27ffc0eb07e53ff628688909ff703ac7c74ff98ae615dc27c4ff78d9a039c2804ff58dc618740a64da38962163c6d148ff8b1e23fa6e6cdcd0aa51c562d187149e173c2c6724d178b06345a7f9c41b19c93fc62cf832308253e8e7d1854c9fdf0f7c2094fc98b1e3f227f6c043011d3fae12e826a9e533ca42dc4fe9810a05327f3cdb104e209b42648fd285cb008c00b82e49fcb0f142a54d5b849e356a799c635040d19fe04286e30cfe0e22172c2e505ae3cca7f1c4171f85290e233846308d2290a7f0c469148d3f7e23489f69fbb0f142524fdb849e15327ecc2b116e13f5e0cf886e9fab093c10e4f8d85623e327e9c56307e93f4620b8f8e9f9f04cc73b4fcd87420eb42a84fcb810208927e4c5050b5130862968c209f8f16e437186470d1a2db27e2cf5f07e93f0e0778f8e9cdb16147364f8f8d1e3e3a7e0c35b007e0d8a7dfcd611f7b1bb437a4d199a32133a785c25d1e151cae735872a9f77167c2bd4fb99b4e09b412e89649137145c285889a9f6f3e2c6a24fb58ab617427d9c07f07fa0b5c01280d507fd3ec62bf858112a93ebe72884a89f5b0ab47bd4fab85623dea7d4c161057d3cbe79782ca9f4f03946d34fa58042005c07d4fa3849e0b2a6e5cdcb1a893e8620985751de13e7e14d8ae49f3b165415885ce9f37167c2094f9981de357a6a4cd491c513b7e2c28ede9a7f0abc6d88d3f1c51357e6d38d5f1b613e5e17282d709b13dde7bb86f09f2b15d42b784129f27352c2e74f9182be04fa7c7cd451ec31b3431f86891ec13e362f2870c9e371aec2ef86cd1a6a3c6c2d447878f0e) (q (ReplayFast.packedGroup 6 0x163423884830f8a1b243e58db11e421b1c36686990f760a7421d516b803645ac077858b0f4e457c3f046a38d460c628b5c5890b163ba2681c5c10ace16ec2b5841322d61292340c68122211c16681911086c30d843828e60a2d70d4c5904cf1816e33c28b4c2b11ce9459e0b5848709511dfe2c3858b0efe28b273ac5911ce945960778a629ed3299c7b48a76a063106c8185163946a3da451450318842297a744c5890b160c2a406c589101a1c1c20f8417102e141440a480d8b12162c3838d9f0a0a203452f4d9f94c210944074817882e107c40b481f8b760f042a583b106c51c1e2e085bb0e0d1e2e6d9854a8e0f0f147018e891b51006e383801b0f16106c38385890f2a03bc41c86c90a0a20ea3cac0ef10651e2e00d87070b0e03bc41e43c78792154a00dc707078e142428985150f16006c3ca86c98ace15a419184f90ad6104c1d9816709fe16ec29f91650d911e562c3881f01d6255a00dc7070a12144c28a878b0b0e367c3ca85bb0a96412429e80630035367e38385090a2614543c5858707820f2400d879581de255a00dc5690ace0c8c27c84ff0212041c00d478b8b0e1dfe077892e803714fc00d43c78e0e16242c383c708361dfa1e3c7070b12161c1e3877f81de2552382c0c101760d8a1e3c7070b12162c20b850d083e1dfc3c58f250e0e107c28685890b76161c2c58323173e206c3828795078e121c687478b8b8216242dd85870b161e2c1918b9f0f2a12923c5c5890b163c923bfc5890b163c942b585670826059c2b4877f07920e943c590310f2b16242c3858b078a2e7a3c5c5890ad2159c36480ab09fe1e52364c58b0156006c08486c88eff059c2e085890b760d8c7e08d9f095a20543c580631a1d1c1e2c485690ace16ec2c3858b0ad61c1c8b4877f14ce143428b8a651452458c8b351698ad2159c2dd85870b1615ac28485130a2a29a43c1916914591c1e2c485690ace16ec2c3858b0ad6222c383888f0a221414439888d22d30c8c8b3c4f90826059c1d9853f015645961e48553018a0d8a8b1c5890b1628a41918a64878f17042dd83c702da12b2885c0372215458625d8526a2bf067c843431d8b2e0c72671c2ad19c60b140f18fd4a2bb119c6a345038316140a8adc0ff089540c681884f89c430054710514da29a3a4a872c19f0c75438e87180249b670ecc87245e9856e16442868db30bd236c28acc3df05c536ce0da8db284c309841365157809a02d41148dd2a10316342979080a2ab162c23685c6a2a711d478751518086348a36cc3d71d261b641fe514f9d2a11bc8a6c04907f90a8615b8263054142d625d90b497f72fec5ce514b81aa036422651498a6e395a8a3cc9309d2318a4bbc9b3056e25da7aac39d1ea94516057805ca0d311d409e869720d2173277ecefd1a71450e25280cb095145062c184670d752b0e5618145152d2fee0a28bfaa27f227441e81a1105544f60cc819b12a9228645088fd033222ba450c19f033622820d1c03303fa068c043401b803602aa89ac02d2269007600e83088db3034c02486d8a27706440f8513987563bb289bc2db061144d60ec8058a26344c42f9513383ae13a42ed51318d2a10a2897c02900b544ae009912aa25b098c151512b80420c2267dc15902ed090e0b38cfa8317062c12181c29de700ec07d4b9f94ea299420b8a7a8a33139c779862b0d721462351c6a30a6918ee5cf85590c7544a607784671f1d449e05a825300b944961c783baa247175c35f4f4581ca3d121fbc46701d20fda890c4bd064a13fa46bc3c506c91ed61d583748f67235c3da84170f65239e46e88e708321eda46bc425083e235a88fc4bb09f544761b9844aa23715fc2348f6ca233012c5d451179a8210ea88ac4eb09ce32a26edc04d1bb53bd61cd8ef4a22701f412180aaa2230e5c1698312a21f036c79a510d82b204940b8510b859e0cb41f782f2a21303041d0808b002e0dd2883c4b50a4d43e687c865e9e8311b47a05105816a017278bcd611e2e1bba881cd4b1b4d440671a8efd216d43fe23086baa1fb1b543548d66a1f70d9c29250f98ca643d287bc0ef0e1943d612f82a2a1e710946a14db384c609da6b2c4211b663592878c2fd1db513d627a8a26810f02c404350d588d643527d8c5851f6140b62ce85d7051d36b62bf8dac8d8f16043634cf1868600bc02d420199e2064e1008193205933c635d85df0cbe34d467882caa003160480050ef88b6177a876c03b00cd43ae0778da6a1d3012418350e79ac634de69b8da69ceb39d42d44d4381ce1d1a1f9c45d07a203a41f98d431ac543961208ec0a0c3418485b506788ea354a664c03f00d52dbe03d807f08a125fe6648b6916de2dda494c9292072419c4bf50e3a1463daa870c25f055e1792778c53d1de1437e25b82fb09b1437626f84db096e0c1a86dc4f30af505a60b482bea1b30e841e6503b8b4213fa4bfc97f2075435e15888eea0ab168c82a4f93855e3e4c6d250d5890639da79fc3d71e7d434e12f90d0a17b04f42aa85d0a16b14dc2934c7f8aba174263cc1f51c5131560f18e2898a30abc85a4baf98fe322c0fb8bba975301fc85e41fb975231e45d781fb18a92ea65d481f503fa2eb25d4cba903ee3142868c2af0545433e22f8498a19b0a34865c109053543268518ee387be3b8a704ce09089d431e11d82410a4d) (ReplayFast.packedGroup 6 0x41600d804d020209540828ab91526151c03880af225e2b042f68aad02ba2af41cf82171556054c35582391afe2aca10bc15d1d8a3dca082c01b0b8608340ca822300fa161c12b821704620a4c08285470036170c1068195044601f42b4856704ae09546ff84f9151a0d7c1e08df086bf15a42b384f90b162bf44968b2f164a13ac5804231953e2c5c0a28601159e2b140ab8706842f2b5c7268b12841b006c1af820d042e082c3b783bb09ea16242c5919302262a741da8053154200bc5758365155242d443e8c2b15362a8c0c082311c910eee1af820d042e082c3b7858900de2b2402981010b16095c12a81f3232a0eec1c08f47156a05145638b211eba235c30043bb816e1b0c2ff868507760e34317477f815e3b5a1afc01b06bd181e558811516290d7e1068217041615a41af8aa50a8e149a27ac58705362a7a1afc2170052082c2b481f3216a149c43e854715fe2cac58281810462075c0f28ddf2289085e1068ac90b86095c12a81f304462a6403e80af00360d7c0898ed7042e2bbc3038ae906fa2bb41d0862e842f083454c801b015e0d7c08981f31dae0e0410b8ae886bf161c7cf4217841a170c111807d1592014c12b82551522207c317420d842e2b9c1af820d06520d0c8ae8ae8841b0d7c5738af7042e0834571807500f22b2402681010b1609547448aaf00561dfc00a8aeb076236cc27a8af51cca2bcc5708ad5029e0e4c1188d7095d715a4293477f84ae022a1afcae7076a085c02981010b16095c575833715ea39841af8f5b0c0316242c5877f1e4a144c3004ae7842e01e4564825515cd2bde10b80791592095405b8ae795de151c57b8dfb15e6172c6bf8ae69593095459380af159236fc54b4b27964e38fc5648ad304161dbc8cac5890b16464e025830ca23f012407e4e3f842e2b22593cb2704aa07cc71f4f5b955e3a2602080fc9c7f00bc2c38ac915ae36fc1a18a971c9e17f42f8805b02264212593c5690a8e2b24105852695fb16242c38afd147e21e42898a3a8c0f006c2a385890ad2159c2c58255060a0d4c27c8607038a3e2457a8af715d62b8411b81d71ea9181e2c4858b002a181a43ac23703ae37b2439c873082e21d2591c48f07862c74589410181a6161c080829b16462c52080cb230202161c7ad4b23853a040c558c58705362ac258ec0b71c7d2c0e14e8ab095fb2bf427384e9164d2bf658184e515f92c6e0958a8f053a29fa586c58705262a1a56ac58700b6017408981dd1f3d1e561bd8ad48e0f1c1c0ba46018f2a21ca27dc2330c01006e00d84fb161a2c8458d8339163d2c361948a918b12162c1824a8d9d9e21f411144fb80360ca42b485670b0e09545488547151a0a4c5868e891a02005427d4a918036447c19485890b160c1458e4a8d84aa2a3407d810f1bfd2a3600d83290b12162c1828b208037006c1a3832d86922cb200dca8d1522006c592832d16592a362c3832f151a0a4c587801b150d2a361a2832f164603ec88f825500362a346ff81052323161c14d8a868edf008c00b876e80370ca412b8069007600fc8c89193156a006c58f519384aa0ca488f825700d200ec8c88345165201a40088dff02b22b628c8cabf053a2cb288fd11f06820cfc596515d808a3a2288fc3290b12162c1828b2106962c7a876c11302de421614d8ace98b314dc88f4b4f9456316463881cf16bd28ae51581d703a22d3a515cc4f03ba2d42496ca2b01de24b20b5c16b094d323625086de983b05ac2544b4da10a3232221c163088604fa5a0cc1d16822d32863c2af0562258a3ccc48d0f3202aa817c0e102753f4e06390ec90a30ac44284fbb9062208c4354f2f8a62081a77ec5851da93a6e8638e098a761532465c52d11950a3e2ce828e89273cbc2494c05807e01a25eac79306092e9e22091388f2303bc7e98d468f130f5c7dd478385d2235a07dd17501f51c66077915c81f701f485a80fa8e231c645e9470988de3a6a37fc57f205d03ee38480fa82e33bf471a40fb813e025c3888f010f2238245d3878902e21bfc15c878308322f5415c8019002203ea5eac0e917a52e9e2188f011c121c443c880a3013e025c03c8019002201ec0b8848d08ea2e9c602814501ea2f528c7c2fd1c85382608480308f33028c04f807f00f63822388d1230e2113ee0e184fa8e231e6438846b98052146c8a286b90bed46362318b70a3170adc606506184be41828c4c5bf0d7d461e2de8d3a8f3b369431f865f1a9236ec14f82c48f3301f48ba879d0f312f3e6c8911097432e845e74f4d8ae63d328c2cb7d09922e223cec509216a1e728c1c07f00fa14aa8c0c5bd0d7d45fe289819f1f173e2c6d842698046008413445038966140a8bec4690d7545ee2db90e58a2643928bcc45d08ce27324ebc45d08c6275a8bbc46308ba28328bac07d00fe38aa7bcc3031ef145ce11180bf011545c6157907ba0f642da8b7c4630d7545b615790f9a1f242da8b5c52d0c7544c615788568d9316447698fea853b1b2414e812500362c5a809c837129a066c4534827904e404c4714f218ac209aa681d13100b51b2600d8adc8d8f19b4348429d80362b7414e80c31c150fb62c4858b14be22240cf893e853b006c14e811515210a7614e85870b160fae40880ef0f990a7600d85890b0e162c8b587c31dce1f243e383ef07d60fb420d87bf1a06)))) (q (q (ReplayFast.packedGroup 6 0x70c0ad8b83047a2dfc02780db16f208fc5c3823b17020a7c0c0809100e608e44bb860304922e2c2758621125a2e14598805516f604943f442498386056c5c181e9847e239c5c3417981b62de40e1815b170608fc5c3823b17020a7c11e8b7f030208e40f4415b81be037400f8a9302b62dfc0bc8b8b09ee04340e3417982b62dfc55a8179166209245c280db16f2037406f8239003e0a1414581c68493077c5ca41798386026c009806482b72a6455a815b17260e7c550809102f22e541a88b9082f32adc5ca415b92ee2ad45508091009e036c5bc80730472364c2068b8b14720c52048c1c30152026c06d8b7904720064048815302a22e4c5bd8b871a1a05e40ad8249172e2cc45c18b7f03a610345c58a391ea9070e54b81c3170e0434160431b8c4a07a631181e883870c6c1b683a501b62de40e18b7f01ba037c2f0804f1526103c2bd851f0c510db618d83a501b62de4039823902a2070c5bf804f01ba037c2f0860b0cf611ec30a80cf15262e4c46b8b8d086a04dc14f8b810a3e15ec1b682d308222e2a46bcb79009e1484314c6291701178654985e117260e6c1cc8b8b171a085e28e82168bc32a4c2068b8b0bc20e5c5c645e18a3a103c2bd447b86360e9406d8b7902a2070c5bf804f00e608e400c8a971ba60e3405588d7172611ec1c885e088f70c6c06d8b7902a201cc11c81c316fe013c1d28dd300322a5c1c6847b0155235e1c9847a874b006454b80ad157202ac1d38b8e8637006454b8b97063602b455c80ab171e0e9446b431b972e036c5bc815103862dfc0278073047225dc6c98d910206239c5c5831b1d962e241948cc914f125de1cf839d172617862068b8a83872a740e144f789e213dc2bd428b95262b1c5cb839d09c201cc5ca833d12ee178211ccac515920a2c1338a93047208cc5cb8b810a3e3daa564cac5044e070e00f81c2958f13bc86d4ac596fe08d45c38227152e0afa05ccdd701710eee24883ba8013139c11b81d7037218ac34280089587074c8824ac18482367235ec6bd17092af60eb8b94957302dc5504ab783ae08dc0004ab5816a2a82558c0b522692a8628c8b30903f0d445ca4065903e019254bc15916f5196e07d80ab1d52089c124823f17022dfc5c18181156206e4315865b1c59002611b81d7071a0ebc1d183a917262e3c5c6834f016e002454b4829816e376a0ddc33d03ae13a40dd451982f22dea1b5c0c90c5d07461c782d106d505e60bc8a9d1bf105e65bf8b95018620a45cb817917062a84702806d00ca2df4194803f03a214620bccaa102f22e2c5ca81d5018601b470a832906aa2df428cd1850a3120a65bf8b9501862adc5c1817917162ad4550806d1c2a0d548c284df105105e65508b9503aa2e440bc8b8f0dba2e24167833909d208ac70a8b7d02fa387255bcb9501f609040618547171e05e45c583b10c5d2ad61d880c300fa091c3174ab181f613a42738b8b1bd22e5a145c28b170d2aae0648b7a955303140554aa7824a2e12552c6e91d3d2a8e2748b9490532e045be8b83043e07d40ed882886b702dc02e417981860c441da817906b601b4550c12f170905e601f8179170902e605c83bc953f0ccc5c84a9d850a2e1254dc355180906ce03a81b2953307545ca431589d60e746c88627062a0034310487581f62e52000c4e7000221d223dc27d16f5002623d83bc800300040048bcc952f01dc1c78dec92ef25dc5c24a8d97220ce45ca4a81970a049c53ccb3114730cec5c8497796f6384409280db16f205445c38d6f1d6d24b65ca81d116fa38e45c248e7881a235e2e58b92903f049c5c2431b89d60b3c1ce831a90173a4487a47fb9e4e3a6481947b394721fec81e84270842202a3cac5cf0b1a29e23b7c41f084a297a383c9d508322782303ca191426105c50346019efe28622ffc57d12ea0adc4d8457d85620abc4b2456992ee0ac4157896689eb416c27a82af218e0ac484d44f5a12a105c1f6c973056e26ba1ddc39316390d9600d8dd886bf105c077891c861b282c077892284ab1ecc4734217882215ea0c7cbfb17950406011818f09b60c3200dc01b020246445408b1b00362a1c080c1010b0e085c14d812f155a08c614e8ad8842f2c5458181018202162c12b8d791de604a4567420d96062c520aec3211de104168c881091619006e2c3801b21960a4a00dc257159e382c0898acf003601e4106802d04ae09543178159162a0e3459181748037006c54f810515260a7455341058b0e372454b401b820a02dc00d820d02ba0ed42e18195044607cc76b837b0462057400d81f3020a02dc106802d00b617bc2fd8e4f1dae17b42e181950446013408085870b160d7c10b80fd1b920124569421782ba006c0f98105016e3b5c1bd820d076a170c0ca82230b76085c55b435f80e239343ca8ac31e6a3b1456d8ad10726055429086ab04722b7a118c5bb1622085e290854a82bb095c2c38113053643b40ac8ace820b161c2c5810502260a6c07c8606820b006c2e1820d032a088c03e85870b16095c082829b046203e4558410580360834080858b03e60414072811d01fa01240ae80af1dae2b5c2348ad315ba16242c3858b03ba13246b5889d111620e41e28fd10b1215f41f68837112a13242638fc682bb16242c3858b154a2a8455481dd099235ac445889d10720f142338fe31129) (q (ReplayFast.packedGroup 6 0x109433b467ba16e36f427b4677a1fa16b22fcc5f90bcd19d607982ff0801125e2128e7f19d21b5429986a90a9e0ed424b466f88323c1232dc57f1ed918d6084862b85be3a5210bc58b042d18a66de90b68c4f03bc233814684130214234863504111896298916e8c431e2c2a94615888e435216fce0f095109a613482de8c27034c71e44ed8a6613b22d9c59d0b65182e1ca8f848c130aec61641bb896206ea2fcc3d71d260ff4024830900420b6c16a841302ce04840888e551dc909de6a682768bc315fc6dc45db833e133e2c286c50b721acc3238f21099d147e2578559177e149a08cc04d023114662e283ff01ca418227bc4251cfd13ce33290b6899b1bdc73f44bd884239fa23dce0d0a55115e35f829288a715142e341dd83ba0d2426486b8877f15dc133826520a50ec6282858f19e50e966b086ef0ca61a6483982a282c704ec0a081630895080e1d282031101029604d80a485d7249417889268407080c1d282eb10ed0e967a1820286db0db407480ef0f950db640780e712850d6e05e808c8637119c22940938cde17bc189809300b50c5e251831706b90bd60ee84c900be3c0c17a431787420dd218ac3991d610a2e8ad8e06850b3a146b1415781aa055c0a1427d8bb2171a124c173186d08ee298852d11bd08e622b84751d9a10ea11bc3ad1dd901ae01e806a842f176474541e98b0a33da0e1d149216a128c77b41bd8a7638ca0ddc2f1099906e62df85c522cd06de25e832509f106ce0108f3882fb03a4073893c82f3205c6cf415b80fe0eac75f4137944e149a030ce87226e149202ac25d1a85013e298867e804f14c404284691e6500366a58d528013119c2318a62800b01145d4400383062a92000c00115562e4428c8b31103e000c5c5840d17262e4428c8b31170601545bf8001015a05e43418005171e0e4c24883bc800b00040658b7a80072e0c02a8b7f0456146459881d3000617b43368d85151a2a8c0dc800d062d000e28c8b31170601545bf81d3000202b40278a97000604440898a8100c1000e28c8b31170601545bf81d3000202b404b804f152609cc2d180031726101c5c8833b036e01740308b7d005e06ec0c48aa51711000e11585191662074c000839b16f609f454f809100060014725862a800300045c78027026e2e2c02a8b7f00121464598840d17222e4c1a6849102f21a0c0ad4001804e04dc5c5800900aa2dfc11585191662074c55a804d152e0e8c0008b9501f602ac1238b8100ea05f46c981b30be2138472c8d01171105f6000813717160e8c54b8b9501f602ac1268b87081a05545c9400180aa04dc5c58009172e05f45c3802716fe08ac28c8b3103a62ad42068b91172605545ca8351000106ee0278a97022604441408b8482fb04dc5c583a3004e1464598800900aa2dfc0e98a970cb62e52013c13717161464598800900aa2dfc0e9804f152e2a4c0be811104e610242068b9117260e4c1cf8399171e2e5c5c68b9510ea0b746c68351048e2e046b98d850bda2b0c72c80271712428c8048d0082fb2e140928b7a826f05f428c8b3100122ad402a8b7f0456074c5518137172905f61cb8b8d02fa2e3c28c8b31152e363451c800900aa2dfc11585191662074c55a8f55172e2e5412384e9170217e43158d850cee17b418b8005158505f6004805516fe08ac28c8b3103a62ad419b83911546176a004cb8300122e5206fc23b1df5024619b835a8013024400480fb152e139c2748b97171609046f140098a322cc400481d703ba2dfc5be8b85050a36d2004c00901232dfc02ac04f0d7a2dea004c055172e03ec28c8b31152e08dc00480ab01be08fc5c388e717160e7409b4009846e146459880a9071a024409b8b8b001206045c08ebd02fa2df209bc33d0bb5024628c8b31009e2a5c04881370cea044c30481bd0221015607d851916622a5c0328241171e02ac55c838d07620eb41d98b8b171a2e4c6ee80770cea3644304805503861c740168b7d10fa06ec5bf41c38a322cc40eb81dd16fe21f45be4055952e03ec0328b8f0a322cc41d68b8d07622e2c6ee86770bee19d43048d9100ee0ecc5c9838d069e2ae412081bb16fe13cc0e1805500b5070e28c8b31009e2a4c017802d17122df46da818305122a920ddc51916622a5c76381bb1bca2e1a0dbc02d015a01745bd81d901922e0a0bcc1d304562ad40278a970be2189c0308de70005056e55a83bc826f2dec55380fb156a2e0c55c8b8f152e014c06f8dff17160cf40568ac1172e13946fe8b7b06d6013c0888d210b46104c1df857509f21ffa06fcb31156a2e0c120823d04762e5c5bf8b8109ce075c2fc862b0cee037c5c5833d1d95037e55a8b83048207a45cb4091952e02b455c8b8f01f62ad45c18ac1172e37fc0558b8b074202441698b8c81230cf474e4065819a2b0202ac1131bde2dea001c1d31586000c0db404f8472033c54980db01ba037c5bc80730386024402a8b9704820934123824b17062e1c5c08b7f156a0a7c0278065171610345c98217171a04dc1cc861280cb070c02a8b9704962dfc0ad82471702060411c8013013609045c18065154606e2032c1d300ca2cc20adc1c300aa2e5c1258b7f01b62de41268b87048e2e0414f818104720c6a02ac1c302b62e0c11d823d17022dfc0bc862500aa13842fc892d157a2cc202ac1790c4a) (ReplayFast.packedGroup 6 0x30442df8456812b02942e285bf019e12a404a8125191616fc05285c5019e12a409281091c1e04cc10c8bea812b029404a821382120aea04ac0a50b8a16fc06784a9091e002410d9109042612040928123195e08b40a88b5d009a02d465a8073086a0e6404a4481998e330c6408153086a0e6424086a1151a344c5b2421b814a04242df821b0b8a033c25481331c1e2faa10dc0a50b7e171406781250951033e38880cf1776029432a849f019e380409881031d11033e388849f090a121c0398655014a044c0048805009a20245d28bd32212084c10d82191d12249c6248c25183630a40678c4302fe00b47518ab090130024068802b0212103401882bb00e6311c6208151174a013488482130436086449380c10156089c6248c25183630a462182d1072e05fc05a8d82900b029424f812716951c4624f80a5186e020424f813302421c4236ccd2f223d195605285c50b7e18d424f86d9186d029605283f39d2a24b469340a5801203e44b98487090a10341f98bf517a6014409f8bc903e6029424f816f1a26399415f8bf9015a032459d865500020e445f0802902a208b433b85e3146a2fda1f9c13f01f220140528e6507e60afc32a48058e3205f409a813f180505f60be880901de1f121f9c719055e0fcc073880487e7246c3de83f312311c6638c87430f7528d61c08eed17e519de1bd867692e717142df84a902b2185238cc0e701d2242233bc38f0bc519be22e81470c36185c69a86971ebd18568a1816f0951146608d805711251226163865f0cc218fc3678e7a87d70fac07480e71289002630a8008846b2ad474a40098b8a0f7c223844d1e0208d424480090cde28d433b89010a3225a2337ca15136a248c2c284630bbe34d47d38730801317141ef844d1e0208d47b880090bbe34d43378aa1136919be11a8f0108e23dc400485bf0e3219bc85689728cdf08d478084710e323dc400486bb0dde38d435285bf0cde2a944b48abd82121faa552cf7100120abc4b9d04f0a6600247b886411ab633da38ccf710012177c69a8a6312a243ac4f046eb9a6a2a82244c6eb0afe17141ef8447089a122c2448471046a2dbc2318abc8dd72a9448e89af04be171422382350dd61c6450246eb935e0f7c22684710e62039451a891d04be25cc13682b70dd618f2552cac108c617141ef8447089a11c45528ac108d2271a560c57f0b8a0f7c223844d09161224238823516de2af635d86ef1e1e14cc3d94ab99e1a37048694aab8102093c10f4aa795422a8e1578c7f21a12a861868da712452a7e23189c692530ab489647b38b7e2a7a1e3c9c3082e271a11ac929078e042411a8ab9090616fc3d98f0105351ece0b98d070f6630da54fc6710a9927ee3148e7e930f34dc313480581de1fc23a1c0ef01ce1f82006c00d1b4d1c7612e82ad20c50f1e1e382350b8a1c744b689f7122e26a412e80ef056e09b431e813d1b1e354c6d084711f9d1c761e382350e3a261c47a895d01de418238ecab90cef11c40b8460793c619ec50b42358b8a2a8c39880e50b7e2ad472182ff05ee1afc11a83c70c0e2a7c1e383df0b8a2dbc2e18aa10cee1c744d48f8d154e257238ec3c70cee1c7483089fc8e3b369c31e813d078e0f7c2e28b6f0b86130c0f690c90a4e357c29984c70b1a173c7c982b712d919de48b89070b1a45c426181ed2171181e39880e50e3a452c2388aa1100a181c48b8aab120d181e2c686070cee369c12f863d027a3c344fd90f30fdd19de3ef8425138d181e2c686071f6e1d0c2638677138d2a8e11a85c520362a8a555c9350cf61f02402c80513fa272433d8a5095470f7c14581632256100a51ac731021228d2550c93b1396418450042358b8a405c17d8aa1202a2a7a119c2350466317a550c731146b034c38e46078fde1f7c4bf8806878f171430383c7202a437c54f8a35202d2a7e1ef8b6f153b2a5c7494a358c0e0f1c39883031a4d092e1c3814c839733840e5824b220d24a655c848907be17145b7848b15411e668818f0c878f181c49485bf0b8a12d455c84830912122c26d82151d360f1c3cc497f855e3ae2494c4b509b61e4c3c6460795721034244848307be17145b7848b0a5a2a8c33884471c0e11c47808a99125204247748a9f1dd225fc6d3863d0c8a04f43548f0d1426181c6b3497f95562532494c3df0b8a2dbc2df85530a9a14dc0de83c9060a16fc29981bd0a42154c06380c1043e0654494897f153a24ac51e887514692a8e55c848909162a8a55cc5c5156f111c73b4ab5a1aa120c7d74aab923e19ec3e44aa387be1714398828b1546406a553c4c321912a961578fbe95470f7c2e28b6f154316fc338854d0aa60f240de4a9f93ca28643008f0712a92a765148a0714ca274453382af19f92a6648789d113ba21d44f2416382c6114254bc0f101e6009231ac46f0c691e262c587889527144c8af4a8d80ea455a540c4671ce529e60e98ec883a30ddc0e841b78b3e06da51cc0af225d25de01491449287167c890493d88da39e2496c3d7229d249e0608e6091cf162c79f48df8baa3aca1d9c3b32139235e1ca906e913714bc7a8488188b23b7243ec265204521d62338fe2903f144444d4175814e05d240bc0bd1cc1203e1a98e268f17011c6aa471d81ea03e402490168def04b47e946bd81623c7a35ccf09194919fe16a8d868cef))) (q (ReplayFast.packedGroup 6 0x1b5c6d883c510a2145c41f443991de25a44b0845d0c3e191c0a6827108721b346d881db107d10e639c8033056607cc05885e3032a23bc2c286bb0a5a3d2c2be43f388ba03541f98f0e81ab1bd406a86ec87e714cc1f9865f1f450fce2c2845d0c3218fc34c86bb029a09b42b1843906fe25721b6c00d0032002404a9123013e23bc4b4896108ba17142388487090a3efc06a8f0f0a661cf43d940d58b0a1bbc378863f0d121aec367826d04e236c42b18195098e15f426f8f1505d2259c1fa850b12be463c4ad409f855e0354238836d07e61e644cf845d026a027c86943f3855e0db40728e9507e50db647c87111201035606a80e51d2a0db41f9c0ef13220e9609a916c86db039474a85c50b7e129448088f708360f1447940d5855e418447c890108ba04d46b1858d0c2e04f434b8d8f0b9e0a8c3bb85330ac6078c21f83670a51027e32b86590d3a1bd47da843a80330db42b280d5001a0abc1d283cb0786043c084801907e602aa00cc09f02de00622b2c3a5079624b474a8e2501ca18d21f9c53f0f650e961b685bf0b8a1294238859901aa003400486031e6e035400685c50b7e1294238836d0b32002430190b70cbe197431f8653027a3c343118aa686db16fc1b683cb0b8a042408786150c4212b21b6c109021a0fcc74a85bf0b8a0254087861508e2111c06a800d001205bc6d4836d1dde448c30183eb0aca0abc55c83a5022a2cf21d2c803074a1f121b6c109021a0fcc74a85bf0b8a043c30a847101aa003400482af0c6a0db42c985d10dde194c34c856502fa117483990d08c6b03540068109021e17140b785bf0c2a11c42238009021204341f982af0c0616d4141827e8c43025c3104623826a2974077894a81430b1c6de8db08033004400c80a101fa0afc59f4197832e1362301c2af20c20b1c32f865d0c3204f46b085dd9ac6252a2b2c13502f9035689180d487e703e449680f4842745d43ae852d0ea5083e29689ca81ab042406a41d99212106c482419d9cfa173206ac29b021e04241f985bf0b8a042430a8009027e07cc07c8719178a01cc06a8b39009a06742568be902de02dc6b480bd01922f8c0008bdf02a208b4014867717ce07641078bdb03ce188c3018391081a2f920eccbdf009a07cc5eb821f03b2148446b8bec833b1c6407c849f1795035607c87191b2e2f2a006c00d01aa06742b285c30012448c74a80e5125a084c136863d0c8e363c36b86351996177231acdb11369159612d825d04be18d2109c19d01aa00342b2821304b6097431acee512b1084e004800d0aca3a5407280d5061a351c10989b10a5a26a22b2c009001a3a5407285c3224603540ce892d1b4e18f46c785650bbb284409a90f520b6173684f810901e915960068e9501ca002406a830d04be369c322861d1a8e084c25785130a5a218a257cd63141d10ae21583d4890327b44f881351f9239bc4f9845983c642d2215c5130a2e27c21eac6b110d5084e07d819d0b7e170c2e28009001a1e6c74a892d202a136c17d8025041e427c16f91390a55067606a800d22463a54109819c861b117423489f88427039407d874b1abe1dd20cec21300190356004891b120604d422e85bf0b86003489189230e4a3a544968213033a03d406a909f052a0aec8c588f084271e6c74a892d0b8a0b6c69480d31b5239f4184419d8c6a11c41d282b7021223c2052c5c31e2a12cc17d908d0f15003689180a5135600245018135012a00342e285bf0952129450583c513d6109c3f881b9027e04240928213212a3032052d1230012025400680a5033a0f544da8923061a358c30d8d3521d50f5620d89a7122a0f4e09a80ef130d067600685c50b7e3f720cbce7d034e137a0b6d01520a502962e285bf094a448c0528a10801b02540048471001a05b43f98a03083e448c508416d82da26ac48c87f1026a039c337416d82da1f6c20f9123136905b61e88459026a10ec34d8d3522462a8420f90eb0f79029620d83c513d9003608480a502260024238809502da0a4c0068959120626b48bc89ab090216542c2825d07a218f409e86970aca10e42e68367095e14cc292400d891e003447889710caa25ba006c5a5056e0034501876b12321da4432842b08ba04d434987471b2a0f541e9819d032e1772006c2b7051e246c077800c851f119c09a83d10e8d05b623885bf090e0aec09f8d0702da26d44d5841b078a269a0b6c16d1422280c4b8891b056e03bc78b416d88ba04d46069095056e0f44478843b01de3a3c34d40a58b7e121c14785c5095a05b400480a50d4204942da4747a22e44b232ac0ef0ca91a864da89231422282c4bc81350c4e39c46d0448192b243dc48140a5814a16fc687428f8b7e0024238828f09021a82388c13508ba0e92350c9b5124628441868655826a19ba240c5c50b7e12b4243848502da029405585bf1b99029607d87250e963e643b64095814a042404a40cf922603bc4ea4095814a02540049123019d086e0b8812b91de03bc4af40cf8b7e06e415d85c5095a1294238813f019e086c4ac8903136a09742c8812b1d71086e0b889690b1a33a48018dca819f033c88080cf12fe0abc4cf8135182d033e067897911e2163475c825f02571d1c07280ef1d2a4252067c0cf02563a5415b8e8d061a2fc2067c2b7192d02560528109014a00240dc813f012a) (q (ReplayFast.packedGroup 6 0x143436686d319b23e0c31f86b50ac2093c13881cd09da15320a5c03300120064076800d13ae02c400384170eae42bc2d2835f10ae45fc54c40b18066002400689d701da00647e889aa8067002400689d701da00642e285c3006602c40a58f1912b1052e2e2811a828f0a6c5e5411b87ae042474983fd0092046608680f481631d2c1eb842508423a4c1fe87db134e0ba48c782f7135226c454b852d184241e44d9887d12b100ce004800d13ae03b400c8119000f001c1658dcb0cbe15745a140078b7e093c019800704e219143548deb0931001e7368489045a131c0ed80b11a8a157413686450c3a1aa40a3814d1cd6359c24c815107260e1435e8007034502c636686d50c3218fc354814d04c212641c281a2806712241168e6d03e616b481586cd0daa18643548147029a359c24c8151006602c41c983850e9e178a08cc009001a275c07685c5084204643a6811b231e093c3a9875d0a5a1bfa08cc5c51d2610840a580f1001a0f5c1fe80490012275c07680190afe170c08c824f1f0e0b2c32f86610c7e1b3c13682710aba1aec2d484c7033a463c17b847f1f710676024819c823317147498421029603c41eb83fd009203b400c857f0b860464163865f0cc218fc367870d04da09c42ae918d0b52131c10d819d92b606744df421ba31e04247dc414b87ae0ff474980491a4d046e004800d13ae171403e807901f61d3410f918f032a1d4c3ae852d099d046608488510b8a3a4c1eb83fd01e2012400482f7152e16fc85d81ed08f503b600c857f001a00242e285c3202203b408c890d1206242c390811b12120f5c74980f107fa0ba40a58421120a463c17b8907121e2a5c2968c210d7616e4488865f0c3e167c165814d0f160644555414b82963dec08488ee8297042486b411b882e1a9c3c04119801a002480880190afe04644a38135043624fc1e8811b0c2e1a1c327814b07ea0e1c49a411b801200340768119123a251c09a8d8f1252046a10dc00d001204644a38135123a03b42e285c31d2603c4079821b050a192c32f86cd054e173447d82631b5a20da153c72d1cfa3cf44a68fc9129d0a16329912d023508e66ac8d6284370ab408dc10911f5046607680090232246c0848d4f11f1046600680092022006409a857f1ac60a1430b861f0c3a1a5c3568663216e11d421e849506f2245a076c00d0012006407687bb0f8a1f1c3de81350236409a076c00d0232243421280ed1205046600680090032046448e89471ac6046e30e8663216d0466006800920220064074867b123503a6212857f026a358c142861b0c2e187c367860f0d2e363c3568d450b5a046408d8d670932156c2ae834f016e11dc239843f05460a9c03b837909f5027e0618436803302540048019013e03a40be409f801a10e404a80190472027c48c867b0f8503a60068439012a006411c809f0b4a3b9c074821b0f7908e649f80e90f8d00660848095001a002421c809f003223ec47b88f9082e0f4409a823888ff428c01284c31dc90076008801c887303942e28e9308fe0034004843922ee027c12f80190b4a03bc5028a030eda25bc09a849720720d7c4328a090a1a163c2d486cd0ca61a64242c2a7090a3a0224bc09f08720034004917708fe03bc5028a03092e04d423a8ecd0879125e1b384938f1a3d2a242c36703c638aa23fc0ef012a10e404f8a0708fb2a4c43244398012039404f85c51d2603bc21c8887026a44c487c44398012039404f85c51d2603bc21c83a51526296a21cc09f1e960fce0ca90e086ff163c28685a886db0abc050435f8b86405476d84b32141086e23a897e813f03942e28e93013d076607387e481db002400689d7121a242c3dd84750926093c24b409f8e320064084812a8033003400c80ed013e105c077890c813f171400c8fab013d03b62e2801901ca00340048e93139e273423a85c50032027c139821a813f039448180ef1d2626aa00cc00d0012353c13980e50b8a0064749835f140a280c84a80d4803300246a7801901de246c09a809e81ab11d4388409f8b2235146d786cc803300340048d4f0b8a006204ac5c52051006607285911a8a1b543548e93140a1e04501400d801207cc04a800d0032448c04f80d503b2353c076428f8ca244b20dcc3ad06e903b60728e951ee20ab42df85c505760fac0dc813f05be252c39989450b2a03b422e8135051e0fbc6d0847108fe11f460986590ca6129467c89270dea16e432f8c1517364244164837f016208bc2f142df8c4645b20ecc09f001a0354891800903b241844a581351b42195c30e85dc84270ab473a41d9801a027c6a780d58b7e171400c80d503b211c416f41d9801a05c404f40d5801a027c158912301aa006415d829317c5035600680952246027c00480e51d2a45e47b882b10b2a033c06a8fbd0b9d035615885bf0a6603542388fdb1dfd03565b882130b8a16fc2528533078a0f0c3d981d9183a1d0a04fd1230032003404a8009013e03540728e9502550356006801900120254891809f11de25a42df85c50b1a258422e873d06da129406a83f30142173c29983c507861ecc4ad8c1d0a2e109c3d043f38012006404a800d2246027c4b085bf0b8a23bc4b4836d07e611fc23e84a508ba10e437f82cb0cbe198431f86cf04e236c40ca84c70afa137c78a84db1a023e5221cc9690872) (ReplayFast.packedGroup 6 0x9221cce0d0af510de0778a2c880b17647f243e588d609f21eac46d0ef10c4e1c8831287a710c41ba419d84ba06721e3c52d0bc10eae1d583c714f6145451f43c78a1e142451e43ab90f62274283889e831b15dc2b9857909fe06347fc43879a2e09b42b1878686f314cc832435f8b1642341fc878a85bf12e40c184da85930dec36142a7904e404a151cba3028a2f42147ca7108ea29da142c44507560b8a13bc46f0809094e82a90e284372a5c200420f87ce0f9401241cd8a5a1d7a0d1c4c303da149a0cbc0b503be094c72c414b8982130c54b40ff80022f740fb8be081c7119c7f040959092213c20b88468067065c80a8d768033038c07f844307fd00360068a570a6223aa006c52f0a5a2352004c1950bc9001e006800700123c04019821b003227842e28095039a03940d1409594de04d40a590ea8033001c0048f010066086c00c80ef012a033e83089da812b00641e88095026a086c077800d000e0024780901f0b0a033c32286470c3a1a342dc814d07ea0e1c4e540cf8436025409a80071e02217c00c80ef07d20034004901f0e1a09c44b48195033e2a6406786890d4a1e0420c8abc819f0f441fa82e909bd025610d8019000e002478086270c36185c69a8697110243ac4ed4019801a001c0048f01203e086c2e28285012a217c06781730fd60a6c0738bcb04ee09b46a386450c2200644e0918f041e279213bc25d12d2043407a80491c85033e2e28e9301ca3c040038033043604240674095812a3c0401980070012086c12f828f14e6224c15188130212267c2cb81b5055a09da151c0e720c10a3e10d83a500650a16019800700123c0410d8a5d074a275213bc277058d087e07390e68067001c00685bf00661afc50a4033806600242df80070d7e2842019c00723120a1450585c5051e463c4fa82a314020edc17d8303012a26d409a8a1b0eea086c004886f00661fdc0848e9312f20a4c54b80f1036a06940a08c07181e33840e48e25043d0a8e0039189050a282c2e28e42851f001c8c48a19051e14b4500428f800e46241428a0b012a001c50d84b107ae086c4da825f001a00248bb85850b8a177c7eb84d2850b16fc35f83e9000e003400489b5026a423c82086eb0d35086e7808095000e16fc004800d2022248c489894b026a086c4a58951055e09bc32f86a50dde0b2424a824f076a15442998794843700340038009129611d44a84095800e00340049189012a25444a58475000e462404a89130012252c09a8923001a254410d8ea104df194c34c82a30ac633ba10dc913055e248a04ac007231202544da8009142204d40068a150a6e458472b81e306ce39bc6a08f58819f3e344b4409580124624003821b13b600344f080cf012a161480f826f0c8a191c30e86a90b7205346858385139509be136825b04c312ec3c4421b812a41820e6d0e714dd033e04a800d000e00248c4901f20c227844ed89d5019e197c35282cb049e276c2df8deb1a15033e1e885850c7e1a2435d827107ea0ba42658edb13c9025600380092312025416f80ce83473a4c53140ed86ce4522074c2ad051d00ce0738da720be0066211901c800f0024074803301da001c00c81a308422cdc194825f0a16145c4368867026a16fc1ea8f15032a0854137854d0c7a14cc83441a381d200cc00380ed003200346af851710d106762c88cd881d300640769061000d00ce0768019000e418401980ed000e0064006800922ee06746d38fd10c7a191c6c786d7034603a45018a07026a3f2473784591411068e6d386470dae18f46c7848081d303b400c80071b4e191c36b800d001245dc12f8d470b8a170c72182ff1d260bdc0e681a30436283c07481090fe9086e2968fc913fe12ec2e641cd9b4e191c36b86450c3a097c6a3859119b203ec2578cf50a5a073454b87ee839b14b47e489ff03da42d20d1c9750a5a25b20cec00d001245dc01980ed000e097c00c85c50b86369c31e8d8f033a463c3b289ed026a03a415187ed1d2603c40798e7d0b9a0adc4b5419d9fa2369c31e8d8f0d2e097c5018135090900ce0768007001a00242e28033033a27bc506918f07a628120cec033001a03b400380190012369c32386d7033a04d451787850e3a26641af8a6d06fe22420cec0ed00320674003403381da001c00c800d001200cc5098a6b026a06766d3814b8c7a363c869403381da0064006803322fe21a2019c0ed0032001c6d3863d1b1e00cc296800d0012434c09a8a48806703b4003825f003200340048ccb0a2641ac6a3400781da00642bf800d001217144eb80070eb200cc1eb814b20f2351c2ef80b112c6096c69a8e9307fa09c41748049032a06744de918f138e277461089df021a239a0cec50b0a22277c78a89dc8297001c006814b137a067428b8858829700cc00380ed003200342e2918f029627720cec00d000e06744ee852d138d067601983d701da003400380190b8a170c74983fd060612d42e69089199502c62bf8f1a8067003400c80ed000e00244eb89cf1f1e16fc058814b13ba0f1c0198f4b1c76085485d414ba2fe2162058c57f0d76177c3668d350d1609c43c88fe7032a0ba426f89dc806714b424989dc800f002400689d701da006401980b1000e105c0a58f8d12bd052e058803300120064076800d13ae001c20b85bf0296274c2c7885706fe))))) (q (q (q (ReplayFast.packedGroup 6 0x26920c6c56d031912be23384ae8d0f164447f44f18faa107c4c944ef89de216c282885c89df144c28689e2888713bc282851310d90c8627885a5088641b41904677a0a224fc23289348cdf119c7ef465788d2118c43f46558b3e3022328c46913f9193e08180248c97249c1124635817a0882124c2490e6118ae24384768c4f210461644998b161262311d0ab16b60cf46524621994e0cf45ae459788d211744c443c387ae11b422584510406122c81743bf8b1a173a0e2c597043902fe05f8e4682f33b3c0bc41c187ae162407d887d1db6057617d815c82f3071411e821c82bb12cc18181c081bf0434019400382ba000c07d83bf02f23d2a001c0030786037a29fc45d08d229321e1ce95125a095e084811881bf057400185d90a7e40541e1855304ae18840d380df0c4634bc5d48e2a8c4714fc0ae8621034e03ec26c810d1cf918867a5815c8787000c2ec80fb07960f0c2a6810f03790f0e00183c301f614fc08786708a7f0574310903f0a7e005c0d490dc8a7f057425a853e8c4338ec0ae46078b1212d484f45dd93ee14c44604551921a0abc48e41379d9e04da0dbcd771cfa13620bcc5a30b1203ec25a8e3b213e05b42bd8301214e373c8ac83ad0a4d000e0db815d0212000c2a88e968007000c08485dd02f214343108607084a1e9a310c41720e9183e0e28a271db1181e530850d1111000e0ae81b71db63c5407d83bf000514fe26c8e3109b506de2d290cb036e042429f8173186e10942138a368aa3034c07a80470aa105860b08df28c0741646ae45979c3608822b2d0a31dc9154607d84df0a87136c1818e7c8a7f14fc28685170ffd14fe3d1850b0f590c9625c8a9682eb02740ba41b782ba3b6c78a804b0966162407d81b721be0f5c8494003896616842c480fb0e2a427c0018596836f16842c4830705b2250c0db83250c46104a29ece7f0dae19943668653055e133463c8dc289fb1cc42a1901689f314b487f442b888e3d020aec42b0a6605742c684f909fa143450b917113c513f627c858d085614cc42d917110d513e62c6842b0a660574282851310ba45c4436442b82ba0a24202815d021213e4215832109fa143430344fd90b619ec43544f98a0a144c836885d0f5a19ec4364443882e110c5cf44f18a0a144c8368417111913be50b850d10d512be2348a4488871434445432186422252215c7ab0a1a206a1e0c46911050c862868a74851b05e428685050ede1eaa144c81f0886207c257887684930f64236828a8407162c1ec857a8383162c1ee9092837f0f041e480aa82bb042410185a102ba0f0429e83210aa206fc27c415d84920a241018323049205742d0828d085613e40e080fb021e101c055860f018a4122215c249051a06fc101428d840609240e080fb0792180a124c15d040603ec19184fd207614fc2b280ab07920c8c07d810d1f823cf20dfc4f109de0d8c7e08d2b0a9d05761018323037e3e540ae41bf851a0a2414681bf040610ac27781c10491185600382228c1f2b1c2f2c5bb0aa5092619180fb1fe215ac0878253049202aa215c20306463e82146c20306463e5481d424987923f02121d14d1f65080e1018533051a33a423885a502120a6c30a8248840704241468e7f0dae199410181b70b9a090c2d2829b085605cc61e82c68bbb169414d824884070a3408483050b4a0a6c65182030a26145c3fe8a2314521774495428d8b4a17943078621048614fc084858b0c460a6c146462389de043c1448ee31b350a360b4828c8487188c0df81b707ae03ec0868025229a16f423682430a95188e20684fc8c43179430783d70b1616842098c590b420a24278857a8c1f169430791630a2621ca2f2c5370bc90a362d0828d081a3d3230ac53f0a7a03ec30185d919ae0f2c2a9460f8a2e144420d888a8bcb17940e085d901f6152c1e583c30c07043c05545e58b4231622f1c5bd0a9917762328ffa8b9b24b4184879a8b2f15d4204903a8acb121c24583b28abb119c7fd45518a7a0c8427e42098a6208222a1c2f7152d13ee0df903a894b3e74801907c8927119c2348a1c84df0adc8338475026a09bc377443784c627044fa8985147a16044978437092614b45124437886e3e32249c98509f6150c519423588de08d223bc46f0c5509e62cf81c284c7134c2a8859708ee124c1318d4f13e227bc2318278892715fc4df89a7137a15748c644778b2e134c2bf85d908de11dc6a789f1092611c4388823513d9124e23785d9095212944f48ee10a5a13ec4f64477934e26fc0b8856508e211dc24945979302256c4b590b70afe197c4bd852d22f915462a884d30b2e098c2e68d4f13d6119c13cc2790a5a27a213cc57f04f117366a789f08b2f15fc4df89b9134e119c2b2cb710abb14b44db4551930225f4233897b0a5a196c28988428a8726144fa817101d211c4283c1331e8113ee09a845d09f513fe0c5908289f7193c6c78da084f3165435d864b04f113b62a085430155134e428896b10a20adc4d344c785d2039473444af8a1a28ea24cc3d720ed125e3988a30892b11742348a1e892711744dd448988d2118c510448581363412240c481090a0dec1bb8bb2890b327c1c08bb689032ee4656837d194111de80d893c88e714bc465445981ce3c1a222c6cd1f91110e289850510f1100e0478c3f0082100a21ec20f223a) (q (ReplayFast.packedGroup 6 0xf14252430d87ca0aec14e8b1884df084c7a584af04de0c3440480ef033a26043d1869319b2097c4b2430d84263d2c3a68995000e16442d486cd0dae194c3328ce313a109be1098f4b11fa22a42c880070b521b3436b86530cca338c48740b19e96084c77480f90b4a09bc00182950162015213dc173028d09be02a8f4b042620140a4c36d121d02c62be82bb17c5015602a830d1e96084c0588a13029209ec001826f0517001c1eb846d0e62405c145914d01e202445d4426f92ea09bc4d8427b9e96084c18680b11426015408489b1123e25d42c88f1d01ca1cc4137c26f141d05267a582130162284c48f830d0ca22314298911b000625d4823891f000625d412e8591010a14c42bf80e51cd21cc41748a0f21de16e45e3804f0c9a187c4f881490eea10cc13d84e3142d02c67a58213123e0c342c58e9508de039405840559e96084c48f87f501ce182c509842500aa25d40018b371361182e7a58213123e1fd4073830d0b1611bc058c86d1e96084c32888c50a6202c4001904712e90c367a582130ca20c344d84559800e0aa2186c91f140e03bc7c790eb0836191c4f886d70eea285c1bf886a84272144186866f0426182c001874f21ca195c2ac474f8006401c49a8db7084a04243e0460b861a19bc4288213000636c436586d50dae04f435486650ede21c4439846d0c1642dc54988628c1716344d4874f0ea2271c4e28f83058e454c3c08d0b056a10843054873800621cc8148d5e90e7000c6d886cd0c3216347a589a90ef33e0c12785b7000e08940408109029a039c3bc4871904e245a186c2130006214433788730cb60c346d886d70cca21c48bd90b710a90c361868917135240346af487390a219bc10980031b621b5c332846f0b161dbc436c00704f9209e85b89068cdf21441098003104e19bc6d886d70cca119c85b89c2899703bc13884cb1f89209e10980031b621b3432d8851104e21b41b686890c7e241c5b689c290db36c4366863f09960db4436487186da241a436c9071ece270a413c9f7122e3e644d4476f8a5e209c3b748678976424a42ec0030cb521461098003100515662ac84c70161084e109885d10a2144c6d886d70cca34e410988f51526257242ec851042625b42c88513122e3b4c1d5485188d214b410985130cb521160f190988427214410985050a22220c3ba887084272144422886304262152428cf4b0a5a200c28884430a0a11a4423c6c3108d110e221877510c1211e4218775109920fe49c8775124920a64c6877512f51d1648b916911e91b0e2bf8fd88ab315fc36185590e89209e85b88b490471f24212894c8fe303bc058437387b20dca21ec5d90fe102960528eda832716dc0c9407b80f610f240fc46b15690bd61a482f4901b067c364480988361a3a402c4af1dd2357c3f38ffb13a11e1e3c385e0900714b488d44ff897613fa3f9c2f109a9113e46c88a921ee22ba03dc07b00fe113a3f8c3c508d63d3a3f7c53321f5086e1eb821a846f12d42958237220d1f6e29982bc8acb0c0c17d85648fab162486447d3896a43223d9c96d11ea34fc4ae468f81de1a3c7b085a68f63031411244ef8eea13ba3d6c9c90a6222ea3d1c537080912b62348a9e86b70d6c7a484ac861f0c3c61585288f33109481b445d883e1f9216fc46908ba293a0e3c2df038d1e5653182f114a51e461278fca849b09340b447898ade15c43c481688f1b16046ea409183da1d4a016c02d01211d5e0de852688e71d5c23941699f5205a42264789849a091429347878ab212aa3c2c52d0b711de63ef852d0fcd0fb686383ec8eeb14dc25d90448493406c124423b8476292a3b7c52d0a5e22fa3b4c9f51fb226123b2d0b722e2197c29986531e46441a3afc30f19fe149209cc13908991d0e5a28743185d139627384e518e91d768b190311ed11d5e006841b0e9b1d34296852f11a511ce2398a230a62233a3a9d17304391d3646c853114891d2e233845d14b91d1e6628b65066e32fa3a1c331186112ae2c08d18866b324c19a8c9486e70084236837302c50dc61b884aa8e7b33fc36045cd8f360b542e6434587361ac21a1c73d06860d441a2834b16cd1cf61a1873d068e0cfc5ba473d96d60d3466747398f62237420e87b68e67029c6bd471d8e3a1ebc21087a88e3b109c211889886871c74399834106862dda399cb730692337227fc53709fe42d235cc6b9196d1c863908b5086570cac21b47259052376c0578bb889d31c9427384e919551c9663384e518e51c86633833718d51c766688ccd069e2da235ccf1316bd188e311871c86571ae41958bff16b51c765af8cb3066e32a2195cc9d06562d5a38cccab18e613a465d45659cfa1592353c4690d4d1c5620d91288d8716a436786c28e23108481a46ff882e433a376c07d00f2088a375c5d91f3a36ac83e462b8f86105c3e343ab833e3faa0cdc8231f76066c451428985120eaa080c183020113f6087862a890f0ae427e416b890e05aa100c58504011b0e2c085de8d7b01346c445f98b3617e217ac02d05e9013e234804e8c1708bc30546b1867a44ca02ac59100a90a2e1ef828a8203005408046ad81f62032353c45d12650c8e191859f07ae184c73446558caa412c82644f189e2105c21287d28d4b119c23489308d43034c098469b85fa137a34bc94d082e2502349c5910b1e) (ReplayFast.packedGroup 6 0x325464d86ef0302075431f863903f23fac27686ba83af01fc02880890a9e147426d84d900963e5c3ea41cb8272014404485530b7a3cec55b416d834e06940124089888e0222062c2910b3a0a6a044c4b509b612d406285bf0b8a022473b415f96aa318c0eb8c9a826319bc27889970832268a085c2b704de1c1c37540c582be15141d691550f2601fc062816d021619c2062c15f0a8a3e5c8aa824109b2096469e8dd9018a398c025807f0b12447c0df90c908ae04c20dfd0c90221057e25a90c2811311047a580891e2104e602885d90a9614741d684d91dda17642a984db0b120f94044c2150551014625a8e3b00a20f142ec83cb17aa3a6c27e8d8c80a301441d08e3b1dda38ec7a5804b0b1201fc16b87d280a338ec028835307423bb40f780891fdd030675e854c811301441e484b51d0638ec1ac8f4b00960e8477681ef00fe15c40608139003e06140d291070eae022429d8547223e057c03f81838c5e2d04420827e827315c41d08eed00fe446406d844d0b7a3a6c08581be818336d40c181cb22322ef485a85bd0272444a028ce3b1e96012c16b83a11dda12d403f860b00a21f546b640519e960e8471d8eed096a01442c4804b00fe0b5c86440519c760b5c1d08589096a3d2c7768bd507b207bc7a086d11a3e0f3406680c7018202b436f859b048605ec0c28293169a08ac61d8c39046605540288b5319120d14630405180a21c341cd86b100e21d1431b46b197561ac459a474583ee308a386cc7d1c322ed2115cc9916aa324c6438c6319360e6c1154243896a38ec1d08eed17aa0f640f78f4108da090a375c2b70fd51b462bd818901c244620f7c3a11c763bb425a81ef17aa1cc416b807f1e96103c1af46c3925e2494452857f009d07be3618e3b1e9612d4142807f0b120f240df875703de4464207908a8d870e8471d848b1dd91a5e43782af10bd066e0cd8fbb123e0664462469380061e1a345cc2b1c8a152a33dc18503e23af4704451f8ac2211428f46778b0a3ca2337c4f10fb1195e203840f0311189e15d86268ca31b343658699027a08e2115c0b504561ac231ac38f06ee1b42111c1eb044518ae5b0833316c5182e04d8e368c0b0f7420042a396660a8c19b8ba080a301340288b588afb3b4c138454198ce0e6c63744f980060af2104c25104110a8e1518c0089df18d40e24487890e0f6400a819183120642192ce831d2e437c19244ed85fa19da275cebb0ead04de0c1813689c7136426d804b04a512be2c084f8894b03bc534447381de223a22ec0ef11b9113e07387b686df04d44a542e786de0bdc17342ef85de24c2221c10d08fd10ce1848400832306443a9419b898a066a212c6051e8d107e8b0852b0a820b8a1e0c57904a50ec627f8288861b12ec276904485170a2c3c542ad8c56107c212893e8517008c7c0426f8f3211744e7426385d2134211dccc109d631da11cd1530fde397a109c533119905ae262816b042608e42828511105208ec288877504c508ee06a81951fd618fc32f8d3913fd08e606a81950d9208e44c690b503c61eca11cc0d5032a0ec412f895c842705ac10985050a2220fa109c74502d703540ca816b042614b431d85111b46439427f83c1108d084e40185130a5a03540ca8da309fe20ea0b5c8030a261444221414981aa06548b540d580aa3d2c109893701aa000c7a5821300aa05244fe40d59e96084c02a89fd01aa29444c58875148a3e340b880e508ea1cc452540d580aa3d2c10989371e96084c02a89fd1e9603544c58003029336c431489c881ab0354386863d0c7e04f432f86ea81ab03940778e95148902c61b381e30a5501561098f4b0292402c058885d00aa084c7a5900b0afe16e433290b70bfe46344ee40b180aa02c40b58f4b0426052429880d50472000c7a5858d1b621b3436b86190cca42dc3bc423980060db43d640d584263d2c11c85ff04263d2c06a823b02e23e3423a80e51a9e1cc44ec423ba04a084c7a589dd102a0a2c2278a6a81ab084c7a589a112ca19ec06a87d70516266a11cc8e3115e3e340b880e508ea1cc411d416b829201540b582390006084c7a5900b0cb508e61098f4b201608e20b5c2131e96052402a80b10a6222a4487816b0497000c1b6416b9e96084c48788fd01d23eb409a8823051625220a4c0b10ab2085a058cf4b042612bc0a4885d016205247a5821300aa12bc13786c3055902c60a48f4b0426015405884af10ba05aa0ced0b7121d05260ce80550292015400182131e9612bc6d886cd0dae186431f86890cca42dc4e880ef04963f120a4c0031e96084c0a4416b8cb603ec11c86c30bb215fc4ca912901de106c2dc85df1302191c34583c5080a380c7e2816b1b9a14e4554878284731b0c47e419d80aa084c7a585310472067413782ad061a353c4e8430d8b4a44a43ae877506410ab64ca88751341067613782ad10ea03bc0ce89a0855b45a44ca426f91fa1a5c7d5423984de10cc00382131e96169418682391f7218f4323863f1b1e1b5c32f82ad19c627447f984ef086d0ab62d289952252106c21b87a3134a1434425423991fa243c156847304722522239c5d907ca207c15d8ab2861b11cc077899513a20ab4186844f14b511ce47e890f055a0c344a4844f826a03a2219c2131e96169422788a911b222bc31e863f0bb244a409e865f08e6))) (q (ReplayFast.packedGroup 6 0xe4409d848f005a01a416b8c691cc22eac05980ac80d30fe41f48c6718da0ccc1da813b091e021c21486910cda4444634806909061ed2034cbef094d017602e806916a1017602e8c6b01a6447c1fc8d010b3e012409d867f0bb23c440a980a480bb04a45d5802918da04ec247808700ba0dec63484a3163a0e4c2418c6e80bb021c636834d147217dc34280af0276123c1dc8395071e31cc634807f0686318402e8c1e80d30124016835500d104a60168e4680bf2d44043805f147204a20a9c0fb18e105461bd8baa8277307c016811d19f504a65d58b4d1afa2d3a08aca391d122eaa064c0c916a103863728c1e81b303ec633802d015606f41138c7309d20e7435140d78d8e10b2064c129183d02f619d82d3072e190c51c40b981f203d406c83fc815b0dec3824087983e0564089802d02dd01be037828a80bb0e541c98c731b6631ba016cc1f013a026404d8e6501922eac630805d005900d60a28c06805b00b42fe8099013602747328bab01862d44043833718d6393c1648c651dda31a2016c02d17b2026404d809d1cca2eac0618b51070e17c451c811518d900b606180c9010e00d46378157180e054c5a6802d015a061c04c809b013a39945d5807101862d4401480c918c20cdc635803518de0e4c1c389770e4a17bc11782290bf631cc62f81f10a4207cc1648c68815b026404d809d1cca2eac03880c316a200a40648c61066e31ac01a8c6f07260e1c6298c4f12ee1c940fe85ef045e08a42fd8c7318be0b242908c68810f00d40168579066e31ac0438c07089a171405c8bab028a307c5ec80c30192318405680470092314c627822518ca07f41c08824815b00b40438c0701722eac0a28bd901ae00d47a080fc810f00b407080990275017601685730af2026c57d81f303ee017201ac33718d600d41c8834480bb44ec62f4035806a00b41438d6e806b0e1c19b8c6b013a026c04b8c6301722eac60f80c31d822d44630822d18da00d40a88c07081a319c02e8a390bda19b41899111059a090c634405d822a39445ec403596a200a46308071070e02b453c8dda805b02f4636805d066e31ac0168c65010e00d41a24087805a31940438097013a017404d8c1f1d8231841d68b5118da0e1c19b8c6b14721dfc2f685f703ee199c3428c5f0dce31cc29081d118d100b60438097013a017404d8c1f1d8231841d68b5118da0e1c19b8c6b005a28e43bf85f703ee1a1462f86e718e61484201838f18d100b60438097013a017404d8c1f1d820eb45a88c6d066e31ac57d811517b2034c207840d080e1ba43c5802d18cd021e04b809d00ba026c60f8ec118c20eb45a88071009a11c41c3833718d602b457c837b07060e141c08c6918ca0b5c89c8243180e021c6398395045e06fc51c85ed0cf21aac29a81510bd506fe1d68b5118da025c57d8113022a2f6402481bf01a63832043c05d066e31ac1bd8c690702319416b8243180e44e41428ba7012e027404d8c1f1d8231841d68b51070e148462f822903ee021c0f383350c6106fe04c80970092034c0df4087853e0934631402d98c2313c0168dc7010d0cd62f8833488070e1c19b8c6b015a3ab419a405d80ba0cdc63583ed98de1244636402d96a2314c0168c4e875b030c60f433594f225da02ec05d017b2eac05cc0bd183d017619b8c6b18de0e4c1c380ad013a026c04b8c1f01860dac5a88c6100520cd405c805c866b0cd45a84387866e31ac636834b18e10d661a48c70868b103463343438efe07dc2908c5e866f032c60f433594f23182187cabf0b8d0c1e0cc8c50858b06547a542a98552279a15ec6650c3e0b2c3c8814c8553255c1548da50c7e0af2154ca1b055e0aa47148653057b197c15e42a9832a0b140f181f5055223b2162ca1b055e0b1433283068553286c15484f30b8a3f54183c58514360abc162879d0cbe065431f86531b4e38a40f183070b7229642968a7b09be0aa4252846d046d0c1e22a82a8857b42dc50d42a99436255c83080e51d26129214ac583070d0a46774816b07d509b6158884283f3416c3a381f90c55094e39e8342848711243da422b800605aa10ac21504562d241998b4a84570cdc19d8c4a842b31145a3834d188d07e61a6833b197907be22e88ac83af44fc0eb913d204222b20ebc89d227a23aa0ead1071d0e128c28141cb8bae16c20c0c4b504a505ee09c8ea0821718fc344810a82731a2431f91410263119c265410b84da158c7ff408993ea0abc4e0405180a23e5c04483751c763d2c054809d075a08dc77d854e81130144044854f0a3a136c29b813700a202242a985bd0baa387c2a7851d09b2042c17e8f970a4214dc18781cb03ae136c2998139026213bc11082931dd62d3431341319e8211c417e83d9032a0ba403f8367080604c40bd801f0ba61bbc37a863f0cca060415e873101ca2a5c1388295066a1b0a0c0c63f058e41c4491413189a615a41f684631aca416a085c1d700a202242a985d5027204c427a80510112153c28e84db1c3e3e5c290855309b2012c18381390a6617540ca81d700fe042c0c08fed1cc605ee0258ba9052605ec6438c7b18c6325464d8bb103aa07dc31c418189de0714019829300c61a82098c0510112154c2ea81d7052604c2085c295021604c664b8cb718da322c0ea884082173dc409885950216173c6438c7b18c6) (q (ReplayFast.packedGroup 6 0x3de095827081c3204c52e841d1465036686084da81af416c13f40d19c8a340417084dc818312dc26e40af8a62177a055c4b509b212d426d80d10bb212d40558483046a0f7c05740ab8bb2030429c84b51d3602f4068875f22ea162411b867b03da3af4696860f0422154c10b83cb0dba126c69786d905b202ac0a08ed102ca060a068c4b51e96380c26c843d1d7a08da064c19501a903060609106817b43145de4037806e002a05bc8a1105a20840d0884a8167119c34740af88d61e4c22540a587a21942049c1950d25023678087cc811706d40054077855e1eea034c537229242d4034818500ee3b6c0258ba903523b6410585e30a9e33e4043c05107ce05a203bc79f0f7a1f24289836d0f7501a63cf858d0f7a3c543e485130b521b5c33290b70f75017e437917110bd017602e85d50d7e017602f805d14bd017e02c8a631112017c2868a612292019615d805080bf298c7a5819500b2264c364893e80bb298c02c816a80b70abc27c405994c62814001836d139d01568c68898809b03bc14a40399e9645d401a803d1cfa13640db81850046162401c90c9046d00e60c282bb00a211ea016c2a920b600b201bd1150e3100d62c48e3b09ae3c040818df51c2a427c14c80d301b6063a016d147193500ae82d8c2c801f0484757400b983e00ac0168c65007200dc1a98c6b0016003c634402b810e00d45a88037065201745ec802b007200b4632835318d602dc02d85f70d0a002c8928c68805b00dc194805d17b200d45a8802b005a17bc02f402d80ba2f6463683ef010e00d45a8800b18d20b4401b802b065231c417a8c4f005a19ac179837d1c362eaa01bc03516a200dc6328359006e319401c8c1f001631a402e8bd9005a31b473483ef082201341be8bab00aa0ddc7138c6a80ab072c5168e1700a90136043805d006e39a45ec8c6518da0fbc3fc80350206041c0058c69009a31bc1cc82d116a200ac17986690cce0da418a84310286301a026c40d007100de01b8c6b007234041d18c7101f601745ec803516a200ac60f800b18d201dc043802d02b210343178c6f044e0e640268c6302aa01640328c61169a02d435e405998c631bc2e58c72809b31c407d802d1c2612ec841403798e201745ec803516a200ac01c800b18d2021c1c780b7069e016c2fb8685081a0fb41de403580720324636803518d6002c634805d17b2319401b82d1067e0ddc1f782f30cd2199c0e8403580720d5c60f800b00ba2f640918d091dde394c5d58f91006900e66338c1f001631a402e8bd9010e013463580391a122d44390802b016e02ca01ccc1f02b200b42478d11009a31ac0058c6918ce0e5c5a88721007101366338c1f001631a402e8bd9010e0134247849f094231b4637805900d2048c5a880bd06762eac88889270ce6319434a8ea480d3002c634805d17b242fc7498e53180e10d40be4059983e00b40ac810902dd013660f800b18d2319c169805d17b2021c0168d0916a200ac63680bd06762eac8888093124e19cc3358c650d2a442c1f7842d1c36015201ccc1f001631a402e8bd9010e00ac05b806900b631942fb86850772003e1bd88171755002e0578bab001600e4045400b801e31bc0578bab18da0d9c5a8800b01c202d46358c6100b235f4633833b00ba2f64043892701aa31941f780d71de9003e0578bab005a023402e8bd9014a319401b80d9180e034403980af175631b4043802d03e603dc01c804316a2313c0268347183e056c11381eb18be05fc0f286310be2003c678805b059e31ac02c8c6681ef02bc5d5808b805a022a052c0af014a2eaa06cc0af175600b406c8c6f1e6a004c04540d9815e2eac1b380d918d63804070cb51016e002a06cc0af17560d9c0168afb01b231bc7008f4916a2002c05a8c61183e086424e8f5c81b3112488440af983e0d9c68980af18de03648878c0681b301740a28bd8819300b454d40af96a202bc005405998da307c02e8bd9005a2bec251873100b20d4c1ab8c6518e238ec5a883ef016a31846be8c4f14561324445405989460ea41e68c8d0bb20f94003835a801731b4634805d17b22d44015808700160eec635400b88e201745ec8b510056021c01683a100b20f34194805b0bda17cc33686790d2a03244078c670a8231c406c8319029e0594274800b18c6148411940c9874200b41e6832918da01745ec8c651c760fbc77a8c6709461cc460f8c7100fe021c016862f044e14ec639839f0a6a1384190842c80b3123c636805d17b22d440158087019201642f9869501c23a9c63240e180ba33e439883c517aa12d418240c996a201740708cf90e620322070c48f18da01745ec802b010e31941a383ef1a0503261e28bd5060a135c5a740b38d02016a056c2d71e5a128a052c02d1cc101a66788dd70c69017602e813b014a1e6c069805d18ca31b407b8b51068e01a2052c05d18ca31b409d848f010e17cc34a879b01ee2d441a3842f00ba04ec3cd80d31e8e0352034c0870229017602e83fb01a6447a02ec06918d601746338c6d0dba2d4419d806918d61b745a88927175601240438a390be61a5405283e901a603f2052cc6d0276123c043842880d301746338069014a0ed4070836321d10296636833307220b5c7d28c69014a1a0c064813b091e02dc0948151077102966368333179d01a66338c6d0666) (ReplayFast.packedGroup 6 0x1be2d18ee50986130408684b504c2001c1eb858b00de05e43768a970872012401d8041229a24b430a85bd0a4634ec005c0d502e60a6c0058c2f18322d146198b9d039e0df444241bf946606fc497821f138107fe8c38e4280ab015443740a5814a04ea0f8c17307d62f2a05dc0bb06b9079e22788ac83c3079c0f041e99eee24420f3c1b30e660c9a0f0c1e101f1079607788fc83c30f5c30941498b721e343238f20814b369408040938fd605243f380a50006019429b87e90a1a024a052c0a5037e078436a86a90fbe05243f387eb01561c4408040a583c21b4c35a86cd0d1205243f387eb0fbe162437d80ab0202118425a80c50eea38ec06c87e104de1fa417482f9014a0fc43f1855f21921f3c0328533063a024a032c0651d0d07866d887ea82931fac0f0806902921f7a0f0c5050a221fa43ba81be83b309ac12d8ee483a734d41628fea83a312c41d5819f0a121ca20dfc1d310021fb404981bf0fa20ac473a850d09fe1ffa0dfc069037e03a47a581d31002000c0ca81d083a71fb40df80e91e9606540ec41bf8fda06fc0e9880103b317543ee8069055e1e746d28d49049e18f40f1813d216a1ffc6a88ec283a707640e981bf837e01a20ecc5130125074e03481d1a10e1f720e5c58503d21bf42dc824f032a196462a821c837f067c049cf010f5e06fc3d5822b0f5e024c2db8069037e1eac064863a81273c043d781bf0f561e94296816b012603520e1ce930b7a179a0dfc0ab1e0206fc0e1871d018a055a0e1cf4b0f5e01a40ca84cd0f4106fe3d787a70f5221d403441bb8b22410a0dac3db05cd06a68c18756830f12fc27d41838b2a1d920c0c3290e7105fe23181fd03fe3fd20abcf0102ad05768c08e9282af21ec064815682b70abc28f4157906621ec0ab908710a5055e43d800310863fac31f865f10f6000c430826d058e21820a9c1950579027e0748f0112d6210c4c282930b1a3d2c27f89831cba14340058f831876074c04f8b5e81d326fc495815313e20abc22c87fd0b6626044f880e91f1a04d407284971e49054e51e84370006032484341419486202402e413b828204ec4a7853703461cb40a98157129a3b6c0ae84fe82af04ec4a78935020242d40f185810a5a056c47d81570541056e09d894f0b42070c09d894f0b4224d4296858102a6040485a81e309762474101825b2132055e32c90070b71054e49a81410276253c3968a4300ba021c4a682f10a5a160c09d894f020245241b390b503c624742a886c50b721b8c33e86590d1a0e2415290990ac605141fa4087a16a07ac29b81a3229212ec76d80bd0f2635dc2de808704f104ee0a9813b0a1a20da0a8c6d70cca05420a9cf0112a236c436b8665123a054685b8100828302c409dcf0112a102c609d894f0b1e229c058894d0a0a14bc80385e0816302c471d413b827625340b5813b054e20dc00188a7129a14bc6d886cd0c6642d40f18205123904ee76d80b185d2229c2bf84b5126a3d2c0ca804f804e02c402740a7896a42cc17283750152027405384ea8203050442c81511e0227840a989dd020243c402e410182a2216478089e102a6277476d84b3028204ec1f4865502022ff20a9c13b12c62434289880c82a3216409d890d13be3c040a9413b827605420a7c16f02721b3209dc13b0eea050209dc00313be163c2d486cd0d5e053c02e8157032a271c7a5813a82af000c2d486cd0c7e053c02e8f671219053e4868d5713c2055c0ad89dd029e05be0018db082b705046ab89e100062434878869b13be06542c7857c82af24340a0875902ae277419281d882af355c4f08003121a05244e341419e0227840a090af137a055c4ef850b1486056c02e415782823c044f090af02de01740ab8edb05d20c6c486416f832a3d2c0ab415b8d1e24320a0c157058a055c7a5817f121a3c044f089bd10b2145c0ad816f13be163c2d386cd0c7e09ac12d8157034a069c0a085890eb206020bfcf0113c226f442c815b028205bc4ef88b902fe09444d7417f8a2e163c2d386d30c5a078402b81090fc905be78089e1137a216428b815b0b5a1b3431f890d02ae12cc7a5819502821684135825b0406070a0a0cf0113c226f442c851702b6055c4b185910b4e1b3431f81411e95056e0a88157137a1d6421387e507ae271c7a584ad02b63a4c1fe80f105f605b445c88590a62145c32d415b88da09e408485a513be24340a98858829f1b340a7850082af26f44ee890d10b2271c29682ed0a2a067c26a86b30b0212b4362415393c214344b181b509c20a4c364800b033e071c4ee41519e0227820a7c19f10b105060ca8feb121904ee0dd89dc82570a4c0054129964a0cc4590408d94e2067c4494077833e1eba034cf01011a1f0c3e087cd00ee1f2405587c700d21efc1db879f19ce1b5435486fe811b1f04034808d0f8e02ac2ec846f0f9201dc2fc87cc811b04a404687bf0b1a34cc81a412980d21efc046807708421f2405587c680d33c043e680770f9202ac03480c5055901a678087cd00ee1f2403487c3018b0bf471d40699e021f3403b87c901561f1c22f85890df239fc36686cb0d1219243de8069096a38ec05287cb01b20ba417c87c507e243242b187b91a621e7a050c5af018a16d203bc7bd00ee028428280690f9502e617e846f0e12011c05c411589e616e207ec3d905b1)))) (q (q (ReplayFast.packedGroup 6 0xe6c1cc80c305ba148403f838d010207ec28e84a3001e0d4c0258bd51a3e0d7c056400f810207ec0fb9017012603fc069800e81272c1c0a28c0b0126049461240c399a6323c0618bc103ee148464140c383e6348c021852118b607d464140bb87320e6c1c98cd50812336c2088cb118962ca4058851d0af502c614080dd1c2102662a383930732336c03f8241071a0dac6254093a17e0a04771406d80da030c61d406d80da048c61d40918b3e3be2042c3eb00060a4203bc473107901d63fb809300ea41fc4038069010a207429680770df9021603a8813026a0b146dd806880eb024c3d7880700d20abc12f87fb0f6e0a6c042852d103a02ac03a80f903e101d61578074810b01a4157825f0ff61edc0488465010a162c408409180d2161408a408588c2206400383e480eb001401482bb053205cc61640738b0638ba038c93b010a22b2013c09100e21b340b780730e02009c15880711d42009a039c0710d9a031a038c073013218cc30c809100e201d438980b101561cbc29780c9040d02c60488e6b016101ce04c80730c321cac04885a5005102663298f5300e618fc3a880990e2e02ec7f580050e7502ee3298f53032a3d2c05d819f0e050266329863300e201d444d80cd058a02ea039c0990ca6009c03980750eee1c7a04cc0990ca61c9c7a98754819b01c403a8f2e818f02440b7809106fe13fc38540998c3201cc04c40bb8e5e3d4c3ad40278122009c3b880ab0ee605ac00188030ecd009e3b384690122009c38d80bb0ed6105c7e187228177024406a819501761b3439180c70842002c3b140c781223c2c0634027812203540ca87670afe01d401340bb8ca602ea063c5ad00061cfa05fc5810f09024604885d50d7e024605f878f1cd6185c6c780910ec102fe39a80ab0f2e01cc03a87610ef611a40e640bb8e923d4c391409980e22a02048cf530e6901e62d2801c808b13140d54041819205ac00190810a5e401c3c3402981560072012d17502da0244012401d800a00747078005052600740058005159a00a480c879b008203a4244807902d614b43b4404180164064617879b00820e841e680c7168a0d2461d4041808a30d2014c041173a00740058005186600a461a837b00f201160228c31066630da022cc35008a30bc1a08c3a808b0b547ba4029808200740058005000e07cc0148c310b9a389c0668d6f018e309c1128c2d168a08b4023867f185e065c61d4029986601045ce801d0016001400381f3017601140148099168902ee0038216808b416430582c1185a011404cc11f1fa50116188858b168a01141fd8c2f0e860df403cc0e902d62892022c549184e30ec116833d03be449a00ec00b1cd244ac398800500823a5402280990286044400e817500f23e5405f843702ea027409382a321b20e9c29240799b1605d416a83090096035406b401d800a0a4c734800b22560f5c00280411d2a02640888e21003a02fc30184851a120dac05d8079086502fe0058e6922561cc40a1818e8133041c85f81590532063a022c1670e623a5424683af000a362c6cd8d25001639a485283d707fe2e9c0228309009600fc06a81f9086d011616d8524808300140228e47013235ec02280bf1eae3804005800500823dd403cc2d50c4610da020c005008a02fc70080f11c8e3d5c02080790016001c1eb858b0f36405c69280f308260644134802481e7104419540bf800a048414c40459c0201e400580051cd244ac7108927008a009416a86c1086d02ee00380171ede086a037c36f122500ae6e882248017001c10b806f00ce001414c800b05fa00ac0b985ff0c1100ae03780bb00ce001414c8173057600aa05dc00502d501be03380050b36237a005ce6900ce002c0238d268017390c2de8067000a3ad40028067064639a407980bf0c2a33843cd90170366002c1ba806f062d002e05f80d50176002c06686e081e7001c734800500ce089472380991af502ee14982a909022214045898e80df02746fb406787ae01bc80b8e690cea001400380670eea031478087410296086c18f81b5017607243388293035e059406a802c817701bc734901700ce031400387410296086c1f0831f01e6148411081c51eae02ea079c06f0bc6390a033c02300cd01be002803105ee01bc236806707ae19d432740678986019a037c2f705fa001c2c58e930e82052c54e81ed034604342298487044238041b0840b0855019e0f6810c800b04240378267000a03d400280490b4607fc002804701aa012402080f3125a00ec14d8173183230bc5ce8b4503ba30ea002c731000a01bc0338577094639a417f91490ebd00160338005009639a2002c067000a0114734410d8a4e06e4295400580ce01bc06a80050386001c11182251cd2042400883d705fe00fc0df8ed1021e0a046fe8622800b01bc033801104ce09942bb85a3000e11b41e1810f07aa0dc480280050ce20892033c06f04ca099c003810d0dda00940bc82d5038604242bb8ba90a4a057474a80d506e605cc03381be83870a040e14067839e019c10a41cf8a8e192a033ceef0f62019a0bcc06f04ca001c08686ed0c0904360378577230604320aec2f71cd10436037826504ce04342b281ae821b01bc132860480df01bc77284c1096a130c13085a3000e39a4086810f1f121bb40128045044a05e46c0815d2199) (q (ReplayFast.packedGroup 6 0xca402980e10e962974009860d0a31014e089817d0b1a109c0648fb68093157452d4041a24600fe780803f12362834508887501ae014c507803d00820122029c91b10ea035c0628f4b0012065421084cd1359012600288c2807f00fc537813b00920174004858d00a63d2c0ca806302de16a44cc850b20ca29b4299808080c700fc0a8405d818a014e01e815102dd012602e9129083600243ba8a6d009229ac09c844480933d2c0ca8ffd009500fe01f89db007e0124029803d13b221d402089cd000a22da029c049007e12d443a89cd018a3d2c0048195084212f478586cd12c218fc0ec4049921600fe024894b007e0db40c1800311f101261f990e100920234157845900ea04240c1899e80933d2c01fc24b007b00ac0b5899a805f02ac4ec402b84e605ac06a8195004e247c7f5863d1362192415b81ba804f009c8b48d390562164432e90570cc21b3c672865f04e605ac2d2857f00560a242028a5514ea0c8431284f711d2019c40d402b84e613fa013c59122d20ac469c86610cba193409e85cf09ce09d200dc5851079003e017800f0b86009c01f8589035600f472d801b1b3200aa01fc049053a2cb4024803f004e003c00d85870b16014c5848af103b6223c41e80eb00ea04bc56c4053853a01262c5805301f2006c2e18049044a00fc2c48587015901260298df5001d00fe013800f007e04bc2c3829a807f08c4013800f0b82170c2dd803f001201240968abb08360c3c2c4858b0a22142c29b8a648093003c03580d4807f00fc01385c10b8616ec0248abb00a60c3c0b3800f0b0e03ec00186ad00c60c32029c027024e003a01fc00f0ace15ac01f8d7502510126007858b025a03e201fc0490b16003c2c485670ad600240638053010a2c7c01f830b082502162c580c716523d8c1a0814080a7162c00480c7004e003c37b81270b12161c2c58b2d010a2aea024c5c10b7612a2013c027001e047c1064027801e162c10680d31de5003e013800f003617042dd856b0aa615341e4804916de122c0de40498036009c70185bb0a9a0ecc007402f803616ec2a64027805e009c029402f805e0024029812906a20122029c02f0252051414e8a7f02422a1a017ca8f0b12162c0178305163d00be1968008804f00242c4858b060a014a007c105001e0024013814301d1009e548800f8ace15ac209801b0b7604a42a683c50792032c013800f221a2b6a013c2830062384a007c12901960f241e2800f221a2b42007c129020a032c1e483c500360ca40aa811d005e04945848b2d016a077c1169127001e009a092c129078a0f240658125221a2b72092c105003616ec094854d078a0f2419480cb024a44345654125805e055405a81df045a396401385f50d6e14dc0a5829d0249052e2c485870b160a3423c87950a3504761a9910d15a5032e5678129020a2c54065800906760d440248b0e8197056406583c502ee0474106414580362a142e185870b160a7453f80d320ba3abc53e8225150607f412a8181078a0022092c121024a2ab2094c01b0bc902be0f28994809317042e185bb0012050c0578049053a0c3a057c5890b160d4c185405380a602bc094414386a20d1c59040e9865a2c7a057c0af1e562a2a057c32f067a2a2200dc0af00360d942c382930b1206ac572819b016e0b0c1588b0a815f159c2b68587015e08fc11e90cc815f006c69e81090b0e4212056c1d7155d027e31f825b20650026780800881130b146d24009811203a4004816b011200242bf816f0d9e027c2ef80e90a5a1b5c4f484f3136d027e249824909290226004857f011205bc36b86cf0cca027c0558157091202bc6e289e8813f0024044816f0dae199404f8915216e241204fc0090112000c04f8f4b032a02b204fc009011205bc366863f096a45d42c4901509b60654135825b09c502262628009013e3d2c0ca8089028609740e98feb0cc218f432386490dae134c6d681568287131404f81831209022648a8009098a027c2c881d30de2134c5df8064809b119c0264009925e270412f81431e9627d404480088287289423489c101d202fc27989f48283050409d4123832a0292063c41b018d0446073813a80c7018c14b410d81562264427883d1f1a05c4072807708ea1cc4449410b8a1a145c46840ff8f12014207ac2af000e072a079c84f107a419443740dd89ca08ea03fc1a100fd035e7808a0b01ae2824432837f0d9a18fc4d580f3032a3d2c06e8a0681e7369448c40dd833e246206bc5991232282c06b80ab140e219454989aa81af16644d5891914861db4505847d140e3c540ca80870bba1bf2066ce41215102ce05989c2818f108402e40c3834e3d2a05dc58b031206c40d68400804f009c6ed40b1804e18da056c8a5210e22ca04cc06d1699024e17582ed05dd02062cf81d480ff14bc267407d83560352025c0ef1f15004e075810a801f0e4c1cf800f19be003c1cf8cb900263132007c0bb01320e6400781f3195e14845d7915118ad003e05d809907320e340078c910096321403e824700fe032c624407f8c5e3122025c1f303ee07d45e1915118b9003e0078c290027032c6f0400f87360e64061800f0a3a07cc29084a300fe07d4009804b174a032c705404b824a2e92009c1f31a4645440098af10096306a03fcb07175a348c0098c25009702c47718e10801f) (ReplayFast.packedGroup 6 0x16940f4812a80a3011401588fc809f01f47a584b5009e0364044404f80a2014c01380450afe14344a988ab1e9612d471d8195009e24e2028c07d22ea03540538ced1cc60144062900508fe0062028c0d522ea029c859802700b2066425a805b00a20194155853300da18f409e83be80db3fac6d280f680b705bc036809f0d99016602980270156016c001850d0216031402c405b81aa33b402d80931c6238ea049c4b509b20c04044d0a71b9e014488382ab0fb5016e0ca8db10d9a18fc135825b096a0314772801880b322c446388e511b60ac47be405389fe014c12d816f0dae1994366863f00b20354022819504d6067448f405380b612ec03680130b42014c1e7816f0d9604f436686990c7e035411c812280b712ec03685a100a6107c06a8ebd229217647e682e280b312ec78a90b501b2373c01ecedb22923c5485a81850a6e07ac10580bd0a9e33e401e8050804f009c022805910b600ac425816f0d9a18fc6d380e702121eaa013c059012600640b786cd0c7e009c04486d50d52002402d903510a9024e02d8059018a024c7a581950999024e02c802710ea215a02dc027084200240628027082e016424785a510ae016c001809503a60adc33082c701ad016e162908680b320bc02d8059004e20c40628009084227ea02dc045107101664178027106a105c73f86d70cca42dc418402780b2009c0b786cd0c7e016c09d80890201016e0558059808a20e4013816f0d9a18fc06a81951b4a216a013c02700b202ac4344059804e02ac7a5813b109206541bc8064809f0ba40274027808a21ac013884a808b05ac022816b00b205bc36680d5032a18fc05c800302de1b342bf852d22d602da02cc16f0d9a03540ca80030d5e016405680a50bb21b2c09e8653029e241c0ad805b09a20f1404940a58272245a02cc00302de1b3435780d5032a1a2431f8059015a029405a8916814b03540ca800302de1b343578059015a05bc36b86650d9a18fc0528417104e05bc366863f0006369405940598b4a05bc36680d5032a0164257816f0d9a18fc05cc9311b4a270a022c0050089016e0b786d70cca370c801805a808b011406a40b78d4a1aea05ac13108ce1fc2056c52d0fe5028621280d480e728644aa89e500e60e94009408d814208047fa40738c0227941ef80ad11d601cc53b90d502662554046880b1e8a299a039d0b700e6295a056c9e512aa4184077801d14cd02862db8193029a186c30e8d350cc609c40bf82ca81330b1c5b890bd0cb90236077880a80e7197409e865f0ca6199450c82af091e14c423080730d76299c2aa85570ba243442388507051d003e0078656810b003c4334081801e0f9203cc00f213d01b60078ee280d7003c8644067801e0622029c00f0af5012633b9047016d01060078575078100fe00781030822355200cc067007e3d2c25a8e3b01b2373c11b90a700a202ac6b78019019900fe03385a5052612d471d8f4b09fe16340e3875f0576019402885331c56082c020803f00920262020c00900a60102033c16b00b9018e2ec847680bb0174015897480bb00ac031805d001222bc00788fd12ca14f421089a108de156413e406380f20176004802b11fa1c544ca40538012108402985a5052601b2029c5a50012145c001850b09fe225c025c0ab051101267a5819500120124285850f107a21bc870885e80933d2c0ca80090552000c28b884d1e1620ea020c6b90c420ce41a88b58807f2104675805e803312d400c852500a23d2c25a80190a4e0614122803da2ea12d406c820f0b7a05a200cc0190b7a0f7c12640199c7600642de84b501b23d2c8ba80511c5606141078d7701b6114200cc00f00323d2c80a90a701fa06242de80fe803303f400c85bd096a036471d8ba902c5006607e85bd0032112c226860700a20584032401981fa38ec69780190b7a003c25a80510f120f8c15d40198b7a0064228402f88460022009c03f015600bc0098f0114e1004e01f8041007a004c01785810092252c81688f905621a9c5b84049805e01247808892809300f4017819f0092012c15484b10a120b7c255404b807e012c3d1800880970124017803d0a2a0b7c2ed40498b02010401e8013007e40b42cc8049133a14fc7ec4049807e004c816803d03a214242cb85da808300bc7808a10807b00bc780806314e214b45274013805e004c01f912300e900be01e804902de00bc3149179007a2174031803d0006010401780d5032a012c52d852d148101260018041005e035c064804a807b00fc055803c808300fc02e8066805f00fc017816b02de000c36680d5032a010435389330a5a1a4a020c63f0d5e140413580e50ac2098c13b402f807e019c01f80ab007a05bc366863f007e03540ca8da5005d004e01f8113002600240208053009203540ca80b9007a25247fb816e809301ac029803f00920102035c053007e019e055894880a7014c020805d82d6000c2c686a7078e24ca029c04102d605bc366863f01ce03241384041807e010408980a08083252c50880e7019d004e01f8041002600a4020805300c629c402e80e711c2068413886450c3a0b7c7f48a4e80c702ac01f405380ba039c029405d802601740728e95007d0176020805c80270104089817d002601764a580538b1a109c6a286d50c22045a024c0ab0091004e089817d0082))) (q (ReplayFast.packedGroup 6 0x3c00885c50206041c00a83d3004a42ca00ad0df09ae0c0c04e8d1d030a06a2008cf1509b61a2c25c81031f2a3474083806e801f0a6400a400b80123c0400283d70016004400780ab07fa1b6c00ac173187630dc00d80990029003e008800b1c860bec07880091e020014149800f014602a404e816d1ada09646028b4d0165003e0028f01052602ac008800b1c860bec023800907ae383c08f8017079a00a401f8a97001e007a014c0fb1875007e0048f01000a0f5c7cd80c91cba039401b4017800a3c0414980110016390c17d804707ae025c04d8d6f007e35b4048802c802b0a640b98c3480230044002803101a6150a008ce430017002400283fb00161374060856f097212cc0188a9703c1002e06983fb000a011c26c80311cf9002606287751e020324002800b001a01cc0638019001200d426380488013031c03984b1001a00ac28484aa800b3c040148005002a004400b8303125a086c03a801f0076011c0b9802f00120a6c05e8057168900be0148005003e011c34d400982e60c0c76d829b185e30d45a280d1001230c200fc00500520c0c734400584ae3a5408480750086001400c8173011e011402580cd003e0444298802f00be3aaa025c10904ae3a5413d404582e601d40a3801f01c60442021c1090052046474b4029823616f435f80050b460f5c05d811b0052004c087806c805300140148c3f1a2a39a2014c005018e046c002800d00e6004c22a8029008219dc263803480533ec40148059008a08240534029801a04d45cc86fd00e1009e077804e803f039c04a401b85d2006c025802905fe0bdc1a980270dba007a01ac5810291007e07d801f030e0f74042401f8526007c0d78b4f031642d200fc18d01f6007c24c402780e6010c1e28067076a01540134029809601cc03e8061076a0ba4014803480c301cc0218027076a0ba402a80668097006c0e084fe80373c04064804b0036018417e80730a12019a030c01b1e020324025808900cd006e78080c9003601840448026806b010c01a8efd0055018617e801b1e0203240398509004d017e2c280711529006e78080c90b26012c68083b505d20184144808900864164305801b1daa00d480a860f0186017c15f80dc80c33c04064804b076a0ba417e80730a12010c02ac52d08c201842c080551daa0ad4159838b095e1904041865f08f202c4165404b878a3c04025407f812a01fc04f40b39e02033a01ec0b300d6010400c80ab00e6400401e40b380d6010409d8003015b45bc01ec65f00790026198800881330d2c004405780ae0022044c50f001101f628a800880f71054004406f88621232036c431027d004e236801280d701f400c8081000601ac7d8811480d70254035806d08ca3dc403e80030d76197c85b808080d701bc03e80ad010212d41b981831ef201ac03d406f812a004c22d807d000602ac040813b055e11d404c4003800601042988094807b37140154003810202542968073096a00f406c80c90b2612d4056807d00de45c40c18533000601ea037c01300de01f4040808909e61a7a044c07d01020abc04481e3216a03242c980b30a6641ea059d1070a5201cc1b3852f1cce3d64020806d005204ea044c07d055e16dc15286590dea02cc04485d108ea04ec0558073017e0252044c5b70ab6172404440b3855e16dc7b28ec30ab60324076843e811310ec34f869d0cb21bcc5514063812a022400c808d0125006605b80b308aa02e415c892d09060064221806281d30bb400440e584a60022067c0cf004d038e1db800881c305ec04940db8a5a01ca000c00122c901ce00080728037000400d40d5800203ca067c0010219017e000805e80e3000403840cd8002079a03bc00100ed01d6000807480ab000402a406f800201ba016c0010059032e00081ee8193000415440c78002075a061c0010d2d02f600090968173000416f40b78002038a006c001001902d6000905a8167000480740af80021df2056c0010e6d029e00089b4814b000450a40a18002291a04fc00111a90256000893a8127000450040898002294a040c001124501f6000891280f70004480406d80022512034c00112f1019e000889880c30004387405d8002237202dc0011191016600089ca80a7000445e4051800225a2027c00113a90116000885e808700044424041800222b201ac001105500ae000883c804f000443740238002213a010c001111d0066011802100f5000e858806a8003000c0008018800700ac001804e800300ac02780d5034a065406191750002009c06281b7006a01041bf4035805645d402780d5034a12d406181b700a604dc01385a50c0e0a4c15d8569006a057a020c6cd0c7e181c036402b8002014c01380450082010c01589a50a1a357c4b24043808a013c020805d001600ac0574041809e0004022816f000a1b3431f80d5032a09c40848ee88003013c022805102de1b3436a86890d52010406a8005000e168c4a080a100b20f7c0408067027606bc20b80430212250449b80691dd23cc41fb838100010166027805100820114002894100a6254c2c780130b5604240344041809e0144001cf4b1c76405406191750006181c0028041006644647118ed104260182028c05100a61a1c013805900b60194490853322e1016e1bf85e90dae199485b88f080b3014c06a8e5d004e) (q (ReplayFast.packedGroup 4 0x6408a4001800e3dc401e800100060132000c001000f020406b8f71000600642dc864721d6029a000cf7100060064003800900020034005800f0119003605680408013002400380ab00e60bc404a80ab018e006407780030ced000609d80190006000476f81008013001c00c8f7100ba000c35d865f1b8a0082003cf7100d6006400185df0b7234d4004802704e2001c0a9400980d6006407a800380220024298800b00050026008800d0156027c001800900c5004600a801300b2013c29680730006004405584b51e96014471d8101032a0ba418d807b00f200ca00ac0af22ea036a009c013002a3d2c00b40158026005400bc0730a5a028400182af01c1005600984b5010e38ec09b8003002200546978607007202d415d829302be008a00ace3b034a12d40ca91190a56078c6a440138126035c2968073000602ac0088f4b1c760294034819505d20c6c06f807a802309cc8ba80871e9601940e380c9032a0a4c299808b01a9003e013830700ed002e029805b01964182004c0ef01410016780800b0012003c00283b0801f3c04005807300120064009800f01d201fa007c01300223c0400580730032003c68d40139e02002c00e40119e02002c063400f80163c0400e800c8017002c734800900163a5486f83031d2616f400980051e02) (ReplayFast.packedGroup 0 0x7808005000e3dc40018001009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23253 : (runProg 6 (evenMask 217) (s23253,get4 s23253 0) p23253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h102 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23253 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1092,(R (R Z5606 u96 96) u102 102),Z1092,Z1092⟩,⟨(R Z2186 u108 108),(R Z7302 u16 16),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3382⟩,⟨⟨Z247,(R (R Z5142 u84 84) u102 102),Z247,Z247⟩,⟨(R u75 Z1370 75),(R Z5970 u16 16),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R Z2423 u43 43),(R Z7656 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3689⟩,⟨⟨(R u75 Z522 75),(R Z5325 u90 90),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1754,(R Z6442 u116 116),Z1754,Z1754⟩,(R Z2664 u116 116),(R Z4131 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5448,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z6889,Z1937,Z1937⟩,(R u62 (R u57 Z2970 57) 62),Z4571⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5058 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u118 118),(R Z5656 u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2259,(R (R Z7421 u16 16) u116 116),Z2259,Z2259⟩,Z3491⟩,⟨⟨(R u71 Z325 71),(R Z5193 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6070,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2495,(R Z7743 u28 28),Z2495,Z2495⟩,Z3754⟩,⟨⟨(R u75 Z575 75),(R (R Z5347 u90 90) u96 96),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1797,(R Z6622 u116 116),Z1797,Z1797⟩,(R u117 Z2761 117),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z882,Z5488,Z882,Z882⟩,⟨(R u71 Z2007 71),(R Z6939 u16 16),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3059 121),(R (R Z4754 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5089 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R Z5709 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2323,(R (R Z7457 u16 16) u108 108),Z2323,Z2323⟩,Z3566⟩,⟨⟨(R u71 Z364 71),(R Z5237 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6166,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7780 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3825⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5376 u90 90),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1830,(R Z6780 u16 16),Z1830,Z1830⟩,(R u117 Z2863 117),(R Z4320 u96 96)⟩,⟨⟨Z961,(R Z5530 u93 93),Z961,Z961⟩,⟨(R u120 Z2062 120),(R Z7018 u108 108),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u126 Z3205 126),(R (R Z4788 u90 90) u102 102)⟩⟩,⟨⟨⟨Z166,(R (R Z5115 u84 84) u96 96),Z166,Z166⟩,⟨(R u57 Z1244 57),Z5769,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2362 62),(R Z7578 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3616⟩,⟨⟨(R u65 Z430 65),Z5290,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),Z6350,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2613,Z3875⟩,⟨⟨(R u71 Z745 71),(R Z5423 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6849,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z2946 57),(R Z4415 u93 93)⟩,⟨⟨(R Z996 u28 28),(R Z5570 u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7124 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3322,(R Z4816 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1102 u30 30),(R Z5612 u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z7334,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,Z3388⟩,⟨⟨(R Z294 u78 78),(R Z5150 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u75 Z1381 75),Z5998,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 Z2438 107),(R Z7690 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3708⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R (R Z5330 u90 90) u93 93),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R Z1761 u102 102),(R Z6518 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2670,(R Z4168 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5456 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1949,Z6893,Z1949,Z1949⟩,(R u126 (R u121 Z2996 121) 126),Z4644⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5067 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z5666,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2264 u43 43),(R (R Z7440 u16 16) u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3505⟩,⟨⟨(R u71 Z332 71),(R Z5202 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z6094 u116 116),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R Z2503 u108 108),(R (R Z7752 u28 28) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3762⟩,⟨⟨Z583,(R Z5356 u90 90),Z583,Z583⟩,⟨Z1818,(R Z6674 u108 108),Z1818,Z1818⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4276 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5510 u93 93) u96 96) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z6955 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3093 u28 28) u64 64),(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5095 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R Z5725 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R (R Z7475 u16 16) u108 108),Z2336,Z2336⟩,Z3572⟩,⟨⟨(R u71 Z368 71),(R Z5245 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6294 u16 16),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2576,(R Z7799 u108 108),Z2576,Z2576⟩,Z3854⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5391 u90 90),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1834,(R Z6788 u16 16),Z1834,Z1834⟩,(R u120 Z2924 120),(R (R Z4371 u93 93) u96 96)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5536 u93 93) u102 102),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u120 Z2075 120),(R Z7064 u108 108),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u63 Z3228 63),(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5120 u84 84) u96 96),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5781,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7591 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3632⟩,⟨⟨(R u14 Z453 14),Z5298,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,Z2623,Z3879⟩,⟨⟨(R u71 Z751 71),(R Z5429 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,(R Z6859 u108 108),Z1893,Z1893⟩,(R u121 Z2951 121),(R Z4429 u96 96)⟩,⟨⟨(R Z1049 u53 53),(R (R Z5587 u96 96) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2136,(R Z7132 u28 28),Z2136,Z2136⟩,Z3339,(R Z4821 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5630 u96 96),Z1108,Z1108⟩,⟨(R u107 (R u75 Z2235 75) 107),(R (R Z7358 u28 28) u108 108),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3437⟩,⟨⟨(R u7 Z304 7),(R Z5165 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6022 u116 116),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2459,(R Z7719 u108 108),Z2459,Z2459⟩,Z3725⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z5335 u90 90) u93 93),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1765,(R Z6546 u28 28),Z1765,Z1765⟩,Z2680,(R Z4184 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5465,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),(R Z6897 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3022 57),Z4668⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),Z5681,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R (R Z7446 u16 16) u28 28),Z2295,Z2295⟩,Z3521⟩,⟨⟨(R u7 Z337 7),Z5217,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u63 Z1560 63),(R Z6130 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),(R (R Z7759 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R Z598 u108 108),(R (R Z5363 u90 90) u102 102),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,(R u62 Z2792 62),(R Z4295 u90 90)⟩,⟨⟨(R Z915 u90 90),(R (R Z5515 u93 93) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2022 71),(R Z6992 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u108 108),Z4772⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1193,(R Z5732 u102 102),Z1193,Z1193⟩,⟨(R Z2346 u125 125),(R Z7508 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589⟩,⟨⟨(R u1 Z392 1),Z5253,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),(R Z6314 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2584,(R (R Z7813 u108 108) u116 116),Z2584,Z2584⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R Z5401 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1838,(R Z6808 u28 28),Z1838,Z1838⟩,(R u120 (R Z2928 u118 118) 120),(R (R Z4379 u93 93) u102 102)⟩,⟨⟨Z974,(R Z5545 u93 93),Z974,Z974⟩,⟨(R u57 Z2089 57),(R Z7077 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4801⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5127 u84 84) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5826,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,(R (R Z7595 u28 28) u116 116),Z2401,Z2401⟩,Z3645⟩,⟨⟨Z470,(R (R Z5314 u90 90) u96 96),Z470,Z470⟩,⟨Z1729,(R Z6386 u108 108),Z1729,Z1729⟩,Z2655,Z3883⟩,⟨⟨(R Z806 u78 78),(R Z5435 u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u117 Z1911 117),(R Z6867 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2956 121),(R Z4443 u96 96)⟩,⟨⟨(R Z1070 u93 93),(R Z5592 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2157,(R Z7141 u108 108),Z2157,Z2157⟩,Z3353,(R Z4828 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4887,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,(R Z5641 u96 96),Z1116,Z1116⟩,⟨Z2255,(R (R Z7401 u16 16) u28 28),Z2255,Z2255⟩,Z3452⟩,⟨⟨(R u71 Z320 71),(R Z5176 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6046,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7738 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3735⟩,⟨⟨(R (R (R Z571 u11 11) u16 16) u28 28),(R (R Z5342 u90 90) u96 96),(R (R (R Z571 u11 11) u16 16) u28 28),(R (R (R Z571 u11 11) u16 16) u28 28)⟩,⟨(R Z1790 u43 43),(R Z6586 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z2689 u56 56),(R Z4200 u93 93)⟩,⟨⟨Z875,Z5481,Z875,Z875⟩,⟨(R u7 Z1992 7),Z6918,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121),Z4688⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5082 u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1149 7),Z5691,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2316 u61 61),(R (R Z7450 u16 16) u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3546⟩,⟨⟨(R u7 Z344 7),(R Z5228 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1600 u93 93) u96 96),Z6150,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u121 Z2542 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3800⟩,⟨⟨Z638,(R (R Z5368 u90 90) u102 102),Z638,Z638⟩,⟨Z1826,(R Z6738 u28 28),Z1826,Z1826⟩,(R u120 (R u117 Z2854 117) 120),(R Z4313 u93 93)⟩,⟨⟨Z940,(R Z5522 u93 93),Z940,Z940⟩,⟨Z2052,(R Z6996 u28 28),Z2052,Z2052⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4784 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z5108 u84 84) u93 93),Z162,Z162⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5745 u102 102),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 Z2354 62),(R (R Z7529 u28 28) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3596⟩,⟨⟨(R u65 Z422 65),Z5271,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1694 65),(R (R Z6334 u16 16) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7828 u108 108) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3866⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5418 u93 93) u96 96),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1857,(R Z6841 u28 28),Z1857,Z1857⟩,(R u57 Z2939 57),(R Z4396 u93 93)⟩,⟨⟨Z982,(R Z5560 u93 93),Z982,Z982⟩,⟨(R u121 Z2115 121),(R Z7097 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u120 Z3304 120) 126),Z4811⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5133 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5845,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u63 Z2409 63),(R Z7639 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3661⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5319 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1741,(R Z6409 u28 28),Z1741,Z1741⟩,(R Z2660 u116 116),(R Z3988 u90 90)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5441 u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1927,Z6885,Z1927,Z1927⟩,(R u121 Z2963 121),(R Z4535 u102 102)⟩,⟨⟨Z1080,(R (R Z5600 u96 96) u102 102),Z1080,Z1080⟩,⟨Z2171,(R Z7163 u108 108),Z2171,Z2171⟩,Z3372,Z4839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4851 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,(R Z5609 u96 96),Z1095,Z1095⟩,⟨Z2187,(R (R Z7303 u16 16) u108 108),Z2187,Z2187⟩,Z3384⟩,⟨⟨(R u14 Z262 14),(R (R Z5143 u84 84) u102 102),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u75 Z1373 75),Z5974,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u107 Z2428 107),(R Z7669 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3691⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R (R (R Z5327 u90 90) u93 93) u96 96),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1758,Z6446,Z1758,Z1758⟩,Z2665,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u65 Z840 65),Z5449,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1939,Z6890,Z1939,Z1939⟩,(R u62 (R u57 Z2971 57) 62),Z4584⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5060 u84 84) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u118 118),(R Z5657 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2260,(R (R Z7424 u16 16) u28 28),Z2260,Z2260⟩,Z3498⟩,⟨⟨(R u71 Z326 71),(R (R Z5195 u90 90) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6074,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2500,(R (R Z7744 u28 28) u108 108),Z2500,Z2500⟩,Z3756⟩,⟨⟨(R u75 Z577 75),(R (R Z5350 u90 90) u96 96),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u107 Z1799 107),(R Z6638 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2764 117),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨Z887,Z5492,Z887,Z887⟩,⟨(R u71 Z2010 71),(R Z6941 u16 16),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5090 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z5710 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2325,(R (R Z7464 u16 16) u108 108),Z2325,Z2325⟩,Z3568⟩,⟨⟨(R u71 Z365 71),(R Z5239 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6234 u16 16),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7783 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3830⟩,⟨⟨(R Z651 u93 93),(R Z5377 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1831,(R Z6782 u16 16),Z1831,Z1831⟩,(R u117 Z2864 117),Z4340⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5532 u93 93) u102 102),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u120 Z2064 120),(R Z7023 u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 Z3206 126),(R Z4789 u90 90)⟩⟩,⟨⟨⟨Z185,(R (R (R Z5116 u84 84) u96 96) u102 102),Z185,Z185⟩,⟨(R u57 Z1248 57),Z5772,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7588 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3618⟩,⟨⟨(R u65 Z431 65),Z5292,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),Z6354,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2617,Z3876⟩,⟨⟨(R u71 Z746 71),(R Z5424 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6851,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z2947 57),(R Z4423 u96 96)⟩,⟨⟨Z1023,(R Z5572 u93 93),Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7128 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3326,(R Z4818 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R Z5615 u96 96),Z1103,Z1103⟩,⟨(R u107 Z2232 107),(R Z7339 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3390⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5151 u84 84),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u75 Z1384 75),Z6002,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u107 Z2440 107),(R (R Z7693 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3710⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z5332 u90 90) u93 93),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1762,(R Z6534 u28 28),Z1762,Z1762⟩,Z2674,(R Z4171 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5458 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1950,Z6894,Z1950,Z1950⟩,(R u126 (R u121 Z2997 121) 126),Z4652⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5071 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),Z5667,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2265 u43 43),(R (R Z7442 u16 16) u116 116),(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3506⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5203 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,⟨(R Z2505 u108 108),(R Z7753 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3763⟩,⟨⟨Z584,(R Z5357 u90 90),Z584,Z584⟩,⟨Z1819,(R Z6682 u116 116),Z1819,Z1819⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4287 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5511 u93 93) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z6961 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3094 u28 28) u64 64),(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5096 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R Z5726 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u125 125),(R (R Z7479 u16 16) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3574⟩,⟨⟨(R u71 Z369 71),(R Z5247 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6306 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2579,(R Z7801 u116 116),Z2579,Z2579⟩,Z3858⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5395 u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1835,(R (R Z6789 u16 16) u108 108),Z1835,Z1835⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R Z969 u67 67),(R (R Z5540 u93 93) u102 102),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u120 Z2076 120),(R (R Z7072 u16 16) u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u63 Z3231 63),(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5121 u84 84) u96 96),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5817,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),(R Z7592 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3633⟩,⟨⟨Z456,Z5301,Z456,Z456⟩,⟨Z1723,Z6374,Z1723,Z1723⟩,Z2632,Z3880⟩,⟨⟨Z791,(R Z5431 u96 96),Z791,Z791⟩,⟨(R Z1894 u53 53),(R Z6861 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2952 121),(R Z4431 u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z5588 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2140,(R (R Z7133 u28 28) u108 108),Z2140,Z2140⟩,Z3341,(R Z4824 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,(R Z5632 u96 96),Z1110,Z1110⟩,⟨(R (R u107 Z2236 107) u108 108),Z7362,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3443⟩,⟨⟨(R u7 Z306 7),(R Z5170 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z6030,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7734 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3726⟩,⟨⟨Z546,(R (R Z5338 u90 90) u93 93),Z546,Z546⟩,⟨(R Z1787 u43 43),(R Z6550 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2681,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z856 65),Z5466,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z6898,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 (R u57 Z3029 57) 63),Z4675⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5076 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),Z5685,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2304,(R (R Z7447 u16 16) u28 28),Z2304,Z2304⟩,Z3528⟩,⟨⟨(R u7 Z338 7),(R Z5223 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u63 Z1562 63),Z6134,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨Z599,(R (R Z5365 u90 90) u102 102),Z599,Z599⟩,⟨Z1823,(R Z6716 u16 16),Z1823,Z1823⟩,Z2825,(R Z4305 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5516 u93 93) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z6993 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3121 u108 108) u116 116),Z4774⟩⟩,⟨⟨⟨Z141,(R (R Z5103 u84 84) u93 93),Z141,Z141⟩,⟨(R Z1205 u56 56),(R Z5736 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2347 u125 125),(R Z7512 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3591⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5258 u102 102),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u1 Z1672 1),(R Z6318 u16 16),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,(R Z7819 u108 108),Z2585,Z2585⟩,Z3862⟩,⟨⟨(R u7 Z720 7),(R Z5403 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1845,(R Z6829 u28 28),Z1845,Z1845⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z4380 u93 93) u102 102)⟩,⟨⟨Z976,(R Z5546 u93 93),Z976,Z976⟩,⟨(R u57 Z2100 57),(R (R Z7078 u16 16) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4803⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5128 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z5830,Z1341,Z1341⟩,⟨Z2403,(R Z7596 u28 28),Z2403,Z2403⟩,Z3647⟩,⟨⟨Z481,(R Z5315 u90 90),Z481,Z481⟩,⟨Z1734,Z6390,Z1734,Z1734⟩,Z2657,Z3885⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5436 u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u117 Z1914 117),(R Z6874 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2957 121),(R Z4447 u96 96)⟩,⟨⟨Z1076,(R Z5593 u96 96),Z1076,Z1076⟩,⟨Z2159,(R Z7148 u108 108),Z2159,Z2159⟩,Z3355,(R Z4830 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4889,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z5645 u96 96),Z1119,Z1119⟩,⟨Z2256,(R (R Z7407 u16 16) u108 108),Z2256,Z2256⟩,Z3454⟩,⟨⟨(R u71 Z321 71),(R Z5178 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6050,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2482,(R (R Z7739 u28 28) u116 116),Z2482,Z2482⟩,Z3737⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5344 u90 90) u96 96),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1791 u43 43),Z6602,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2692 u56 56),(R Z4203 u96 96)⟩,⟨⟨Z877,Z5482,Z877,Z877⟩,⟨(R u7 Z1995 7),Z6923,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3047 107) 121),Z4703⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5083 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1158 71),Z5693,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2318 u61 61),(R (R (R Z7451 u16 16) u28 28) u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3547⟩,⟨⟨(R u71 Z361 71),(R Z5229 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z6154 u108 108),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7768 u28 28) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3818⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5371 u90 90) u102 102),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1827,(R Z6744 u108 108),Z1827,Z1827⟩,(R u120 (R u117 Z2855 117) 120),(R Z4315 u93 93)⟩,⟨⟨Z941,(R Z5524 u93 93),Z941,Z941⟩,⟨(R Z2053 u56 56),(R (R Z6997 u28 28) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3200 126),(R (R Z4785 u90 90) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R Z5109 u84 84) u93 93),Z163,Z163⟩,⟨Z1235,Z5762,Z1235,Z1235⟩,⟨(R u62 Z2356 62),(R Z7548 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3613⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5272,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u65 Z1695 65),(R Z6338 u16 16),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7833 u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3868⟩,⟨⟨(R u71 Z739 71),(R Z5419 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6843 u28 28),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z2940 57),(R Z4399 u93 93)⟩,⟨⟨Z983,(R Z5564 u93 93),Z983,Z983⟩,⟨(R u121 Z2117 121),(R Z7108 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318,(R (R Z4813 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5136 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5855,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u63 Z2411 63),(R Z7643 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3670⟩,⟨⟨(R Z490 u90 90),(R Z5320 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1746,(R Z6410 u28 28),Z1746,Z1746⟩,(R Z2661 u116 116),(R Z3996 u93 93)⟩,⟨⟨Z811,(R Z5443 u102 102),Z811,Z811⟩,⟨Z1928,(R Z6886 u16 16),Z1928,Z1928⟩,(R (R u121 Z2964 121) u125 125),(R Z4547 u102 102)⟩,⟨⟨Z1082,(R (R Z5601 u96 96) u102 102),Z1082,Z1082⟩,⟨Z2180,(R (R Z7297 u16 16) u28 28),Z2180,Z2180⟩,Z3373,Z4842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4853 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1098 u30 30),(R Z5610 u96 96),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2188 u108 108),(R Z7304 u16 16),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3385⟩,⟨⟨(R u14 Z267 14),(R (R Z5146 u84 84) u102 102),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u75 Z1375 75),Z5986,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u107 Z2432 107),(R Z7674 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3696⟩,⟨⟨(R u75 Z525 75),(R (R Z5328 u90 90) u93 93),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R Z1759 u102 102),Z6474,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2668,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u65 Z843 65),Z5452,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1940,(R Z6891 u28 28),Z1940,Z1940⟩,(R u62 (R u57 Z2972 57) 62),Z4624⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5062 u84 84) u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1128 u118 118),(R Z5661 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2261,(R (R Z7430 u16 16) u108 108),Z2261,Z2261⟩,Z3500⟩,⟨⟨(R u71 Z330 71),(R Z5196 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6082,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2501 u108 108),(R Z7749 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3759⟩,⟨⟨(R u75 Z578 75),(R (R Z5352 u90 90) u102 102),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u107 Z1805 107),(R Z6646 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨Z897,Z5494,Z897,Z897⟩,⟨(R u71 Z2012 71),(R (R Z6942 u16 16) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3071,(R (R Z4757 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5091 u84 84) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),(R Z5711 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2332,(R Z7469 u16 16),Z2332,Z2332⟩,Z3569⟩,⟨⟨(R u71 Z366 71),(R Z5241 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6254 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z7787 u108 108),Z2560,Z2560⟩,Z3833⟩,⟨⟨(R u14 Z657 14),(R Z5380 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1832,(R (R Z6783 u16 16) u28 28),Z1832,Z1832⟩,(R u120 Z2913 120),Z4348⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5534 u93 93) u102 102),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 Z2073 120),(R Z7058 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 Z3209 126),(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5117 u84 84) u96 96),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u121 Z1276 121),Z5774,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2365 62),(R Z7589 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3619⟩,⟨⟨Z440,Z5293,Z440,Z440⟩,⟨(R u65 Z1704 65),(R Z6362 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2619,Z3877⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5425 u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6852 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R (R u57 Z2948 57) u61 61),(R Z4424 u96 96)⟩,⟨⟨(R Z1046 u53 53),(R Z5575 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2126 121),(R Z7130 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3333,(R Z4819 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z5625 u96 96),Z1105,Z1105⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z7353 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,Z3433⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z5152 u84 84),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1389,Z6010,Z1389,Z1389⟩,⟨(R Z2451 u127 127),(R (R Z7695 u28 28) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3713⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R (R Z5333 u90 90) u93 93),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R Z1763 u102 102),(R Z6538 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2675,(R Z4172 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5459 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,(R u63 (R u57 Z3019 57) 63),Z4655⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5073 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z5670,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2266 u43 43),(R (R Z7444 u16 16) u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3512⟩,⟨⟨Z334,(R Z5206 u90 90),Z334,Z334⟩,⟨Z1554,(R Z6110 u16 16),Z1554,Z1554⟩,⟨(R Z2506 u108 108),(R Z7754 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3764⟩,⟨⟨Z586,(R Z5358 u90 90),Z586,Z586⟩,⟨Z1820,(R (R Z6694 u108 108) u116 116),Z1820,Z1820⟩,(R u62 Z2789 62),(R Z4288 u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R Z5513 u93 93) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6978 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3097 u28 28) u64 64),(R Z4763 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5727 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2344 u125 125),(R (R Z7485 u16 16) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3575⟩,⟨⟨(R u71 Z370 71),Z5248,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1659,(R (R Z6309 u16 16) u28 28),Z1659,Z1659⟩,⟨Z2581,(R Z7808 u108 108),Z2581,Z2581⟩,Z3859⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5397 u90 90),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1836,(R (R Z6791 u16 16) u116 116),Z1836,Z1836⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4376 u93 93)⟩,⟨⟨Z971,(R Z5543 u93 93),Z971,Z971⟩,⟨(R Z2078 u102 102),(R Z7073 u16 16),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5122 u84 84) u96 96),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5818,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),(R (R Z7593 u28 28) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3642⟩,⟨⟨(R u14 Z458 14),Z5305,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1724,Z6378,Z1724,Z1724⟩,Z2635,Z3881⟩,⟨⟨Z802,(R (R Z5432 u96 96) u102 102),Z802,Z802⟩,⟨(R Z1897 u53 53),Z6864,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2953 121),(R Z4432 u96 96)⟩,⟨⟨(R u117 Z1056 117),(R Z5590 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2149,(R Z7136 u28 28),Z2149,Z2149⟩,Z3351,(R Z4826 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R Z5636 u96 96),Z1113,Z1113⟩,⟨Z2253,Z7364,Z2253,Z2253⟩,Z3446⟩,⟨⟨(R u7 Z317 7),(R Z5172 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z6041 u16 16),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7736 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3729⟩,⟨⟨Z561,(R (R Z5340 u90 90) u96 96),Z561,Z561⟩,⟨Z1788,(R (R Z6554 u28 28) u108 108),Z1788,Z1788⟩,Z2682,Z4196⟩,⟨⟨Z864,Z5467,Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z6899 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 (R u57 Z3031 57) 63),Z4676⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5078 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),Z5687,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R (R Z7448 u16 16) u28 28),Z2310,Z2310⟩,Z3531⟩,⟨⟨(R u7 Z340 7),(R (R Z5224 u93 93) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1563 63),Z6138,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7763 u28 28) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3789⟩,⟨⟨(R u14 Z609 14),(R (R Z5366 u90 90) u102 102),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1824,(R Z6721 u28 28),Z1824,Z1824⟩,(R (R Z2848 u53 53) u56 56),(R Z4307 u90 90)⟩,⟨⟨Z926,(R (R Z5519 u93 93) u96 96),Z926,Z926⟩,⟨Z2030,(R Z6994 u28 28),Z2030,Z2030⟩,(R (R Z3123 u108 108) u116 116),Z4777⟩⟩,⟨⟨⟨Z158,(R (R (R Z5104 u84 84) u93 93) u102 102),Z158,Z158⟩,⟨(R u120 Z1212 120),(R Z5738 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2348,(R Z7518 u108 108),Z2348,Z2348⟩,Z3593⟩,⟨⟨(R u65 Z418 65),(R Z5266 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z6326 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2586,(R Z7823 u108 108),Z2586,Z2586⟩,Z3863⟩,⟨⟨(R u7 Z725 7),(R Z5406 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1848,(R Z6839 u28 28),Z1848,Z1848⟩,(R u57 Z2933 57),(R Z4383 u93 93)⟩,⟨⟨Z977,(R Z5549 u93 93),Z977,Z977⟩,⟨(R u57 Z2102 57),(R Z7079 u16 16),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R u120 Z3301 120) 126),Z4806⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5131 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5838,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u63 Z2404 63),Z7598,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3649⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5316 u90 90) u102 102),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1736,(R Z6394 u116 116),Z1736,Z1736⟩,Z2658,Z3886⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5437 u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1919 u102 102),(R Z6876 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2961 121),(R Z4464 u96 96)⟩,⟨⟨Z1077,(R Z5596 u96 96),Z1077,Z1077⟩,⟨Z2161,(R Z7154 u108 108),Z2161,Z2161⟩,Z3357,(R Z4832 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4892,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1124 u118 118),(R Z5653 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2257,(R Z7412 u16 16),Z2257,Z2257⟩,Z3456⟩,⟨⟨(R u71 Z322 71),(R Z5181 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1459,Z6054,Z1459,Z1459⟩,⟨Z2488,(R Z7741 u28 28),Z2488,Z2488⟩,Z3739⟩,⟨⟨(R u75 Z573 75),(R (R Z5345 u90 90) u96 96),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1792,Z6610,Z1792,Z1792⟩,(R u117 Z2757 117),(R Z4256 u90 90)⟩,⟨⟨Z878,Z5483,Z878,Z878⟩,⟨(R u7 Z1996 7),(R (R Z6936 u16 16) u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3048 121),Z4704⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5086 u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1161 71),Z5696,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2319 u61 61),(R (R Z7452 u16 16) u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3563⟩,⟨⟨(R u71 Z362 71),(R Z5233 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6158,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z7777,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R Z647 u78 78),(R Z5374 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1828,(R Z6764 u16 16),Z1828,Z1828⟩,(R u120 Z2857 120),(R Z4316 u93 93)⟩,⟨⟨Z942,(R Z5525 u93 93),Z942,Z942⟩,⟨(R Z2055 u56 56),Z7003,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3202 126),(R (R Z4786 u90 90) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5110 u84 84) u93 93),Z164,Z164⟩,⟨(R u57 Z1239 57),Z5766,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7553 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3614⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z5275,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u65 Z1698 65),(R (R Z6342 u16 16) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u118 118),(R (R Z7844 u108 108) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3873⟩,⟨⟨(R u71 Z740 71),(R (R Z5420 u93 93) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1866 u108 108),(R (R Z6844 u28 28) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2941 57),(R Z4400 u93 93)⟩,⟨⟨Z986,(R Z5566 u93 93),Z986,Z986⟩,⟨(R u121 Z2119 121),(R Z7114 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319,(R Z4814 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5138 u84 84) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1366 u11 11) u28 28),Z5954,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u63 Z2415 63),(R Z7645 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3675⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5321 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1752,Z6422,Z1752,Z1752⟩,(R Z2662 u116 116),Z4012⟩,⟨⟨(R u1 Z814 1),Z5444,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,Z2965,(R Z4548 u102 102)⟩,⟨⟨Z1088,(R (R Z5602 u96 96) u102 102),Z1088,Z1088⟩,⟨(R Z2183 u108 108),(R Z7298 u16 16),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3375,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4857 u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1101 u30 30),(R Z5611 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z7322 u28 28),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,Z3386⟩,⟨⟨Z270,(R Z5149 u84 84),Z270,Z270⟩,⟨(R u75 Z1379 75),(R Z5990 u28 28),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u107 Z2434 107),(R Z7688 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3707⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R (R (R Z5329 u90 90) u93 93) u102 102),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R Z1760 u102 102),(R Z6478 u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2669,(R Z4152 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5454 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,Z6892,Z1943,Z1943⟩,(R u126 (R u121 Z2992 121) 126),Z4631⟩⟩,⟨⟨⟨Z35,(R Z5066 u84 84),Z35,Z35⟩,⟨Z1129,Z5665,Z1129,Z1129⟩,⟨Z2262,(R (R Z7434 u16 16) u28 28),Z2262,Z2262⟩,Z3501⟩,⟨⟨(R u71 Z331 71),(R Z5201 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6086 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2502 u108 108),(R (R Z7750 u28 28) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3760⟩,⟨⟨(R u75 Z580 75),(R Z5353 u90 90),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R Z1814 u67 67),Z6650,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4275 u90 90)⟩,⟨⟨Z909,(R (R Z5509 u93 93) u96 96),Z909,Z909⟩,⟨(R u71 Z2013 71),(R Z6943 u16 16),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3092 u64 64),(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5092 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),(R Z5715 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,(R (R Z7470 u16 16) u108 108),Z2334,Z2334⟩,Z3570⟩,⟨⟨(R u71 Z367 71),(R Z5242 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6262,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2573,(R Z7791 u108 108),Z2573,Z2573⟩,Z3835⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5390 u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1833,(R Z6786 u16 16),Z1833,Z1833⟩,(R u120 Z2914 120),Z4364⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5535 u93 93) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2074,Z7059,Z2074,Z2074⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5119 u84 84) u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u121 Z1277 121),Z5777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7590 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3620⟩,⟨⟨(R u14 Z452 14),Z5296,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1706,Z6366,Z1706,Z1706⟩,Z2620,Z3878⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5426 u93 93),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1871,Z6858,Z1871,Z1871⟩,(R u121 Z2949 121),(R (R Z4427 u96 96) u102 102)⟩,⟨⟨(R Z1047 u53 53),(R Z5579 u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u121 Z2128 121),(R Z7131 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337,(R Z4820 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R Z5626 u96 96),Z1107,Z1107⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z7357 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,Z3434⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5155 u84 84),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1430,(R Z6014 u108 108),Z1430,Z1430⟩,⟨Z2454,(R Z7714 u108 108),Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z5334 u90 90) u93 93),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R Z1764 u102 102),(R Z6542 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2676,(R Z4181 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5462 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z6896,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57),Z4667⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z5680,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2267 u43 43),(R (R Z7445 u16 16) u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3519⟩,⟨⟨(R u7 Z335 7),Z5216,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u63 Z1557 63),Z6114,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,(R (R Z7755 u28 28) u108 108),Z2507,Z2507⟩,Z3776⟩,⟨⟨Z589,(R Z5361 u90 90),Z589,Z589⟩,⟨Z1821,(R Z6710 u116 116),Z1821,Z1821⟩,(R u62 Z2790 62),(R Z4291 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5514 u93 93) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6988 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3118 u108 108) u116 116),(R Z4766 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5100 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R Z5730 u102 102),Z1182,Z1182⟩,⟨(R Z2345 u125 125),(R Z7491 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3579⟩,⟨⟨Z387,Z5252,Z387,Z387⟩,⟨(R u1 Z1663 1),(R (R Z6310 u16 16) u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z7810 u116 116),Z2582,Z2582⟩,Z3860⟩,⟨⟨Z705,(R Z5398 u90 90),Z705,Z705⟩,⟨Z1837,(R Z6796 u28 28),Z1837,Z1837⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z4377 u93 93) u102 102)⟩,⟨⟨Z973,(R Z5544 u93 93),Z973,Z973⟩,⟨Z2083,(R Z7075 u16 16),Z2083,Z2083⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4799 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z5125 u84 84) u96 96),Z194,Z194⟩,⟨(R Z1312 u28 28),Z5821,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2386 126),(R Z7594 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3644⟩,⟨⟨(R u14 Z459 14),(R (R Z5313 u90 90) u93 93),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1726,Z6382,Z1726,Z1726⟩,Z2652,Z3882⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5433 u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u117 Z1909 117),(R Z6865 u108 108),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2955 121),(R Z4440 u96 96)⟩,⟨⟨(R u117 Z1062 117),(R Z5591 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2151,Z7139,Z2151,Z2151⟩,Z3352,(R (R Z4827 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5638 u96 96),Z1114,Z1114⟩,⟨Z2254,(R Z7366 u108 108),Z2254,Z2254⟩,Z3451⟩,⟨⟨(R u71 Z318 71),(R Z5173 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6042 u16 16),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7737 u28 28) u108 108),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3733⟩,⟨⟨(R (R (R Z569 u11 11) u16 16) u28 28),(R (R (R Z5341 u90 90) u96 96) u102 102),(R (R (R Z569 u11 11) u16 16) u28 28),(R (R (R Z569 u11 11) u16 16) u28 28)⟩,⟨(R Z1789 u43 43),(R (R Z6562 u28 28) u116 116),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2686,(R Z4199 u93 93)⟩,⟨⟨Z866,Z5471,Z866,Z866⟩,⟨(R u7 Z1990 7),Z6900,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3033 57),Z4687⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5081 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z5688,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2313,(R (R (R Z7449 u16 16) u28 28) u108 108),Z2313,Z2313⟩,Z3545⟩,⟨⟨(R u7 Z341 7),(R Z5227 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1566 63),Z6146,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2541 121),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3799⟩,⟨⟨Z625,(R (R Z5367 u90 90) u102 102),Z625,Z625⟩,⟨Z1825,(R Z6733 u16 16),Z1825,Z1825⟩,(R u120 (R u117 Z2852 117) 120),(R Z4308 u90 90)⟩,⟨⟨Z938,(R (R Z5521 u93 93) u102 102),Z938,Z938⟩,⟨Z2041,(R Z6995 u28 28),Z2041,Z2041⟩,(R u62 Z3191 62),Z4782⟩⟩,⟨⟨⟨Z161,(R (R Z5105 u84 84) u93 93),Z161,Z161⟩,⟨(R u120 Z1224 120),(R Z5741 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2351 62),(R (R Z7527 u28 28) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3595⟩,⟨⟨(R u65 Z421 65),Z5270,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R Z6330 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z7825 u116 116),Z2596,Z2596⟩,Z3864⟩,⟨⟨(R u71 Z733 71),(R Z5410 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1851,(R Z6840 u28 28),Z1851,Z1851⟩,(R u57 Z2937 57),(R Z4384 u93 93)⟩,⟨⟨Z980,(R Z5559 u93 93),Z980,Z980⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7085 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3302 126),Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5132 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),Z5841,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2405,(R Z7603 u116 116),Z2405,Z2405⟩,Z3651⟩,⟨⟨(R Z488 u78 78),(R Z5317 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1740,Z6398,Z1740,Z1740⟩,Z2659,(R Z3922 u96 96)⟩,⟨⟨(R Z809 u96 96),(R Z5438 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1925,(R (R Z6879 u108 108) u116 116),Z1925,Z1925⟩,(R u121 Z2962 121),Z4495⟩,⟨⟨Z1079,(R (R Z5598 u96 96) u102 102),Z1079,Z1079⟩,⟨Z2162,(R Z7159 u108 108),Z2162,Z2162⟩,Z3359,(R Z4836 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1125 u118 118),(R Z5655 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2258,(R (R Z7413 u16 16) u28 28),Z2258,Z2258⟩,Z3458⟩,⟨⟨(R u71 Z324 71),(R Z5185 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R Z6062 u28 28),Z1461,Z1461⟩,⟨Z2489,(R Z7742 u28 28),Z2489,Z2489⟩,Z3741⟩,⟨⟨(R u75 Z574 75),(R (R Z5346 u90 90) u96 96),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u107 Z1793 107),(R Z6614 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u117 Z2758 117),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z879,Z5486,Z879,Z879⟩,⟨(R u7 Z1997 7),(R Z6937 u16 16),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5088 u84 84) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),Z5700,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2320 u61 61),(R Z7455 u16 16),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3564⟩,⟨⟨(R u71 Z363 71),(R (R Z5236 u96 96) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6162 u116 116),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),(R Z7778 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5375 u90 90),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1829,Z6770,Z1829,Z1829⟩,(R u120 Z2858 120),(R Z4319 u96 96)⟩,⟨⟨Z958,(R Z5526 u93 93),Z958,Z958⟩,⟨Z2061,(R Z7005 u108 108),Z2061,Z2061⟩,(R u126 Z3203 126),(R Z4787 u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z5113 u84 84) u93 93),Z165,Z165⟩,⟨(R u57 Z1242 57),Z5768,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2360 62),(R Z7568 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3615⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5286,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u65 Z1700 65),(R Z6346 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7845 u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3874⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5421 u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1867 u116 116),(R (R Z6846 u28 28) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z2945 57),(R Z4403 u93 93)⟩,⟨⟨Z989,(R Z5567 u93 93),Z989,Z989⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7118 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3321,(R (R Z4815 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5141 u84 84) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1367 u11 11),Z5958,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R u63 Z2417 63),(R (R Z7648 u28 28) u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3677⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5322 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1753,Z6430,Z1753,Z1753⟩,(R Z2663 u116 116),Z4044⟩,⟨⟨(R u1 Z817 1),Z5447,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1934,Z6888,Z1934,Z1934⟩,(R u62 (R u57 Z2966 57) 62),Z4568⟩,⟨⟨Z1089,(R (R Z5603 u96 96) u102 102),Z1089,Z1089⟩,⟨(R Z2185 u108 108),(R Z7300 u16 16),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3380,Z4844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23253 ok23253)
