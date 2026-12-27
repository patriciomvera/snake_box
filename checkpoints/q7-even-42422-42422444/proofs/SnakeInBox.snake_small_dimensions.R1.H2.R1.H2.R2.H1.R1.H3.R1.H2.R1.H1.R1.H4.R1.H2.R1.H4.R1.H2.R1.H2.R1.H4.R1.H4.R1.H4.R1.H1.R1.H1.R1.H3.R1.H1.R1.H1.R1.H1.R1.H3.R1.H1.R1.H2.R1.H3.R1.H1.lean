import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s12704 : Store4 := (node (node (node (node (node (lf 155653) (lf 13758963907) (lf 8121139304) (lf 9372063014101892137072)) (node (lf 99516339626131) (lf 14027432077) (lf 126456051843126) (lf 1071965575314260038)) (node (lf 1324114368627269666) (lf 14564360392) (lf 131953475846196) (lf 1324114368627269666)) (node (lf 12550856883) (lf 130857656139978) (lf 9371999941716876279880) (lf 12550856883))) (node (node (lf 145140366835721) (lf 6912811079) (lf 3178761) (lf 972878683977744396)) (node (lf 120407060603027) (lf 16040714439) (lf 136352864600136) (lf 8191291221909447508030)) (node (lf 58827831877675) (lf 17047478478) (lf 9150539923744552026166) (lf 58827831877675)) (node (lf 105015777091735) (lf 9372026984762366017742) (lf 128657088397396) (lf 105015777091735))) (node (node (lf 13825851536) (lf 48933703852041) (lf 3309863) (lf 7969849206241004863510)) (node (lf 86321998758028) (lf 1080978823225868432) (lf 136354743648356) (lf 86321998758028)) (node (lf 96768634470540) (lf 1876069) (lf 8043681238323460374586) (lf 96768634470540)) (node (lf 1531963) (lf 974899) (lf 136354072559706) (lf 1531963))) (node (node (lf 1543675923) (lf 129206375243971) (lf 125354795368476) (lf 8781505956480817807402)) (node (lf 1466531) (lf 5906276372) (lf 8855473077860397006892) (lf 1466531)) (node (lf 16040583343) (lf 1108012517094375590) (lf 116561655005256) (lf 16040583343)) (node (lf 140200551866551) (lf 8121147447) (lf 139654620758136) (lf 140200551866551)))) (node (node (node (lf 548883) (lf 15369609411) (lf 69826438225983) (lf 999900281473581064)) (node (lf 98966516703378) (lf 6375989323) (lf 139650191573046) (lf 114361558171728)) (node (lf 12282355879) (lf 1794139) (lf 9371972909123995729972) (lf 12282355879)) (node (lf 12550824083) (lf 1957999) (lf 119860458373196) (lf 12550824083))) (node (node (lf 42334217805837) (lf 1035941177416278210) (lf 3162383) (lf 7010456383720266088468)) (node (lf 119857237680274) (lf 12396716465226540187664) (lf 1736788) (lf 936857581124190278)) (node (lf 129205167055019) (lf 7181459523) (lf 128655075131446) (lf 129205167055019)) (node (lf 135802505322647) (lf 9372022478413690945710) (lf 8855473099850629562452) (lf 135802505322647))) (node (node (lf 3288473613) (lf 14564270279) (lf 3162439) (lf 8191210137324945391642)) (node (lf 4228112411) (lf 745555) (lf 139654620758136) (lf 4228112411)) (node (lf 3154468903) (lf 852069) (lf 116560715481146) (lf 3154468903)) (node (lf 32438948806682) (lf 64877763379250) (lf 131956697071716) (lf 32438948806682))) (node (node (lf 12013707411) (lf 129207314768067) (lf 139648446742556) (lf 8191291214212866113584)) (node (lf 15235080355) (lf 6376071239) (lf 8043600170231632674868) (lf 15235080355)) (node (lf 16174686383) (lf 57731273498697) (lf 128656283091016) (lf 16174686383)) (node (lf 4228259873) (lf 974951) (lf 9371981942711529554020) (lf 4228259873)))) (node (node (node (lf 1597587) (lf 15369674953) (lf 572022031244836926) (lf 7969885227341442498568)) (node (lf 1237015) (lf 14027448523) (lf 131953878499386) (lf 1071975470918910040)) (node (lf 1035927981531652258) (lf 122060489244874) (lf 102266795671606) (lf 1035927981531652258)) (node (lf 3557179412) (lf 69826438324327) (lf 139651667968076) (lf 3557179412))) (node (node (lf 112711552966797) (lf 1646665) (lf 3227925) (lf 999900282278887444)) (node (lf 18143888236565) (lf 132505178579145) (lf 136354072559706) (lf 18143888236565)) (node (lf 1053944579064430763) (lf 15369789635) (lf 8486529194683838267446) (lf 1053944579064430763)) (node (lf 9076626847213796245654) (lf 62129856716849) (lf 9150639019429028773972) (lf 9076626847213796245654))) (node (node (lf 10805715085) (lf 14027399305) (lf 3285391) (lf 999900283084193824)) (node (lf 6375858207) (lf 14698569923) (lf 6863008545114027376684) (lf 6375858207)) (node (lf 11879702695) (lf 61029942616103) (lf 8855464078357723643962) (lf 11879702695)) (node (lf 102816283967642) (lf 1859795) (lf 131956831289446) (lf 102816283967642))) (node (node (lf 14161207443) (lf 1053962173398212802) (lf 116560312827956) (lf 936853188446388286)) (node (lf 1482915) (lf 531476438579724310) (lf 8855337974269622157364) (lf 1482915)) (node (lf 1466419) (lf 66528037642341) (lf 8486529204579442917448) (lf 1466419)) (node (lf 1663171) (lf 16712130743) (lf 9372026978707803340900) (lf 1663171)))) (node (node (node (lf 1409392645) (lf 125358554284226) (lf 17047683312) (lf 972852293282758664)) (node (lf 1491095) (lf 13893198023) (lf 125357748158536) (lf 7969885257028256448574)) (node (lf 1515697) (lf 1826911) (lf 109963377180726) (lf 1515697)) (node (lf 1499191) (lf 132507192090799) (lf 8855473095452583051340) (lf 1499191))) (node (node (lf 1216014783430770704) (lf 57730333745223) (lf 3277083) (lf 936849887629803542)) (node (lf 86322065875085) (lf 1080978823360118984) (lf 2031736) (lf 86322065875085)) (node (lf 3020242956) (lf 15504007331) (lf 8855473083357955145782) (lf 3020242956)) (node (lf 136901614297269) (lf 16175194289) (lf 125358956118106) (lf 136901614297269))) (node (node (lf 14026940553) (lf 58829979623499) (lf 3219847) (lf 7674701309857208188966)) (node (lf 1319056) (lf 5906276434) (lf 125355869110316) (lf 1319056)) (node (lf 12819226795) (lf 135805726941351) (lf 9371981919621785370682) (lf 12819226795)) (node (lf 8523341879) (lf 2023543) (lf 136355146301546) (lf 8523341879))) (node (node (lf 1220629) (lf 5167988748) (lf 102266795671606) (lf 936857586492899398)) (node (lf 1876141) (lf 8120901705) (lf 9371900851529957670964) (lf 1876141)) (node (lf 12282405043) (lf 1925227) (lf 8855473093253559795784) (lf 12282405043)) (node (lf 14161600707) (lf 1144050661371723958) (lf 9372026979807314968678) (lf 14161600707))))) (node (node (node (node (lf 286725) (lf 14295834819) (lf 8121139288) (lf 891813890416492552)) (node (lf 117108525670547) (lf 114362968260748) (lf 128655075131446) (lf 972888582535184458)) (node (lf 1324114369164197927) (lf 16644776148) (lf 136351522422836) (lf 1324114369164197927)) (node (lf 12282388643) (lf 130857656139946) (lf 9150666034429723279432) (lf 12282388643))) (node (node (lf 13490069641) (lf 12027736546106405347394) (lf 3244301) (lf 999900281742016524)) (node (lf 120409073885339) (lf 16040845519) (lf 139651399532616) (lf 8191327250706466537534)) (node (lf 10994520702001000833058) (lf 6913040483) (lf 119858981978166) (lf 10994520702001000833058)) (node (lf 135802505339063) (lf 9372026984762366017710) (lf 136353669906516) (lf 135802505339063))) (node (node (lf 1187857) (lf 57729796874249) (lf 3244331) (lf 8191210135125922136086)) (node (lf 87971467526284) (lf 1728595) (lf 136354877866086) (lf 87971467526284)) (node (lf 3288719403) (lf 6980149346) (lf 109963645616186) (lf 3288719403)) (node (lf 34638576050203) (lf 811091) (lf 139652607492186) (lf 34638576050203))) (node (node (lf 1812111379) (lf 129207314784459) (lf 128653330300956) (lf 8191327239711350259754)) (node (lf 1859747) (lf 14564368595) (lf 9150666019036560490540) (lf 1859747)) (node (lf 8781505959783715651750) (lf 1108016365720617126) (lf 119860189937736) (lf 8781505959783715651750)) (node (lf 139650796044470) (lf 8523800679) (lf 8634112179761805312100) (lf 139650796044470)))) (node (node (node (lf 548899) (lf 15369674947) (lf 69826908110942) (lf 101164197412872)) (node (lf 116558702747794) (lf 6375989319) (lf 1523770) (lf 1071971072872398928)) (node (lf 15503581351) (lf 51683154083914) (lf 8855473082258443518004) (lf 15503581351)) (node (lf 6863008549520194945170) (lf 62129856929895) (lf 126457528238156) (lf 6863008549520194945170))) (node (node (lf 9887652997286160605188) (lf 126457260597442) (lf 3211535) (lf 7010483405318030360596)) (node (lf 981886983818403986) (lf 114912858317001) (lf 125358553464916) (lf 972886378143219782)) (node (lf 129205167022243) (lf 7181459491) (lf 131953610063926) (lf 129205167022243)) (node (lf 7010591510958326464662) (lf 1974385) (lf 9150621005030519259220) (lf 7010591510958326464662))) (node (node (lf 2214731785) (lf 114912455614601) (lf 3293511) (lf 8191327230915257237530)) (node (lf 6375596059) (lf 14698586323) (lf 98966515908636) (lf 6375596059)) (node (lf 4228243499) (lf 1876195) (lf 9150539925943575281722) (lf 4228243499)) (node (lf 105015911276699) (lf 2023651) (lf 136354743648356) (lf 105015911276699))) (node (node (lf 14161191059) (lf 981897982156300482) (lf 1409068) (lf 8191327243009885143088)) (node (lf 12013887651) (lf 6376071191) (lf 100067638165556) (lf 12013887651)) (node (lf 16174686381) (lf 66528037642343) (lf 131954818023496) (lf 16174686381)) (node (lf 507952) (lf 7986798647) (lf 8855491123045232099428) (lf 507952)))) (node (node (node (lf 1597603) (lf 15369674957) (lf 2089209) (lf 891787499989942280)) (node (lf 1252030385236402194) (lf 14027448519) (lf 136351925076026) (lf 122058139566174)) (node (lf 1450151) (lf 122060489244826) (lf 8412553067204515938358) (lf 1450151)) (node (lf 12148170901) (lf 110620845065368920025317422) (lf 8486529206778466173004) (lf 12148170901))) (node (node (lf 94568470151309) (lf 48933703852103) (lf 3162391) (lf 7010456384819777716246)) (node (lf 18143888236557) (lf 114912724066449) (lf 1867876) (lf 18143888236557)) (node (lf 1053944578930204834) (lf 15369789603) (lf 8634103147273783115830) (lf 1053944578930204834)) (node (lf 9076653869361651826838) (lf 62129789599792) (lf 9371999948313946046548) (lf 9076653869361651826838))) (node (node (lf 11879456909) (lf 14564270217) (lf 3309935) (lf 8191327234213792120864)) (node (lf 2214846493) (lf 14698569875) (lf 9371765739143089799212) (lf 2214846493)) (node (lf 12819243183) (lf 57731273252903) (lf 9150611983537613340730) (lf 12819243183)) (node (lf 1564735) (lf 1859763) (lf 136354877866086) (lf 1564735))) (node (node (lf 12013756563) (lf 1679437) (lf 1474612) (lf 972881985465417790)) (node (lf 1876131) (lf 1777753) (lf 112162266251316) (lf 1876131)) (node (lf 3691421747) (lf 62129454227529) (lf 8855464086054305038408) (lf 3691421747)) (node (lf 1728707) (lf 17114783975) (lf 9372063007504822370404) (lf 1728707)))) (node (node (node (lf 145136608681988) (lf 125358554316994) (lf 3187075) (lf 7010429357724455305228)) (node (lf 1269787) (lf 14966972619) (lf 126457259802696) (lf 8191246185913173721150)) (node (lf 1450121) (lf 8523604059) (lf 9371846809433940754486) (lf 1450121)) (node (lf 34638307581975) (lf 132507192058063) (lf 9150621000632472748108) (lf 34638307581975))) (node (node (lf 1433745) (lf 48933166964745) (lf 3293467) (lf 972878684648833046)) (node (lf 720662262378037388) (lf 941365585509941392) (lf 2080894) (lf 720662262378037388)) (node (lf 3221594124) (lf 15772442819) (lf 9371981917422762115126) (lf 3221594124)) (node (lf 16711622839) (lf 132507191877809) (lf 126458467762266) (lf 16711622839))) (node (node (lf 14027071633) (lf 120410416455883) (lf 100066027552796) (lf 972878685991010346)) (node (lf 2886000675) (lf 48384216547348) (lf 136350985551916) (lf 2886000675)) (node (lf 16040452267) (lf 1108016365720846534) (lf 9150666026733141884986) (lf 16040452267)) (node (lf 69823216705591) (lf 8523817079) (lf 139653681234026) (lf 69823216705591))) (node (node (lf 46732801122323) (lf 5369339916) (lf 109963377180726) (lf 972886383511928902)) (node (lf 1876149) (lf 66526426865737) (lf 119858847760436) (lf 1876149)) (node (lf 12550840499) (lf 60480320979018) (lf 9150620998433449492552) (lf 12550840499)) (node (lf 15235342531) (lf 2039929) (lf 9372063008604333998182) (lf 15235342531))))) (node (node (node (node (lf 548869) (lf 15369576643) (lf 8121024600) (lf 936849886690279432)) (node (lf 117110136283283) (lf 6376005711) (lf 131953610063926) (lf 972891881070067792)) (node (lf 12282290339) (lf 16644776136) (lf 139650057355316) (lf 12282290339)) (node (lf 12282388627) (lf 130857655943338) (lf 9372026963314640552008) (lf 12282388627))) (node (node (lf 13422952585) (lf 127007083520195) (lf 3260685) (lf 7969849200743446724620)) (node (lf 120409073868947) (lf 1712209) (lf 1671244) (lf 972881980096708670)) (node (lf 10994736881380318601250) (lf 7181475939) (lf 125356540198966) (lf 10994736881380318601250)) (node (lf 135802102669463) (lf 9372026984762365821102) (lf 139652204838996) (lf 135802102669463))) (node (node (lf 1140957193) (lf 57730333745161) (lf 3309867) (lf 7010483408616565243930)) (node (lf 2214846487) (lf 696403) (lf 136355146301546) (lf 2214846487)) (node (lf 4228259887) (lf 6980149346) (lf 9150485882748046737466) (lf 4228259887)) (node (lf 34088820293674) (lf 811059) (lf 126459138850916) (lf 34088820293674))) (node (node (lf 10134659219) (lf 120410416439491) (lf 131951865233436) (lf 972878686393663536)) (node (lf 11476983971) (lf 14564368533) (lf 9372062976718496792620) (lf 11476983971)) (node (lf 1450033) (lf 62129454243941) (lf 125357748158536) (lf 1450033)) (node (lf 139650796044462) (lf 1040503) (lf 8855473108646722584676) (lf 139650796044462)))) (node (node (node (lf 1161964990027153412) (lf 14295867593) (lf 69826908110910) (lf 1071957875511640072)) (node (lf 116560313360530) (lf 7449731143) (lf 126456320278586) (lf 999917876880851032)) (node (lf 15503646887) (lf 51683154083866) (lf 9372062981116543303732) (lf 15503646887)) (node (lf 1482805) (lf 69826572574827) (lf 131955086458956) (lf 1482805))) (node (node (lf 9887797112474236461060) (lf 126457663258823) (lf 3244303) (lf 936849887495585812)) (node (lf 119859250946194) (lf 132505178595533) (lf 136353669906516) (lf 972891875701358672)) (node (lf 837765199746654370) (lf 15504023779) (lf 136351656640566) (lf 837765199746654370)) (node (lf 9076653869361651925158) (lf 62129856913489) (lf 9371981933915436531796) (lf 9076653869361651925158))) (node (node (lf 3288473609) (lf 119310502125705) (lf 3178833) (lf 936849888300892192)) (node (lf 4228112407) (lf 14295916739) (lf 9150611967044938924060) (lf 4228112407)) (node (lf 7449468967) (lf 1892455) (lf 125356808634426) (lf 7449468967)) (node (lf 104466155454634) (lf 2023635) (lf 139653278580836) (lf 104466155454634))) (node (node (lf 10403111059) (lf 1053955576194228418) (lf 136350985551916) (lf 972874283515314224)) (node (lf 15235113123) (lf 5973270551) (lf 109963242962996) (lf 15235113123)) (node (lf 16174686353) (lf 62129454243913) (lf 136352864600136) (lf 16174686353)) (node (lf 507936) (lf 17114800375) (lf 9371999957110039068772) (lf 507936)))) (node (node (node (lf 13020446866) (lf 116561924391106) (lf 2089201) (lf 7969930263337716285448)) (node (lf 12215050386) (lf 14966989007) (lf 139650460008506) (lf 1071978769453793374)) (node (lf 1515687) (lf 122060489179290) (lf 8486340043499488362550) (lf 1515687)) (node (lf 12416622741) (lf 132507192090855) (lf 8855464088253328293964) (lf 12416622741))) (node (node (lf 112161729937549) (lf 57729796874311) (lf 3195163) (lf 8191048005539336503318)) (node (lf 15944730714125) (lf 132505178579089) (lf 1884262) (lf 15944730714125)) (node (lf 1053944579064422562) (lf 15772475619) (lf 8855464076158700388406) (lf 1053944579064422562)) (node (lf 9076653868811560468630) (lf 62129386946608) (lf 9372026969911710318676) (lf 9076653868811560468630))) (node (node (lf 14026940557) (lf 972891882211819656) (lf 3252619) (lf 972878685722574886)) (node (lf 2214830097) (lf 981901281160872082) (lf 9371783753541599313964) (lf 2214830097)) (node (lf 16040468655) (lf 61029808136231) (lf 9371972912422530613306) (lf 16040468655)) (node (lf 4228341815) (lf 1728691) (lf 139653412798566) (lf 4228341815))) (node (node (lf 14161240211) (lf 44535388921869) (lf 131953475846196) (lf 999903583229689918)) (node (lf 15369412771) (lf 5973385289) (lf 116560312827956) (lf 15369412771)) (node (lf 3959857203) (lf 66527500738633) (lf 9150611991234194735176) (lf 3959857203)) (node (lf 1859779) (lf 17114783927) (lf 8855491124144743727206) (lf 1859779)))) (node (node (node (lf 1188989885118226436) (lf 125358554317000) (lf 3260675) (lf 7010456379322219577356)) (node (lf 10404224882845128286226) (lf 16040714443) (lf 128656283091016) (lf 7969903271426765963326)) (node (lf 101166882275464) (lf 140202699612367) (lf 112162400469046) (lf 101166882275464)) (node (lf 531458844581576742) (lf 132507192058031) (lf 9150666036628746534988) (lf 531458844581576742))) (node (node (lf 1695889) (lf 57729259986953) (lf 3162407) (lf 999900282413105174)) (node (lf 87971467575444) (lf 1080978823360118928) (lf 128658162139236) (lf 87971467575444)) (node (lf 11879686315) (lf 15772442787) (lf 9150666024534118629430) (lf 11879686315)) (node (lf 16711622837) (lf 132507124760752) (lf 128657491050586) (lf 16711622837))) (node (node (lf 14027202705) (lf 129206509478091) (lf 109961632350236) (lf 7969849217236121141290)) (node (lf 1368227) (lf 48384216547348) (lf 8855464070661142249516) (lf 1368227)) (node (lf 12819226791) (lf 1108016365720846502) (lf 9372062984415078187066) (lf 12819226791)) (node (lf 96114251522628260181950494) (lf 8121147495) (lf 136355548954736) (lf 96114251522628260181950494))) (node (node (lf 46732801187861) (lf 14027432139) (lf 116560447045686) (lf 999907981276201030)) (node (lf 125356406571170) (lf 136903762026697) (lf 9150566944242804670516) (lf 125356406571170)) (node (lf 12148170915) (lf 58830449360938) (lf 9371981927318366765128) (lf 12148170915)) (node (lf 14161633475) (lf 66528440295513) (lf 9150666053121420951658) (lf 14161633475))))) (node (node (node (node (lf 286739) (lf 14295867587) (lf 136905708208312) (lf 972878683709308936)) (node (lf 117110136348821) (lf 5302214727) (lf 136351656640566) (lf 999913478834339920)) (node (lf 15503515811) (lf 136354006204616) (lf 8486529193584326639668) (lf 15503515811)) (node (lf 12550824099) (lf 129207784521898) (lf 116561923440716) (lf 12550824099))) (node (node (lf 1155085) (lf 113263121064130) (lf 3293453) (lf 8191327223218675843084)) (node (lf 102265051635858) (lf 62127843418185) (lf 136353133035596) (lf 7969930297422576746566)) (node (lf 129205167038635) (lf 7181492323) (lf 126456051843126) (lf 129205167038635)) (node (lf 105015642841239) (lf 9372026984762097385646) (lf 8634112170965712289876) (lf 105015642841239))) (node (node (lf 2214731789) (lf 14027399367) (lf 3309887) (lf 972878684917268506)) (node (lf 2080595991) (lf 6107603027) (lf 136355548954736) (lf 2080595991)) (node (lf 7449485359) (lf 827490) (lf 9371846811632964010042) (lf 7449485359)) (node (lf 34088820293658) (lf 679987) (lf 128658162139236) (lf 34088820293658))) (node (node (lf 10403094675) (lf 129207314800843) (lf 136349911810076) (lf 7969849220534656024624)) (node (lf 12013854883) (lf 118761551708308) (lf 7822239241346715402292) (lf 12013854883)) (node (lf 7583703085) (lf 66527500755045) (lf 126457259802696) (lf 7583703085)) (node (lf 139650796011694) (lf 8523800631) (lf 9150621013826612281444) (lf 139650796011694)))) (node (node (node (lf 1335443) (lf 15369609417) (lf 69826907979838) (lf 7674737322161552801800)) (node (lf 116560313417877) (lf 7449862223) (lf 128655343566906) (lf 118759604682840)) (node (lf 127005875298467) (lf 50033282596890) (lf 7379535399074901999670) (lf 127005875298467)) (node (lf 434226) (lf 69826572574823) (lf 136353133035596) (lf 434226))) (node (node (lf 112710479126669) (lf 126457663250626) (lf 3293455) (lf 972878684514615316)) (node (lf 1286173) (lf 132505178595529) (lf 1785946) (lf 999913473465630800)) (node (lf 1053937981860438178) (lf 15772459235) (lf 139650191573046) (lf 1053937981860438178)) (node (lf 9076653869361651925142) (lf 62129856913457) (lf 8855491114249139077204) (lf 9076653869361651925142))) (node (node (lf 9731940489) (lf 14564335817) (lf 3318163) (lf 972878685319921696)) (node (lf 6375596055) (lf 14295916691) (lf 98967589650476) (lf 6375596055)) (node (lf 11879702699) (lf 61029942616135) (lf 136351925076026) (lf 11879702699)) (node (lf 104466155454618) (lf 2023603) (lf 128658296356966) (lf 104466155454618))) (node (node (lf 12013723795) (lf 1053962173263995074) (lf 100067638165556) (lf 999895881279586352)) (node (lf 1417379) (lf 6375923735) (lf 8486403092794760036404) (lf 1417379)) (node (lf 1080961229026328720) (lf 66527500755017) (lf 139651399532616) (lf 1080961229026328720)) (node (lf 1630403) (lf 16712130791) (lf 9150666049822886068324) (lf 1630403)))) (node (node (node (lf 1409359877) (lf 125358017413314) (lf 2040049) (lf 936823496263729160)) (node (lf 1237138) (lf 16040730831) (lf 1638472) (lf 130854232637544)) (node (lf 1368201) (lf 120410617757850) (lf 9150422830154240180278) (lf 1368201)) (node (lf 101167217918100) (lf 132507192090831) (lf 9150611993433217990732) (lf 101167217918100))) (node (node (lf 112161730035853) (lf 44535120453641) (lf 3244315) (lf 7674593214670058078230)) (node (lf 18143888187405) (lf 132505178546321) (lf 1966192) (lf 18143888187405)) (node (lf 26941055131661) (lf 15504007363) (lf 9371972910223507357750) (lf 26941055131661)) (node (lf 12416639157) (lf 16175194321) (lf 9372062998708729348180) (lf 12416639157))) (node (node (lf 10805715081) (lf 1663051) (lf 3187075) (lf 999900283486847014)) (node (lf 1319068) (lf 1744981) (lf 112161729380396) (lf 1319068)) (node (lf 11745452199) (lf 131407143526567) (lf 8855473085556978401338) (lf 11745452199)) (node (lf 8523341883) (lf 135255098540210) (lf 131957099724906) (lf 8523341883))) (node (node (lf 7748434236364146507923) (lf 5369339978) (lf 136351522422836) (lf 1071961177267748926)) (node (lf 1482925) (lf 8120901717) (lf 9150539922645040398388) (lf 1482925)) (node (lf 3959873587) (lf 66528037642313) (lf 8634112164368642523208) (lf 3959873587)) (node (lf 13624729795) (lf 16577781943) (lf 9150666050922397696102) (lf 13624729795)))) (node (node (node (lf 145140366778372) (lf 1630279) (lf 3318163) (lf 7010483400919983849484)) (node (lf 102814874558611) (lf 14966972615) (lf 131954818023496) (lf 7969930293024530235454)) (node (lf 1400875) (lf 17047478490) (lf 116560447045686) (lf 1400875)) (node (lf 105015777091763) (lf 131407411994799) (lf 119860995244116) (lf 105015777091763))) (node (node (lf 1695919) (lf 57730333810761) (lf 3227943) (lf 7305766419586253045782)) (node (lf 87971467575436) (lf 1080978823360086160) (lf 131956697071716) (lf 87971467575436)) (node (lf 11879686285) (lf 8634112179769926238370) (lf 9372062982216054931510) (lf 11879686285)) (node (lf 136351858475188) (lf 974947) (lf 131956025983066) (lf 136351858475188))) (node (node (lf 1204243) (lf 120410282221763) (lf 1277980) (lf 8191210146121038413866)) (node (lf 1400995) (lf 5704925204) (lf 9150611975841031946284) (lf 1400995)) (node (lf 16040452263) (lf 1071983720075411622) (lf 112163608428616) (lf 16040452263)) (node (lf 105015911309487) (lf 991351) (lf 139654083887216) (lf 105015911309487))) (node (node (lf 10182981046450943836164) (lf 13758980237) (lf 1490998) (lf 108864000032838)) (node (lf 1324087980348203042) (lf 136354006204616) (lf 128654940913716) (lf 1324087980348203042)) (node (lf 12148170899) (lf 131407411962027) (lf 8855491107652069310536) (lf 12148170899)) (node (lf 15235375299) (lf 66528373178456) (lf 9372063010803357253738) (lf 15235375299))))))
set_option maxRecDepth 524288 in
private def p12704 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbe42b4473786360b1239ac02502391cce17c84028e5716142fc83690be10ace1598040878f0f1c0c7472387ce076420646ed811a030235fc10d016d1ade008808c8b5f074c206405b80b60afa185c31b0615169e2d385ae8d5b0fbc1ad45a7871e169a2bcc38d072215e2355c38d072217422d4c38d072216a22d6c52904770c6c0e14233847608ca2bfc38b0b590906120857e8d530bdc31a42db87860b620c8c38f0db9055e03e845e826b03940ab8134828b0b6c1e38190800305140004429819210a2353c0650dd9033e1b380ce8207052c081466186ce1caa322c06d012d18ae1b287228c270dfc309461982ae1afa2fdc5fb0069185e0f8826c825f04bc01f826c86ab0d54001460f81460c4c1ea81d08bf700ec01e812f002609b22bec2a302b601022bdc0a3088915de1f2840a8aeb0f4c1b0400582f6073a001c00300090fa61f483df07ca17ea226c31b089915ce1b9836d06ee179a2b8c2410afa0e2c2c04241871e0e342bb423b8476183a09ec1d1027a1662119c23b0c2e08cc30c423b84760902228c36506e60dc42bd444b8aea15cc2b8444585960c4a21dc3d70dd2108e19c80148583039416043a3867609841c0401b802e006a1d0c0dd02210d8e1d0803f0745033e1ee8400808f033c049401d8032011c00e435f82421ada16ec38f03b21b7211dc23b047a08dc3564245829211420a1c0a302850906122824104861aaa122c6a7048a1aa205bc36307960d7a00ec0b700390b161ed840a80ff098c1c0402d83ae1b6a00ec02d084601fa005c2c505b9000e00580030039109611b867c84d7104c19041c383b21b4a080c32d06c100160028100828706040e74123809e0092015c03d01b1001e0f8826a8003070c09b802b013a00040038122805710ec21c8445084a112c001802a8247050c091462983fe0f5a1c9c07101290c9619283928c3f025c0da43ff87ba0ffa30ec371077f0d141df84008c370f0c1a3442f840a005220ec1d903d9076e0bb81db01d90df60ed8660864b107421740b5864a0d12059c325024209641be40b1816602c431580b50c3d02ce3228629016e1872058c0b10166186a398c6e301251cbe1c886dc81db04840e240eb81d603b41eb472d81be04b2395c37506e215e22b9c36b06de0d9c2b94729864a0d1a213c16703d5048e09b802b084e048a0acc1590081006e026801a869f0fdc1eb4223851a0d3c111472780da0252114c299045109ee014827a80a7014c01a466182420e3433047258062030a391c32306891c8603380a68e3f0e34206471d837206ba38dc15903cd1c6615183a6845307dc11443c5878a0d1a02ac055006909fe13f871783e2085238ac2cb05cd1c4e0f982148e2303cc00a470f824e0742386c32f07011c2e13183108e13028c189470787b6100a382c15903c9192616583108c6b0f7c20141c985ee100a0bac175039118ce06f812e861f0b1c18741dd83de0924113410383860772068c0d1018e040a068c0d10c66033c32440d1819a032406886348207032c0648642803b088c081801c8dcf0cd41c04443867a1b9a092c295064103fe06d814903860494221842d01fd0cfe19f83d681ff066c07f41fb83f607e41eb4429829610a21ddc3bb02dd1c0e19183468e03070c064809c8dff0e9c1d28335070d1bf61cb80408df706a40d383d68df30a7c11746f7853e08b2218c32f070d108e218842285270a4c0f782268deb07bc10a41c782ee071a379c0f100291bc60f7822e8ddf038c07e46ed801e01bc0cb80fc8dd7015414080348dd307d40f983d68dc305cc0c742bb80b60aea22ac2a704ed06ce16382d8835706ac1e781b288a7014406c444f818a1b82119c241046510c622a8430883b113c229400d883a0032367c1f70d9d1b9e19d80148dcb019404a46e180c2024a2c9c011043511660ad83a888af09d42c9444d85921b02081c435084100e6081803881ff052407f42b5856a010220dc6e10201040e20d8102888b113c222444780ca025a215c447089e10ea214c1c3007210ac04e42a980720aa422684288897070c091444182a6079221fc1d703d5109e222844f084d10be2178038887b05d40c7442d88aa10fa20fc05b01b1106e216843e800b10f4220841b083e108422580050039114606d8100885b11542164005800a088a219c457086510e622884388893091c10b443588ae1122215c43508b210aa371c43308ae1082370c4410072107c21740ff81b603fa36fc3db08191b761f1840c81d30f6c20040e781ce03a41eb46db87b6103a36cc179032d1b5e0f286d5807e0c82369c3e7081d1b461eb8615801e004419f461381da056c09742c182ae04ba15cc2b9007a0b02308c2f50b3b0b1416c459b80220852070c0e101be07422ccc1cf03a2037c2cac159025d164e2c9859506ca0dc42cd45958b3a0d9c2cc45938b2e16541b585928c1f183c30a82350c21183e11986170472183a119c23f0466184a071c0e101c60f5a367c299044d1b3603582d48d970fbc20346c980ca022a226c45708991b160f886c48d8f0a4c12381ef0451016602c825100491b1613e829104d51b0e07a80148d83096418546bf81ca04b235ec259061d1aee1f084028d730b3416780148783100c1e0818e876b059c1da46b782ee07540e246b581ca055c08846b385f21462358c2a70b1d) (ReplayFast.packedGroup 6 0x9c20985db0b7a02f42d6420f801e16ba05ec17b07e206e405e809f012e06c406ec0dd03831ba400a41b38d5606cc2ef413b810e065a07ac41302720f5407a41398146157c384410780ae030a07ac0a30b31032e15582b2817b16540e8800f00260b54075407b811a02f200cc2f5092d003603d8019001a104c0518139020e070410283d50abd01ee0068027814605ec2cc400d801a03ec2098018801b04ec00680fb09f50036006820f0272003409d80fb09ea0b1c065400d804e01ec006817b0b32027c10486c2804f04ec09c807b082e082407a850509fe13d426784fb0a021dcc04d830f04ae009a03dc259027604e427985870b2216240bd82c70662026c03d4259827209642d085a5089a167a12cc2590c22158a12cc2c704b20bd416c42598ad21ccc2b7413b831a04ea0e0c0a3003204e419981c10ea508fe1c68722840b074438d81ce82770064209813a83830b4c397417183c2187a09dc13b02e216620d9c38b0ba9061e0e185288277028c04d81390a3a061c0d981c1027612ba0e0c5910e8a170a0d9c59f0b0e0b2435e41878b4216f409d85da804f0e340b3802682770b1c03d402787660a9414180270275056601e8320825f0e341f3840a81c30a6c1364019801a028c00c800d0a3a0382083c0a3025e0c52070c13901461c5c3898316801b0034281800d02721aa427a40cb86ee026c00cc599030e0624217400d8a3a003400c85c0813b041c1b04019803204e43ba809b0c1e0dea00cc0190bb20b1c2c787330bc1006609c85a2801b003409c86a90b3d003628e800d0d52006203dc31b0619006609c85870272168410285d101c2026c1e386bc801b003409c84ed003213dc0d984fc8033003409c815909da00640d984e88033003409c815909da1aec273400d82b2147409c800d0032148c2ec841508a9006609c85870b46147c2b0859f0b420f8412c8403047e1002006c1390e7202bc0e085230a5a163c2f087710b8217643ba817307ce1b041e4825904f21dbc065832b0652006403d809d08720032291c5230dc21db2291c6bb0366148a39cc5870b46147c2d285610b3e168412c83e10ece100a0acc51d02b21ce23bac58f0ee2170435e85d88e73060439c433186621652028c0bd0182014401a47398272163c3b885c10bb21ce435e4745858e1af2198c0130429056628e8775027205641fa81810e260f5c19887448eeb1de409c87750eed1de609c851d0ef216942c385610b3e16843838259047d1de607485a4869f0cb41a747778ade170c17d81b28eeb15ec3834773841203842e8433387a60ccc2ca472f811a114a2d8c5b70b621cbc2d547718b820b1c2d1476f85be168a276c50309da0bec27a476d8a3e0bec28c476b84e20a0a2bdc57b05ee13ba3a2c0df0ba115ee2d182f90ac1147610480f30ba113be17a856c87bb0f6c1f083dd0a7509de04b81aa8273082c09c80f581ea174209cc213042214742778415027213ec27984ff0a0209dc276451d859615ec051831705361472277c213027213ba39cc09b0b311cce18d86c08aef0d841ad810b074913be27d84f309fe1134282437789f613cc35e84fe863b0ddc2774139827215dc165857b01460c7428e83168aef04e420985768ddb162c0e745778426084409c84150aee1154359c58d0c6917462c580150b5f027c2ca458d85f2125a22ac4550b81162e0c38189002915de2bb85d888a702f422980c08aef0c2c2b441398272159e165857b0146157e18b829b06411476109861688ab17742c7856d04ef096422a41398272176c2e18213042216442b7825904ee0a9c2ef84170bc20c2e1ef8732827304e428e830b0b7e0e3410885630e8a17042af87230a45157e1f285af0c3d0c2e28e81390abe084c185455f871a0c6c2bb430b8b1a0964185451d827216f428e85d907ca0c6c0e1840f0ba214a228ec5d704221d142b44139882e04e42e0820b0422158c2b385bb0ed61b84291413984261ce420b813904b2163c10582110abe159c2c5876b0dc214722b3c36f01d104e620b813906f60844383818f02e61aca09cc41702721bb410582110ed504e610582110ed604e42b3476b83020cb41fb83d70d72043c3b4c36106ba089e15082268acf162c2b387070ecf03a411fc23f04ed1ce620b85d90e0e084439c45d183a6187a185c5bf0bbe04e42e8832d061608ec295430b83020fdc1eb82c30615187e1f88181039a073c160809f0c3d183e0c081e1039d05660c081e1039904be3078159025d1d961ef84008ec71b84294476187520ef23afc3f706720f5a2cac1d10b2a073a3aec3f703cd1d6e0f882168eb31c1c20183dd0ba91d5e36780b68eab07640f5475383020fc41eb4327864e07aa3a8c1e703990f161e2818e8ddb178409c85d282b31d4412d81588c5306042fdc3f703610e461fb875286f71b8429641598146183c18983d5039e056401786ec864f05941de41fd83fa18a209cc32707220dea097c12f0bf6028c3764029805204e2097c00f002204ba0b8c171031d0ffe1b383fe8ea704341b0429185221cea3a8c2d3014a0c4a3a7c2910c2d1d360fb829904d91d2e1ed83e70a5913a635d84e881df03bc00a474987f20f5a3a3c6b905ce07c404180148e8b0ddc074474387ca0c6c207474187e206ec203473f83e2005239ec20d06091cee14e83bc8e73)) (q (ReplayFast.packedGroup 6 0x7fc070406382f204ea02ac33506b901361348310808719540cd8672800f0f4c1e581b0800700ec01e83a4800303ec07c800304260d2c000800301e6082400a82d301420c5c12d8321029d000604f8043013e03cc0008133000e000c104801500be0c1c0578055069a0c7c02781bf03c6191c32d868d0ce61c0421b842d048a1954089811704de19943038683009a09e202ac0f3000e000c104801500aa0194229405580060824115831f013e03cc0008007002a0c1c02a837b00c61b34229406d835e04540da4063863e0c1c03b807900c6041c1eb406387ae0f6403180bf0929018e18380f302660c7c0b98063076603640f484030751018e18f830702c501560df80548003001c0798003013e0de428684f304fa09740a4812d0af608a4001827d01e6082400a8307015e0c7c000807100ca01bc1eb8749034a06a40cc86470d1e196c339868d0d0a19ec31780c900c608d418a400181e6000c1838209002a09fc036837b00021b34060400187ae01dc1ec8079063e09fc18380af008207940b680d10002062c201849480db06fc0f181110c8e196c339863b01fe1952003c09f000e010e27682ab087a0bea003c09f01e6001c0018209002a01d4039806d01360c1c021813107b20f5a021c31f01e604cc0b4834d009e06fc0f1865b0ce618ec3468409029603341eb8227073a0d641cd867b0caa010414580db0086106a0b4c31f01e604cc04d874902ea058c20881e502ba05a439a81a307ad058e0b9816282eb0e2418682c502e9058e1de8163055905ce08c8270800f03cc001809f0412005403383070a1a13cc13e8229029215ec09683830712001c251870702e615120b1c409022a058a143c169073a0ef213cc2890851062e38383a88263100c098414982d20e641de409f800603cc0068209013e098c13c82d30029027e00680030412084c183832f01e610ac2c58015013e0744229812900ca01a42bd831f0eba08ac1fc81078346015631d867b05de1a32001c0f90005013e1fb810d0ed1012602780348003189c331866b0c961a8c0248000800f08cc0128123020d000e001820b01e60ce4001820b031603cc1718007052a13a2003c511000e143402a838900060b9417182f3065a014404d80ad00e60f5c1a783d908060ccc098405580060b940c583bd00aa107c061400781e6000c10583390316000c288800705ca05220b9c1d7065505260a480c3056a00ec0b94007841603cc0038339002a0b941f2418b8006082c0c580830e2109c608981aa842b0f4c1e581ae831705b40b9c03501b2030a0a4c03500aa1342098c3e7065102fe1f484028007166c28884f702e601140018131007a0ecc1de86eb057602fc056829504e104c601a80d90a1d000e288816d09fa00d40988002808b0cb408686f50a3d000e08d81130232085438b81ef05fe15ec347867b0cb6188430386830caa0a1c11e8353008a052400141738b361c4c288834b01e6062c1eb83d90af605cc28e451f87ee0d820b9c70702e6140a28ec4030bc1144607985110416139a28bc58d0e0d144610a81ef0a2e00d4375804f060e144228bc00d0e2e1c3410a81ef076e143c18380d900ae144611984a30af61c1c25044e789ce0052287c0c3017e019c04642b580560aec3b042ad855a0ad2272c185015910ae00a809f0dd9037e1ca8382800f13cc215800701be1392286c32f072a13cc1c185018c321d5a27fc41101b113461d983bc852302b405f42718e260c44148861684df07c41378271055a1cea159c1d903ae13420a7c0a1056504c60a7813089fb0ee438b870c89f705ec0cb44f78e2e13ca0bac493098a11dc236812102e90bee2a182fb0a91139601f812c88570cbc1c18387072e001a0c7c097036105ce0c7843d02e6145a1d4c31b0b81040e0b083a880c7018c380842b02050f9e1f384e489eb15740ea853e89e70cbc386838701be0f220f4c6530d4607a433544098ce61a34204869089df0b4c05084e901c20c5a274c31301420052273c083013e114a267c3f706f60f5a24ac2e10b6d11560eb850e862b075c18a444d83ae152a21cc1b1084701c41eb4411807607921f3c5ff02421572121c2350486180a1f2c0a100a10f261c3839902590f1e040801482fb05f40bf801486f7060c1bd43b3807600f41d4437b830a005214ac32105460a541de437785960c5c05c871486670ccc20643398d72005404182e686671c8c198c1d70a210cae36e85d2865315740ba850c862b0c6c2a0430f83aa1252186c31b095d0bd60ec81d70a2d0b561f882d480d301a403583d685ab06140d642c783ae0642159c2d306250a7e14f8254855713bc256427981460c5a12cc03b03cd095e0f7822a816b0da42fb402786ca02d2006c027001a12ca013c02702f61ca427f81810ec508fe19b8422804f0f14013409d86720272107c0a3039d03d617b84a8804f083c013872901e9061e17b85a481eb13fc07a808701e21bcc35c82e704060c120b8c3f7021a0cdc112836081eb12a435484b9004f003401384170b9203d42dc81870a4a009c00685c702e217341c6861f06360f940e98410827706e409d4187804e003420b85c90b8e104c05ec23f0b99009e394802709fe03d42de86e10a5205c42ed861f03a61d0a013c7290826176c0bd80270b7a02f40438197063606e40c340bd8e52) (q (ReplayFast.packedGroup 6 0xa1c10881a080a704fc029416582ca12da143c3fb01ea1aea142c371096509fe1c685e884e30f3404e86b884b70a5c1d2424b86ce090e12d8270843f0c6c2dd4189896a0d9c1c94077831201da0fdc087032e07b6101817c83bf03c41e381d782fa065a0b2c41507f600b40ef80f5097611fc0b281d683bf1c1c25d41d783861c8c18c8389077a09fc18641cd83ce05ec31981cc808301041de41d3882a00020d0c1d307c20c2c0d0840283a70c2c016847a83430fec1d840918486181411e8678808b076c2a8402d83a600b41088045005a024407d858d0341024620a8090809f0d2c027406d8c8a01b20b7c03d02dd06861e081a083a70fec07a8634835b01a404541a183420dac18e41a189e20dbc285419f807600fc15e4091805a0244108819f07f603d43ac419f812200b41fd830f01f60d3c16180f505b21c1c1e084f8812301142c687070ade0dbc2ea404f85c60f5a022c02d07ee0cb4022820b01221da2022c02d008a00b41968209009d063630a8068805b00b4259403382b200ca016c367005a12d20c5c203067105d61da85b882e3111414d810f859605a2048c10f0d72133a020c2af056e010203ac1df008101c6169831080730bdc238402d889210540168517097500b6016844908e604341fb8179036e07ec0c581ac805b1acc31a84bb07f603d41fe82f300e2063422483f7021a01541d5817103a6067c0d081d708be00b40ba82cb0e2a08341eb8075011100b60e984bb07f603d436b848b03da08c4086834d0332034c06a8091087e00b420684af028e0bac147828504fe00e431b41d7851a05d618686da82e30fdc086805504620d341d5819902e2117c0ba848b030210da0bac1d703da075c06980d5087e112c016840d028e12bc18c828f050a09fc01c865882e304341fb8175051a122c186802c80e30fec08683f709761c1c17980f502e201c40d8417182e20dea0c5c44103ca07dc1ce828704961afa048c31b0592043439b840f0712074c35f818b043e0244178444b863600b2224c4b306e212da21cc08500290e4e17b84aa862b06dc0aac1550361054e1fb815282ab025c03286d882a7054c0aa831482eb06040ba81ce828707840a1428d85960e4c1068203002a133c19a828c886f073c322818a83f703dc0c083f7021a06c435386f3047e07ec28f442d8b3213ec215c067011505960b287548847108c2b6442984d20e02211c51907621aea1f9c31b0ac50ea604383af05cd07fe1d481d503fe146a002c1e107e6191400243df882a0f7a20fc6b905cd101604384fa87bf104c20283df0ac90fa60f781c887bf0fa41ef4405876210142b6441b8eb61922204c64508a50cae0aa832a87e705ec1f681e10e390fa61b8856a852b081c14a426784ce0c821f3c2a306410136169804d00290a5610b80a1014a0a5203ac0a500e90eee07886f306760eea037c06f012d0bb617686428087010c31d420f82f6083a1f2c2ed0c810f7e2b683730bb903ae1c0838702b603aa1e5c0bb001a02b209ac38102690bb617682ef05d61a62176c69b05da1a8a09ac13502810eee1eb82d385a60b4400a426f865e09bc1944127824e05020e5c1b30bad01de05282d300ed029e0e580a6876b0c6c2e643b383c619c21d8c58d0ad90ebe16682cf0de50ba617482eb0c7d0eb61e783d306b900ce0198282875307fc2a3439f82c20792137c39f0dcd02d605a868e80fb12b4233807d08ed097612e826e874301cc05541b584be06d2146c00f09dd017602e828c8737061421c439383061d7a1acc3a102390be61e583d305f10d56041823e86a707bc22443418de20952038c09700ca01c4173433d87261b94173433385460e92198c373076909fe13f86488657057c08e411182221ad40e6426384c605a4169808a86530e1c1c0815b074d006600c84a882bb0b9417f411182ba044218ac22f06b90c3e0c28183085d0bfe35b82188207116408181cc85f7019c05441b983721b6217cc1fb04550bd60be83d685170ea42f040b5851615cc05a837506de179205ac5730bde0d042b980b4858b004c096813302b60e8a15dc3990df90ad614d804085670acc35783af0cd10ace1d683b10cdd03d607a84b88557060427242a98c8a0c141f881ae81b71c3406d838085330f3414c82a90e0e0bcc17382ab010e12cc1e2847285570be4108849685530f6407a8402853b093c173429987e612ea14ac015067a04ac149c263070d08be1e983cb035908a611481d9045d0a360aa83ba8517112c33084510b050a261b183a7053a0e1a111c23d044501be0378422850b0a14154427f84fa1d3a13cc08b0db103b60bb80ec84e315640ea853a84df14dc0ea855484bb07640eb851284b707640eb8514848b0acc26981d509a908be187822986621222113c2f509e901561ca8054814f01cc05341ff83b211520fbc10d023907a60db86d883930f3c2ba41bf822a02da0dac01105a206a60538316834b11bc23e807d08b5068e18684ba83170fdc0da41758c8a06d20b9c1b10872025a0b4c721062d058e1ef81c9042212a20a5c2310b19037e19a80de8277019c035831282630e543734107851a0d5207fc069011103ae075812c81b707d410b40d180220222064c247052502fe008821680af015c06c40af853207dc11740a184c60c5a04fc0870db101d61e88313062e) (ReplayFast.packedGroup 6 0x5f200cc001004e010c1d1804901ee08240eb820102b604bc022818d00320dcc1b485f509c2155c29c81db0bf101160298044825f078c33b408780560c8200cc05100320902029c27f02a614ca028c12f0b52169a024c00100860e8c0d084b9066e07bc356404383de03dc021800102be01440088013085e078c0998049068e1ca419185ce80a3057c0088013008610bc0fa81a100021ab41ad822701ee0f6418a838b06f901261878044808703ec013800103e207d40c881f30022087404380f700a2010c0618049006a014c01d835883231ab420c415f800203ae19d81f107010006013800103bd02a618086ca800307bc0138001032202a420b83b70506075c0ef820101d6108a09bc61b05b103ae0918307046502a601381df004e00040c8841901520d8c36582c904020c02054c1df002607d407b80a8815b077c19d8003858a0d3a000c001082e000407d8191004e02b40fd821b0b26004c0f981f501ee04dc07b83ef06c210ec0af861901d6064c37f8003066600ac01a8311079504de1b18329007e0a22056c0fb0322009c10e8217017e021c1d781f501ee065c02883cf0086030c01a80eb0005017601d803d074d010e01580ad06420c42000c0f7004e06a41d481910086000402e804904a203c407d811b0436071c0d08133044e03d40f182450cce189409b865c838f0cec151405d804e06a40218001076e0952000c3a900020872021c02703520ea40c8824300ba012412880fb022e086c0fa80f503c6010c0e3869d0d3e1a9422b8624838f07b40e64043804e0ea40f181c906c202640cb83d9008601e420181c6848b078c122869d0d3e189413a84d680bb064412a816f033e017412d872d06ae0e1a121c02703520ea40ffc0fb043907361a4825c838f0b84290416f86560e9c0b783588353009c18281fb0605064601381f103bd05fe113840c82fb0364148412f8b6a15fc2d941218e4614b202ec0b700ba047205ec395073a0732058c5530bde17cc16385e681530e1c17b838081371ac42b6404d87fe090a01bc3830de5009e026819103fe03dc1258197082e0abc07d80f701e204cc0bf83d3079e0f540f1822901ae04840da81a902fa00dc3a682650aee02a405e80b10136071c248848f004e1232058c31301620c640978462824308a409082b708f10abe1e983cf07aa078c11480d701d605f41c68269006e0e84058845e849703dc078804d0116092c099848b0452048409d831909761b4c23f41218452078c18f81a308d60adc32f81210905092e026808b03fe092c20b8229015208a415b813b06320aba15bc1a3055f1b4c25d424b87de0cd40d641ff809a06440ff4189831210020ffc24b009a08a40f181fe8497013418141ff81ea19ca0f6c25d0496089a026c0f1009a07b40cb8203087106460bd84fb08560812054c48509020644244404d81ee013405481ff02f610b20ffc0a9009a07fc15b8197079e101c0d082ae856f022c07d82b6855f15ec0f182270ce507fe18080a9809a068405480ab882e12e2054c04d015605ec27d81cd01e203ec0428439007e02a410383210835056e12e81ff02b60d22055c0f1057a004407d804d01560abc103871507490abe00880f101f6078c11482ae815703c415e80110d7203ec1728207006e02ac39f81a8855f0ec436582af0e7e081c08782b9054e0c7c1c943b1834212e21c9c1a30d41013607b804c871b05ec0be82c50719056e121836904b9013607d80f1009a056a198c0df02620e54280404d809a105c07882bd040e0cec35c80fb066205ec1eb83f90eb604c2198c04d082e03c415e86b907060cc2151c3c90701013607882bd0d720e4c0bd801106760ec4134804d06420a8c1c043b1802202a21c9c0fb070600441c98207074b00dc055438380220e0a1c9c33b03260e4c1eb83d90452068c20784ba8663078c186830504520e92054c0a9040902ae11481e301ae02ac23580b108ba119423082a706610e9618f81a30d4502ce26284b10926130425380b308d90e4e134810e871b0f4c1a7817c87171c7c2ec41b5836a005210fc21f05350e0e13481a886fb17fc39485f286df03d41b5c30306870c7c1a1434f84c20e1a1a6c34d0bb909fe1c5827e869b172c31585d28697157c189434385161a3218ec4b306ca12d210fc21f06ca05d210fc21f0ba90a260968288862b138c2fe855b0a7a076c3004045808a1372187c5250a9a171c26c837d0b99011629a85f1008a17aa15bc0110431075e04381d6854f12dc15384a4816b0c3405a42af856e12720c6c2af03190af60be82bc861b163425c430b83461a4a0adc21d043207c41d1801106760e1c0ad812d011613ea144c28907050bde0ad812c85e3110c1c1419b8cea18f40cd865685d70044045412f88b611a4097846485b70fcc2b742af8ae20aba15bc2b7093d08de08a87688123024411b42c985ca075e10381d68587084c15c42378c161a2411b867e857b10e40cb42b78936009c24c42af8af2161214dc5df063616fa146c4250d0d09b6364819684830b6c1a1418d8482160205ec0bd097d054e2f585e305ba17b20a8c18d011505360a88152820f05340834171821e09b43908170850f1ba410d428581e2065420f416587ee05920aac10d02a9068609f876482cb043418a413f805a11fc0b2813f050902f605e84bc827f)))) (q (q (ReplayFast.packedGroup 6 0x1a52009c00d002600bc0908003037a0134097402f80060fc40de82e5080d00a617e87408027000c0dc800d8006104c01a40038006042c0db86d901ee05ec00080e10026077c00683a304c20e5c1db8283017200bc03a4013821606dc00180f701c2105400080f10db205ec01480450b320b4c03386f304be004a014c10b036e038400080f10db2010407a803b082a022c181842b00d602841a1400380660004014803b008600d407b81e900f202040788003006d0216169825f062e0c4405c81250505010e07b8029008607a404083f502f203c40e04043807602f407b800100521054019803b015a0c0c26380f508da03ec076811902ce19b2019c001008600a60198103007602140148079006f03d4264800b006d02160198103006a06dc000803b005203d4131836a809308842504033800203c40148085036a040c000820d006a06dc01d830d060a0d0a014c10303d200d2011c0f7082a06dc01d84c7016e136a000c0eb005200cc0bd840501f6008c0248133000101262098023806603dc014800d01d601240148033080a00ec011836e809300cc0bd80490215014e14f8340806f11342d8403381d600ec0198121000205e407d81e900f200dc20b80f50016168a01bc079026602c2019c02901d6027c01a8413005203ac0fd8032805300dc075817b01ee00a42cc84fb085600ec055803701d605ec090800101e213ec20c83f100a500a607580db082e00dc07d80b3007605ec07b84fb00f210ac0e8811f0051036e0758121000200dc07880db05a605ec07083f1077602941a540b381d600dc07884fb007602cc25c4103882a038601d810281b7044407580db063e105c07d84b7063a0c2a059c17b010a1ae422183d70ea60fb401a40298252165c266802909bd0136000817907e21d0417e826d036201dc0d740378256044402680eb000205e401b80b3021e03ec0a840b3825601341e68169006e07c40b480e10e420c4a01bc12b0222013407882d3006e05a4133813a815300040bc826d0361013607581110002013409580a901f60fc40a8811101d60004054812b05ca1d02054c03b009a03dc059404d81d60444000817901f60134054813387e20a1a054c03b022203dc07d804d025601e405880f1015102c609480b0825f0c043a0404d807603ac088800102f204ac0428443009a0fc425c412b81d60444095412d820a0424144412b8db20002094c34707860c8c16f85aa821f05c40fe810e816703ec0594121882a03ec209803b0699045631584b48223104c06d410b81f600ec01a84150699040e07d834c81db13041b284c281d706f406dc03b097102f6249846d090e0d7c26240b7884e124c0ea848680db0a9c24b403b81f600ea009c013062100ee036803a80eb01d40e740a98b26086c39f81c680ef04240f240038886000c00a406d805a0d24259405d805a1002029c0850381008e01181de806f03c41698036809b0f5c0b981050d7101261fa860f03c201b2021c73d075100ee01a8415007501061038438806b03ec00081bd008200d40d082270bb2153c29680ed01ee136a01ac0f7000206f402080350086012411384b3092614b40bb81c5023e037c261832307d6067425d840d06a20d12024c04907ba12cc200836709690126114839501be186405b8353064d010e00081bd008600d40248053008208a415885e1009a0e241934053808601241068076809300040de830d0091013626183e302fd01260208001037a108c02485cb0086078c11383050d4a0da425a4049800206f421184b302960dd40208043000206f40f1804d060a1a92021c0350082037c19882b102921cb2020c0f70082017402480fb008501260bd8103007e0122021c05d02f600d41cc875106fe010c0bd87510256010400081bd00a5010e00081bd00ba0e24021804100ed017607d805d0082000401a81bd032a03c408c83bd01521ae414e40a980ee12cc38184c280ef0f740c4840280bb03ec00081bd00ba068402084a1034212cc1a483690985017601a800102f601740ca8119077a01dc362838501b604a4156407780ee1bcc2218428808b0bec2ca404181ee0102021c1210bc1010601a804102f602a4021817b0082011405b82250342000402e81bd032a1bcc03b84c90e9602f2054c39d0091010e00081bd00860c141424043800206f402081a10af612b407d8042808300d400080df072a04a402080a8817b0a2c20781d90a59010608c80408153000401a8395026204543ab405d8e4e0812029c6b90e9101263198750808b042c1608750808704dc260403b896e1874259402585ca009201ac001037a1062019c3050751009e32481a2804b0bac10c4013824a00ca000c0270002077c07b800d002603aa011c0a305a209a418b4019807e079a009c013082e0e24013800103be05ec27d86e501f603c401181110032083c37483d900760c7c01a80248077102c01ac21f069205d2012c19b0a5d008e00980270002077c0bd83ef0dd1004e00080f7004e003420c8013017a0e6415d802302da0d62009c027000203dc2028013082e02a402e802502dd00660b081e6802700040bd802701ee003407881df083202f4088801304c20edc1dc8283005e1cd2009c001004e10140ff4001804e077c0138019082e00041d880f70022004c1d181c705e209a4096803b006a) (ReplayFast.packedGroup 6 0xd601a808101060d943a085268107020401a808304221d042924083810200d41d580370572084c3a08530810300d41d582fd006e01ac15c8213005214c201ac3ab006a00dc03582b90426171201ac6c7049e0844209803506ca02042ea404380860b9a040c41307560664106819f03ce06640ec81c3063201fe19e800a806b104c3708001006a0b74283404d80be0134008401f8462007a010c231004101f611a849680f308f424b40778472125a038c221092d01ae1b9849680cf0c5c2574065814a12ba031c0a3095d003e20b800e802300442e54061802212e202fc0110ba50176008858e80ab004426d405180221772026c369092d011e0a784ae80870b2c25740118d66058c00884b280770c442574039888a12ba01bc36d092d00d60008508806312a40ab8472805b006419040118072033c018802d00861754008861d0bbd00b60168001008e122a016c3db005a017401b402d8002010c018856701d200b41b3837108e600d4008803a806b0a6c0e1852a806300040218031030e0f04021850500630fec01a80310e0d00d601a80498dc211fa021c00108e610541df802d0085011e21e8472808b06cc2e74029837600040148002801f03cc0dd83f1065e03e4050812d001e07c4042402f882600ba020c1bb014100fe01f82fd097100fe17986348073010401b40318072140a017c3630d2d00ae13e82b88017002c1f2402585ca0232011c309063d007619683ef046d006e16683cd07a208443b482cf07aa0372009c061008d00461fd83bf027e00b41ba833501be0e54008805506b603942118249031500461ec83bf08060bcc09f80df02621d1c072829900a9003e218802f0e59003625d81d908fd002e17482ec800b00ac02d4003803a00141ef800d082a104c182830d0006020425985dd0016168a006c0050826105405a40058036003400883f70d96003c186834300460144002818100260bfa011c6cb061a0d0c38a862f00e201f2008c00d0021004e03180130dae06aa008c741061a0d0c01280a90cf5003600d8305001a019404d806707e2003c04f804d0022061405f85fb0c8a008c08e87350246016401e876a804704f4220400d8046006c0188123060a01e41f8811b00fe02b40c081270019008e00d83050602008c0ae83f1001e01e420481ab000e06c43a9839b08a61b5c155873f0c91008e00d830500f20c0401183f100c606ac00381b1014e1d4c36b8312804700c406b801b060a01e402283f1001e105c180831f017a081c00a837b05aa02e40d886450e1e10440f2803f02c20afc011404585f208b43a9803f03ca01fa018c30507e2006c03c8032804702cc16d80b08037006c00ec3fb060a163405b401b803a105400e80cb022e105c182830d02d619941a1810d003600c417f810505a6008c041874700ee02ac1bb813480630c34182802501a208ac33d401b86861c54317801b00f9009602484b4803b043405a80cb0826045c086801d057202f40548091092d007608680b5021204143a08025022e0072012c15d00620c040608207008a0aac273806a803b043405a8741004a043405a87410602081c11580d705ae09cc0828045063e125c04880ef00be0a0400e4045816a0fc402282cb01720052059c31f03460a34304401d8346007200dc409016618ec00d80c7018a0334323864f0ce6028c27f40b5860a02d2065c10501f900763188623003a194205ec31f057201b40d1868681730614368406b83ca0aa2001c06b000502de016868e81670c7c0d1868c8163182432886570d2a19f4025810680eb0f3403a401b8c76181c0cc862f0036018439840ad8e0a11040a040ab87ce004a054c6f7015e08ac0fc831081430fc4196810d02020e6c0f7871080ef018c10a8077000d027e1f8800f01f900161fb80048137043403f408b80020144046408587360052040c20d07ee003c18282070d72005402882e680ff0b5413b4067821a019c322834b00f30fc403ac3d107aa05ca038c067088e1022031c64500c5019e08686290bf606ac1cf83ac808b0b2c033870b01420f4c32281af008a1b5a032c3f10d96043419a835d0a3e0a840ee4051830a0194028406b81361772033c70b00fe0a4c0ac857c80c70b2c1a54051821a17ea002c0050bf5013607783e90381003e0078183020a063a021c371008501161658294806f00041e2803680771b842934037877e00dc01d40438dc214aa020c02d077d00ee1b88474806f0d9c0d0800109d600dc20a80010a0900de1d58379099610740ec81eb01a6035436f86db028e0a3c1924035805a03a2019c0010ddd00be01f826e8047050c09c40138e7e01c2006c6e901c60cfa001c2b90d090006000800302f60594088803480170dcc12040038002000c0de83ef082600d40bc8154800b01940c740038002000c088803502f20fdc0aa4003836e008c01a4001800606f4005817b001a0fc400086e903bd0006001800b001a0fc40de80f102f603dc27d80010b32019c0e040018026000c0068417001600141f881bd09f605ec07b80fb000202a40978279035a10ac084811300d607440508613063e032c25b81a3056600ca009c00d000606f4005802f09f5002e00181bd01f60004009800d01ee018c20b83f103d201e407880ad03be104c203836305e60214019800b00a100ce18f8697043e)) (q (ReplayFast.packedGroup 5 0x5412b868100f201f430680590009003e00b80090016003c0c0804e802f00040248472801b12ec022838f0395002e0068011003a002c23f84b705ba12ea005c00b096900560178060801f003c030401380820182006c74100c1002e365806080130fc403040058012015c0308009000a002c00980148017018400680050826002c000806300520bf4021806501110056030841304520eca006c061001a104c0058001007200a4023807a801b0184135806100120014006801384a61d02006c0610826006400686708013018400480050826002c00d82fd0d0e00a402380150332181404b8639004218b400b80130dc6007a010c0010049002603084130012021c326400980c2009c00284130daa005420b81990016006c17e86050d1200040258021084210d4219802b01161adc22387190df218e43458679018a024c0048222805706643168409089e18e2013c061000a104c005801b05fa00a200ac061000a104c005801b05fa0004013802d0ce208a400a808f0c5a12ec0ec81a4802b056400a402780c2001401386790826002c00d82fd0d0e00a4023809505de18e2014c00108e6023c31681570951009e03080050826002c124801b80c21b2c203825500a60f34057803a800b0014342801b0cf201dc344401b84ae0184365800586020014013867900e212d2002c061082e1a2400280288017006c005402780c21b3c37b8413004e1a1a011c1bb00c1005600a802300c6073c1ea8066800b018420b8004803b104c030401b863612ea00ac6d50569002e0118686800b010400d832d07de084c1058211000a0f5c2c5841303c6007403682290ce100160308005082e0202002c061005600d400583ef0192001401e82970d5a08fc1aa829d017e03643928032800b018401580350016001411f8355053a02fc140841700b6030a002c061005600d400583ef06c2039c20b8015000a0f5a00ac203040e0ae2002c015067201cc03482fd000a02fc14080ba806b002c03083ef0d72032404e402b801600ac12382710056093c030800b053a091c1f78417041a080c01b8335006900de17a80fe806b104c365819f04b606fa015c011005312cc03584b68023105c030400b8016017c01482110e060042014c00b00be0a9401b804d00a2084c0e9805d01f2117c13d80548017105c005802903321b1c0428413010600ac092807e805700a401a808100161cac01582e3024a08ec01d4085806a0204005802903b2104c395408384b2006415f400b805200d4363820d049e104c0cc819f03ce049404c800b03b2177a040c211058500a601a8029082e14aa014c74105fa105c15c82130051) (q (ReplayFast.packedGroup 2 0x191409e4009802e00240d5822f00dd001e03a8016800700140068003002e002c01f824d011604341c88409000d00360058001001e00fc254847300160bcc000800c801f0014001c0170002004c001400d80620512002c011000a045425b4005800a12a400582f30b390016259800f001600fc0088363001a) (ReplayFast.packedGroup 1 0x84730092008c00e8003000a005c08681f7029a001c0d5862903c9001e00b8005021a001c00181f70012110437d81a7066a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12704 : (runProg 5 (evenMask 217) (s12704,get4 s12704 0) p12704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h82 h84 h96 h98 h107 h112 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u3 := (R (R (R (R Z4021 u12 12) u48 48) u76 76) u112 112)
  have u67 := (R (R (R (R Z4022 u12 12) u48 48) u76 76) u112 112)
  have u5 := (R (R (R (R Z4023 u12 12) u48 48) u76 76) u112 112)
  have u69 := (R (R (R (R Z4024 u12 12) u48 48) u76 76) u112 112)
  have u32 := (R (R (R (R (R Z4831 u12 12) u48 48) u76 76) u96 96) u112 112)
  have u43 := (R (R (R (R (R Z4869 u12 12) u48 48) u76 76) u107 107) u112 112)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s12704 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u98 Z1739 98),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5872⟩,⟨Z472,(R u98 Z1963 98),(R (R Z4808 u12 12) u76 76),(R Z7753 u28 28)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5400 u48 48) u112 112),(R (R Z940 u3 3) u20 20)⟩,⟨(R u121 Z1274 121),(R (R Z2766 u118 118) u125 125),Z5704,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R u43 Z1773 43),Z3351,(R Z6997 u28 28)⟩,⟨Z632,(R u71 Z2022 71),(R (R Z4847 u12 12) u76 76),Z7788⟩,⟨Z1032,(R (R (R Z2452 u79 79) u107 107) u112 112),Z5471,Z1032⟩,⟨Z1373,Z2872,(R (R Z5770 u48 48) u112 112),Z1373⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1836,Z3505,Z7261⟩,⟨(R (R Z703 u94 94) u110 110),(R Z2082 u112 112),(R (R Z4892 u12 12) u76 76),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2560,Z5524,(R (R Z1126 u94 94) u118 118)⟩,⟨Z1447,(R u57 Z2941 57),(R (R Z5821 u48 48) u112 112),Z1447⟩⟩,⟨⟨(R u1 Z389 1),Z1903,(R (R Z4745 u12 12) u76 76),Z7659⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z5304,(R u82 (R u65 Z845 65) 82)⟩,⟨(R u71 Z1175 71),(R Z2663 u116 116),(R (R Z5665 u48 48) u112 112),(R u71 Z1175 71)⟩,⟨Z1592,(R u57 Z3022 57),(R (R Z5852 u48 48) u112 112),Z1592⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u98 Z1744 98),Z3231,(R Z6845 u28 28)⟩,⟨(R (R Z487 u66 66) u76 76),(R u7 Z1992 7),(R (R Z4812 u12 12) u76 76),(R (R Z7761 u28 28) u116 116)⟩,⟨(R u84 Z948 84),Z2295,Z5407,(R u84 Z948 84)⟩,⟨(R u121 Z1280 121),Z2825,(R (R Z5725 u48 48) u112 112),(R u121 Z1280 121)⟩⟩,⟨⟨Z267,(R Z1814 u67 67),Z3382,Z7059⟩,⟨(R (R Z647 u69 69) u79 79),(R Z2055 u48 48),(R (R (R (R Z4861 u12 12) u48 48) u76 76) u112 112),(R Z7825 u116 116)⟩,⟨Z1064,(R u57 Z2524 57),(R (R Z5490 u48 48) u112 112),Z1064⟩,⟨Z1386,Z2877,Z5780,Z1386⟩⟩,⟨⟨(R u7 Z337 7),(R u98 Z1846 98),Z3642,Z7367⟩,⟨(R u7 Z719 7),(R u57 (R u43 Z2095 43) 57),(R (R Z4903 u12 12) u76 76),(R u7 Z719 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R (R Z2586 u18 18) u34 34) u54 54) u58 58) u178 178),(R (R Z5544 u48 48) u112 112),(R u7 Z1141 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5840 u48 48) u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z421 65),Z1914,(R (R Z4750 u12 12) u76 76),Z7724⟩,⟨(R u65 Z853 65),(R u43 Z2194 43),Z5319,(R u65 Z853 65)⟩,⟨(R u84 Z1215 84),Z2669,(R (R Z5689 u48 48) u112 112),(R u84 Z1215 84)⟩,⟨(R u32 Z1614 32),(R u57 (R u43 Z3032 43) 57),Z5856,(R u32 Z1614 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1752 98),(R (R Z3237 u61 61) u191 191),Z6865⟩,⟨Z493,(R u71 Z2007 71),(R (R Z4823 u12 12) u76 76),(R Z7765 u28 28)⟩,⟨(R Z969 u67 67),(R (R Z2342 u110 110) u125 125),(R (R Z5424 u48 48) u112 112),(R Z969 u67 67)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2836,(R (R Z5737 u48 48) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z293,Z1818,Z3415,(R Z7134 u28 28)⟩,⟨Z653,Z2068,(R (R Z4881 u12 12) u76 76),Z653⟩,⟨(R Z1073 u69 69),(R u121 Z2541 121),Z5494,(R Z1073 u69 69)⟩,⟨Z1391,Z2888,Z5784,Z1391⟩⟩,⟨⟨(R u71 Z362 71),(R u98 Z1857 98),Z3823,(R Z7450 u28 28)⟩,⟨(R u7 Z725 7),(R u121 Z2126 121),Z5208,(R u7 Z725 7)⟩,⟨(R u71 Z1161 71),Z2620,Z5574,(R u71 Z1161 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u121 Z2961 121),(R (R Z5844 u48 48) u112 112),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z1923 u69 69),(R (R Z4789 u12 12) u76 76),(R Z7736 u28 28)⟩,⟨(R u84 (R u82 Z892 82) 84),(R (R u43 Z2215 43) u171 171),Z5360,(R u84 (R u82 Z892 82) 84)⟩,⟨Z1235,Z2677,Z5693,Z1235⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u121 Z3048 121),Z5861,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u98 (R Z1762 u66 66) 98),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z6879 u116 116)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R u71 Z2016 71),(R (R Z4843 u12 12) u76 76),Z7778⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2401,(R (R Z5447 u48 48) u112 112),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1341,Z2855,Z5744,Z1341⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1826,Z3446,(R Z7252 u28 28)⟩,⟨Z683,(R Z2077 u112 112),(R (R (R (R Z4887 u12 12) u48 48) u76 76) u112 112),Z683⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R u121 Z2548 121),Z5500,(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z1424,(R u128 Z2913 128),(R (R Z5817 u48 48) u112 112),Z1424⟩⟩,⟨⟨(R u71 Z367 71),Z1879,Z3868,Z7600⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R Z5292 u48 48) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u71 Z1169 71),Z2657,Z5580,(R u71 Z1169 71)⟩,⟨(R u32 Z1560 32),Z3018,(R (R Z5848 u48 48) u112 112),(R u32 Z1560 32)⟩⟩,⟨⟨Z440,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R Z4799 u12 12) u76 76),(R Z7749 u28 28)⟩,⟨(R u84 (R u82 Z903 82) 84),(R u43 Z2250 43),Z5381,(R u84 (R u82 Z903 82) 84)⟩,⟨(R u121 Z1265 121),Z2719,Z5699,(R u121 Z1265 121)⟩,⟨(R u65 Z1700 65),(R Z3069 u107 107),Z5867,(R u65 Z1700 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u98 Z1740 98),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6841 u28 28)⟩,⟨Z473,(R (R Z1974 u110 110) u118 118),(R (R Z4809 u12 12) u76 76),(R Z7755 u28 28)⟩,⟨(R (R Z942 u3 3) u20 20),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5401 u48 48) u112 112),(R (R Z942 u3 3) u20 20)⟩,⟨(R u121 Z1276 121),(R (R Z2767 u118 118) u125 125),Z5705,(R u121 Z1276 121)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1788 u3 3),Z3375,(R Z6998 u28 28)⟩,⟨Z635,(R u71 Z2023 71),(R (R Z4848 u12 12) u76 76),Z7791⟩,⟨(R Z1044 u5 5),(R u57 Z2509 57),(R (R Z5481 u48 48) u112 112),(R Z1044 u5 5)⟩,⟨Z1374,Z2873,(R (R Z5772 u48 48) u112 112),Z1374⟩⟩,⟨⟨Z334,Z1837,Z3521,Z7262⟩,⟨(R (R Z704 u94 94) u110 110),Z2083,(R (R Z4896 u12 12) u76 76),(R (R Z704 u94 94) u110 110)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R Z5525 u48 48) u112 112),(R u7 Z1132 7)⟩,⟨Z1461,(R u57 Z2945 57),(R (R Z5822 u48 48) u112 112),Z1461⟩⟩,⟨⟨(R u1 Z392 1),Z1905,(R (R Z4747 u12 12) u76 76),Z7682⟩,⟨(R u82 (R u65 Z847 65) 82),(R u98 Z2164 98),Z5310,(R u82 (R u65 Z847 65) 82)⟩,⟨Z1177,(R Z2664 u116 116),(R (R Z5680 u48 48) u112 112),Z1177⟩,⟨(R (R Z1602 u79 79) u96 96),(R u57 Z3029 57),Z5853,(R (R Z1602 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u98 Z1746 98),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z6846 u28 28) u116 116)⟩,⟨(R (R Z488 u66 66) u76 76),(R u7 Z1995 7),(R (R (R (R Z4819 u12 12) u48 48) u76 76) u112 112),(R Z7762 u28 28)⟩,⟨(R u84 Z950 84),(R (R (R Z2316 u46 46) u61 61) u173 173),Z5409,(R u84 Z950 84)⟩,⟨Z1282,Z2826,(R (R Z5733 u48 48) u112 112),Z1282⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z1815 u67 67) u107 107),Z3384,Z7073⟩,⟨(R Z650 u69 69),Z2057,(R (R Z4862 u12 12) u76 76),(R Z7828 u116 116)⟩,⟨Z1067,(R u57 Z2525 57),(R (R Z5491 u48 48) u112 112),Z1067⟩,⟨Z1388,Z2878,Z5781,Z1388⟩⟩,⟨⟨(R u7 Z339 7),Z1851,Z3649,Z7392⟩,⟨(R u7 Z720 7),(R u121 Z2115 121),(R (R Z4945 u48 48) u112 112),(R u7 Z720 7)⟩,⟨(R u7 Z1143 7),(R u98 (R u82 Z2596 82) 98),Z5549,(R u7 Z1143 7)⟩,⟨Z1485,(R u121 Z2955 121),(R (R Z5841 u48 48) u112 112),Z1485⟩⟩,⟨⟨(R u65 Z422 65),(R Z1919 u69 69),(R (R (R (R Z4777 u12 12) u48 48) u76 76) u112 112),Z7727⟩,⟨(R u65 Z854 65),(R u43 Z2196 43),(R (R Z5320 u48 48) u112 112),(R u65 Z854 65)⟩,⟨(R u84 Z1221 84),Z2671,(R (R Z5690 u48 48) u112 112),(R u84 Z1221 84)⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u57 Z3033 57),Z5857,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u98 Z1755 98),(R u128 (R u126 Z3291 126) 128),(R Z6867 u116 116)⟩,⟨(R (R Z514 u3 3) u12 12),(R u71 Z2010 71),(R (R Z4824 u12 12) u76 76),(R (R Z7766 u28 28) u116 116)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2344 u110 110) u125 125),Z5425,(R u84 (R u82 Z997 82) 84)⟩,⟨(R u82 Z1322 82),Z2848,Z5738,(R u82 Z1322 82)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1823,Z3422,Z7179⟩,⟨Z654,Z2069,(R (R (R (R Z4883 u12 12) u48 48) u76 76) u112 112),Z654⟩,⟨(R Z1074 u69 69),(R u121 Z2542 121),Z5495,(R Z1074 u69 69)⟩,⟨Z1392,(R (R (R Z2902 u54 54) u64 64) u184 184),Z5785,Z1392⟩⟩,⟨⟨(R u71 Z363 71),(R u98 Z1859 98),Z3824,Z7483⟩,⟨(R u32 Z761 32),(R u121 Z2128 121),Z5221,(R u32 Z761 32)⟩,⟨(R u71 Z1163 71),Z2623,Z5575,(R u71 Z1163 71)⟩,⟨Z1553,(R u121 Z2962 121),(R (R Z5845 u48 48) u112 112),Z1553⟩⟩,⟨⟨(R u65 Z430 65),Z1924,(R (R (R (R Z4792 u12 12) u48 48) u76 76) u112 112),(R Z7737 u28 28)⟩,⟨(R u84 (R u82 Z894 82) 84),Z2242,(R (R Z5366 u48 48) u112 112),(R u84 (R u82 Z894 82) 84)⟩,⟨(R u57 Z1239 57),Z2678,Z5695,(R u57 Z1239 57)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u121 Z3055 121),Z5862,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u98 (R Z1763 u66 66) 98),Z3318,Z6892⟩,⟨Z599,(R u71 Z2018 71),(R (R Z4844 u12 12) u76 76),Z7779⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u43 Z2413 43),Z5453,(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1358,Z2857,Z5745,Z1358⟩⟩,⟨⟨(R u71 Z321 71),Z1827,Z3447,(R Z7253 u28 28)⟩,⟨(R Z700 u110 110),(R Z2078 u112 112),(R (R (R (R Z4888 u12 12) u48 48) u76 76) u112 112),(R Z700 u110 110)⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R u121 Z2550 121),Z5502,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u84 Z1429 84),Z2914,(R (R Z5818 u48 48) u112 112),(R u84 Z1429 84)⟩⟩,⟨⟨(R u71 Z369 71),Z1899,(R (R Z4736 u12 12) u76 76),(R Z7648 u28 28)⟩,⟨(R u1 Z823 1),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z5296 u48 48) u112 112),(R u1 Z823 1)⟩,⟨(R u71 Z1171 71),(R Z2660 u116 116),Z5584,(R u71 Z1171 71)⟩,⟨Z1566,(R u57 Z3019 57),(R (R Z5849 u48 48) u112 112),Z1566⟩⟩,⟨⟨Z450,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R Z4801 u12 12) u76 76),(R Z7750 u28 28)⟩,⟨(R u84 (R u82 Z905 82) 84),Z2256,(R (R Z5390 u48 48) u112 112),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u121 Z1268 121),(R (R (R Z2740 u54 54) u61 61) u181 181),Z5700,(R u121 Z1268 121)⟩,⟨(R u65 Z1701 65),Z3071,Z5868,(R u65 Z1701 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u98 Z1741 98),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6843 u28 28)⟩,⟨Z476,(R u7 Z1986 7),(R (R Z4810 u12 12) u76 76),(R Z7759 u28 28)⟩,⟨(R u84 Z945 84),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5402 u48 48) u112 112),(R u84 Z945 84)⟩,⟨(R u121 Z1277 121),(R (R Z2769 u118 118) u125 125),Z5706,(R u121 Z1277 121)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1794,Z3376,Z7005⟩,⟨Z644,Z2030,(R (R (R (R Z4852 u12 12) u48 48) u76 76) u112 112),(R Z7792 u116 116)⟩,⟨(R Z1049 u5 5),(R u57 Z2512 57),(R (R Z5488 u48 48) u112 112),(R Z1049 u5 5)⟩,⟨Z1377,Z2875,(R (R Z5773 u48 48) u112 112),Z1377⟩⟩,⟨⟨(R u7 Z335 7),Z1838,Z3524,Z7298⟩,⟨(R u7 Z710 7),(R u57 (R u43 Z2086 43) 57),(R (R Z4899 u12 12) u76 76),(R u7 Z710 7)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z5530,(R u7 Z1137 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R u57 Z2946 57),(R (R Z5838 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z415 65),Z1908,(R (R Z4748 u12 12) u76 76),(R Z7693 u28 28)⟩,⟨(R u65 Z849 65),(R u98 Z2177 98),Z5312,(R u65 Z849 65)⟩,⟨Z1182,Z2667,(R (R Z5687 u48 48) u112 112),Z1182⟩,⟨(R (R Z1603 u79 79) u96 96),(R u57 (R u43 Z3030 43) 57),Z5854,(R (R Z1603 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u98 Z1749 98),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6847 u28 28)⟩,⟨(R (R Z490 u66 66) u76 76),(R u7 Z1996 7),(R (R Z4821 u12 12) u76 76),(R Z7763 u28 28)⟩,⟨(R u84 Z952 84),(R (R (R Z2318 u46 46) u61 61) u173 173),Z5417,(R u84 Z952 84)⟩,⟨Z1288,Z2827,(R (R Z5735 u48 48) u112 112),Z1288⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1816 u67 67) u107 107),Z3385,(R Z7132 u28 28)⟩,⟨(R (R Z651 u69 69) u79 79),Z2059,(R (R Z4866 u12 12) u76 76),(R Z7844 u116 116)⟩,⟨(R Z1070 u69 69),(R u121 Z2535 121),(R (R Z5492 u48 48) u112 112),(R Z1070 u69 69)⟩,⟨Z1389,Z2884,Z5782,Z1389⟩⟩,⟨⟨(R u7 Z340 7),Z1853,Z3689,(R Z7448 u28 28)⟩,⟨(R u7 Z722 7),(R u121 Z2117 121),Z5045,(R u7 Z722 7)⟩,⟨(R u7 Z1148 7),Z2613,(R (R Z5566 u48 48) u112 112),(R u7 Z1148 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u121 Z2956 121),(R (R Z5842 u48 48) u112 112),(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1920 u69 69),(R (R Z4782 u12 12) u76 76),(R Z7728 u116 116)⟩,⟨(R u65 Z856 65),(R u43 Z2198 43),(R (R Z5356 u48 48) u112 112),(R u65 Z856 65)⟩,⟨(R u84 Z1227 84),Z2672,(R (R Z5691 u48 48) u112 112),(R u84 Z1227 84)⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u121 Z3045 121),Z5859,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u98 (R Z1760 u66 66) 98),(R u128 (R u126 Z3292 126) 128),Z6874⟩,⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R u71 Z2012 71),(R (R Z4825 u12 12) u76 76),(R Z7767 u28 28)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2345 u110 110) u125 125),Z5426,(R u84 (R u82 Z998 82) 84)⟩,⟨(R u82 Z1328 82),Z2852,Z5740,(R u82 Z1328 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1824,Z3443,Z7185⟩,⟨Z657,Z2072,(R (R (R (R Z4884 u12 12) u48 48) u76 76) u112 112),Z657⟩,⟨(R Z1075 u69 69),(R u121 Z2544 121),Z5496,(R Z1075 u69 69)⟩,⟨Z1393,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5787,Z1393⟩⟩,⟨⟨(R u71 Z364 71),(R Z1869 u116 116),Z3854,(R Z7593 u28 28)⟩,⟨(R u32 Z772 32),(R Z2131 u107 107),Z5234,(R u32 Z772 32)⟩,⟨(R u71 Z1165 71),Z2632,Z5576,(R u71 Z1165 71)⟩,⟨(R u32 Z1554 32),(R u121 Z2963 121),(R (R Z5846 u48 48) u112 112),(R u32 Z1554 32)⟩⟩,⟨⟨(R u65 Z431 65),Z1928,(R (R Z4796 u12 12) u76 76),(R Z7738 u28 28)⟩,⟨(R u82 Z899 82),(R u43 Z2244 43),(R (R Z5375 u48 48) u112 112),(R u82 Z899 82)⟩,⟨(R u57 Z1242 57),Z2680,Z5696,(R u57 Z1242 57)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u121 Z3057 121),Z5863,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R u98 (R Z1764 u66 66) 98),Z3323,Z6923⟩,⟨(R Z620 u5 5),(R u71 Z2019 71),(R (R Z4845 u12 12) u76 76),Z7783⟩,⟨(R (R u84 Z1021 84) u116 116),Z2441,(R (R Z5457 u48 48) u112 112),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2858,Z5750,(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z322 71),Z1828,Z3498,(R Z7254 u28 28)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z2080 u112 112),(R (R Z4890 u12 12) u76 76),(R (R Z701 u94 94) u110 110)⟩,⟨(R u82 Z1103 82),(R u121 Z2551 121),Z5506,(R u82 Z1103 82)⟩,⟨(R u84 Z1435 84),(R (R Z2927 u116 116) u118 118),(R (R Z5819 u48 48) u112 112),(R u84 Z1435 84)⟩⟩,⟨⟨(R u71 Z370 71),Z1900,(R (R Z4739 u12 12) u76 76),Z7656⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z2160 u34 34) u58 58) u170 170),Z5300,(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z1172 71),(R Z2661 u116 116),Z5586,(R u71 Z1172 71)⟩,⟨Z1579,(R u57 Z3020 57),(R (R Z5850 u48 48) u112 112),Z1579⟩⟩,⟨⟨Z459,(R u98 Z1951 98),(R (R Z4803 u12 12) u76 76),(R Z7751 u28 28)⟩,⟨(R u82 (R Z915 u66 66) 82),Z2282,Z5395,(R u82 (R Z915 u66 66) 82)⟩,⟨(R u121 Z1270 121),(R (R (R Z2744 u54 54) u61 61) u181 181),Z5701,(R u121 Z1270 121)⟩,⟨(R u65 Z1703 65),Z3079,Z5869,(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u98 Z1743 98),(R (R Z3121 u116 116) u122 122),(R Z6844 u28 28)⟩,⟨Z485,(R u7 Z1990 7),(R (R Z4811 u12 12) u76 76),(R Z7760 u28 28)⟩,⟨(R u84 Z947 84),(R (R Z2294 u76 76) u112 112),Z5403,(R u84 Z947 84)⟩,⟨(R u121 Z1279 121),(R (R Z2770 u118 118) u125 125),(R (R Z5710 u48 48) u112 112),(R u121 Z1279 121)⟩⟩,⟨⟨Z247,(R (R Z1813 u67 67) u107 107),Z3378,Z7031⟩,⟨(R (R Z646 u69 69) u79 79),Z2042,(R (R Z4857 u12 12) u76 76),Z7823⟩,⟨Z1058,(R u57 Z2518 57),(R (R Z5489 u48 48) u112 112),Z1058⟩,⟨Z1379,Z2876,Z5779,Z1379⟩⟩,⟨⟨(R u7 Z336 7),(R u98 Z1845 98),Z3611,(R Z7358 u28 28)⟩,⟨(R u7 Z716 7),(R u57 Z2089 57),(R (R Z4901 u12 12) u76 76),(R u7 Z716 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R (R Z2585 u18 18) u34 34) u54 54) u58 58) u178 178),Z5531,(R u7 Z1139 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R u57 Z2947 57),(R (R Z5839 u48 48) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z418 65),Z1911,(R (R Z4749 u12 12) u76 76),Z7701⟩,⟨(R u65 Z851 65),(R (R Z2185 u110 110) u122 122),Z5317,(R u65 Z851 65)⟩,⟨(R u32 Z1197 32),Z2668,(R (R Z5688 u48 48) u112 112),(R u32 Z1197 32)⟩,⟨(R (R Z1604 u79 79) u96 96),(R u57 Z3031 57),Z5855,(R (R Z1604 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1750 98),(R (R (R Z3234 u61 61) u64 64) u191 191),Z6864⟩,⟨(R (R Z492 u66 66) u76 76),(R u7 Z1997 7),(R (R Z4822 u12 12) u76 76),(R (R Z7764 u28 28) u116 116)⟩,⟨Z958,(R (R (R Z2320 u46 46) u61 61) u173 173),Z5419,Z958⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),Z2830,(R (R Z5736 u48 48) u112 112),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z288,(R (R Z1817 u67 67) u107 107),Z3388,(R Z7133 u28 28)⟩,⟨Z652,Z2062,(R (R (R (R Z4876 u12 12) u48 48) u76 76) u112 112),(R Z7846 u116 116)⟩,⟨(R Z1072 u69 69),(R u121 Z2538 121),(R (R Z5493 u48 48) u112 112),(R Z1072 u69 69)⟩,⟨Z1390,Z2885,Z5783,Z1390⟩⟩,⟨⟨(R u71 Z361 71),(R u98 Z1855 98),Z3756,(R Z7449 u28 28)⟩,⟨(R u7 Z723 7),(R u121 Z2119 121),(R (R Z5201 u48 48) u112 112),(R u7 Z723 7)⟩,⟨(R u71 Z1158 71),Z2619,(R (R Z5570 u48 48) u112 112),(R u71 Z1158 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R u121 Z2957 121),(R (R Z5843 u48 48) u112 112),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z1922 u69 69),(R (R Z4784 u12 12) u76 76),(R Z7730 u116 116)⟩,⟨(R u84 (R u82 Z891 82) 84),(R u43 Z2207 43),Z5358,(R u84 (R u82 Z891 82) 84)⟩,⟨(R Z1232 u96 96),Z2674,(R (R Z5692 u48 48) u112 112),(R Z1232 u96 96)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u121 Z3046 121),Z5860,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u98 (R Z1761 u66 66) 98),(R u128 (R u126 Z3301 126) 128),(R Z6876 u116 116)⟩,⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R u71 Z2013 71),(R (R (R (R Z4842 u12 12) u48 48) u76 76) u112 112),(R (R Z7768 u28 28) u116 116)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2346 u110 110) u125 125),Z5429,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1337 u94 94) u122 122),Z2854,Z5741,(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1825,Z3445,Z7222⟩,⟨Z663,Z2075,(R (R (R (R Z4886 u12 12) u48 48) u76 76) u112 112),Z663⟩,⟨Z1079,(R u121 Z2547 121),Z5498,Z1079⟩,⟨(R u84 Z1422 84),(R u128 Z2912 128),Z5788,(R u84 Z1422 84)⟩⟩,⟨⟨(R u71 Z365 71),Z1871,Z3866,(R Z7594 u28 28)⟩,⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z2136,(R (R Z5261 u48 48) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u71 Z1167 71),Z2652,Z5578,(R u71 Z1167 71)⟩,⟨(R u32 Z1557 32),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5847 u48 48) u112 112),(R u32 Z1557 32)⟩⟩,⟨⟨Z436,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R Z4797 u12 12) u76 76),(R Z7740 u28 28)⟩,⟨(R u84 (R u82 Z901 82) 84),(R u43 Z2245 43),Z5380,(R u84 (R u82 Z901 82) 84)⟩,⟨(R u57 Z1248 57),Z2683,Z5698,(R u57 Z1248 57)⟩,⟨(R u65 Z1698 65),(R u121 Z3059 121),Z5866,(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z1765,Z3326,Z6937⟩,⟨Z631,(R u71 Z2021 71),(R (R Z4846 u12 12) u76 76),Z7787⟩,⟨Z1023,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R Z5466 u48 48) u112 112),Z1023⟩,⟨Z1368,Z2864,(R (R Z5761 u48 48) u112 112),Z1368⟩⟩,⟨⟨(R u71 Z332 71),Z1835,Z3501,Z7258⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2081 u112 112),(R (R Z4891 u12 12) u76 76),(R (R Z702 u94 94) u110 110)⟩,⟨(R u82 Z1114 82),Z2556,Z5508,(R u82 Z1114 82)⟩,⟨(R (R Z1443 u76 76) u96 96),(R u57 Z2939 57),(R (R Z5820 u48 48) u112 112),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨Z387,Z1902,(R (R (R (R Z4744 u12 12) u48 48) u76 76) u112 112),Z7657⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z5301,(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z1174 71),(R Z2662 u116 116),(R (R Z5656 u48 48) u112 112),(R u71 Z1174 71)⟩,⟨Z1590,(R u57 (R u43 Z3021 43) 57),(R (R Z5851 u48 48) u112 112),Z1590⟩⟩,⟨⟨(R Z462 u12 12),(R u98 Z1957 98),(R (R (R (R Z4806 u12 12) u48 48) u76 76) u112 112),(R (R Z7752 u28 28) u116 116)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2289 u107 107) u112 112),(R (R Z5399 u48 48) u112 112),(R (R Z938 u3 3) u20 20)⟩,⟨(R u121 Z1271 121),Z2758,Z5702,(R u121 Z1271 121)⟩,⟨(R u65 Z1704 65),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5871,(R u65 Z1704 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12704 ok12704)
