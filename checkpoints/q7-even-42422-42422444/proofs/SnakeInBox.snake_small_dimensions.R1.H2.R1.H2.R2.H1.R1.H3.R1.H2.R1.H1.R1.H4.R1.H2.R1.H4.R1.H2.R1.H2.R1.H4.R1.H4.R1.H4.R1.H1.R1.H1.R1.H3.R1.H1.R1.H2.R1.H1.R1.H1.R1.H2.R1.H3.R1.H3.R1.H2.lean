import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s31222 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263910301754) (lf 90117) (lf 90117)) (node (lf 12953297041) (lf 8855473077860397006892) (lf 12953297041) (lf 12953297041)) (node (lf 864796144299327646) (lf 1103489670241091596) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15503777959) (lf 7969930278730879074340) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778629) (lf 1080990361923141643) (lf 10268778629) (lf 10268778629)) (node (lf 12416589989) (lf 918834384642572342) (lf 12416589989) (lf 12416589989)) (node (lf 126457663250566) (lf 6051207670890045292552) (lf 126457663250566) (lf 126457663250566)) (node (lf 679987) (lf 936859785516154954) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 8855355973274968883224) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 954868679756546112) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 7453178237092054122508) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 48929945329673) (lf 1117009266290098204) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 8486529206778466173004) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 7305658333195195957270) (lf 5973286937) (lf 5973286937)) (lf 83571943997464))) (node (node (node (lf 1204359) (lf 136352327852096) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 7822284277342989189172) (lf 12013854883) (lf 12013854883)) (node (lf 17248559281) (lf 1103492969715548186) (lf 17248559281) (lf 17248559281)) (node (lf 2040037) (lf 7969885243834116915238) (lf 2040037) (lf 2040037))) (node (node (lf 81000834017446539126980612) (lf 8855139800492854706200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 8855392018564662329398) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094859710474) (lf 7969759126551875895304) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2007221) (lf 7969930293024530235454) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 1117018062114816024) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 136352327532608) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 891813890684928012) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244315)) (node (node (lf 14563877001) (lf 7822230229749414133804) (lf 14563877001) (lf 14563877001)) (node (lf 16711622839) (lf 1035944469642133588) (lf 16711622839) (lf 16711622839)) (node (lf 14899888282) (lf 7674728322658879438870) (lf 14899888282) (lf 14899888282)) (lf 1026906486276390940))) (node (node (node (lf 2483134469) (lf 1080976068271767563) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 1117004869854134324) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 1103512761730449446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929895) (lf 882806693846089776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 6863008534118911098904) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 864793387868880954) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 7305793433487435923464) (lf 114912724082885) (lf 114912724082885)) (lf 7449862207)) (node (node (lf 117110136283283) (lf 8412526031313100505116) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1080976068271767624) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 8781541968785162420236) (lf 1728707) (lf 1728707)) (lf 3178801)) (node (node (lf 15944730714125) (lf 864785691287486508) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293674) (lf 1035953265735155812) (lf 34088820293674) (lf 34088820293674)) (node (lf 6913040483) (lf 8781415875692177211418) (lf 6913040483) (lf 6913040483)) (lf 136350985707564))) (node (node (node (lf 73735) (lf 9060565088) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 1035926877456089140) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 1103512763743715396) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584202800) (lf 891817192172601406) (lf 7584202800) (lf 7584202800))) (node (node (lf 1695903) (lf 8412580072309605793816) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 954865382698156090) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 828743704692031500) (lf 5436465227) (lf 5436465227)) (lf 3293443)) (node (node (lf 7822230220957885309060) (lf 8412580074508629049372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 136354743484488) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098995421161226388) (lf 999900282278887444) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244363)) (node (node (lf 6375858207) (lf 954857685445673004) (lf 6375858207) (lf 6375858207)) (node (lf 4362592311) (lf 1103478674856214536) (lf 4362592311) (lf 4362592311)) (node (lf 125909316706469) (lf 828759099465662500) (lf 125909316706469) (lf 125909316706469)) (lf 136351522578484)))) (node (node (node (node (lf 548871) (lf 102263910383674) (lf 548871) (lf 548871)) (node (lf 105563720745112) (lf 1117024660526858284) (lf 105563720745112) (lf 105563720745112)) (node (lf 1581121) (lf 1103472078591655956) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 855785095410728998) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 131948912394251) (lf 221195) (lf 221195)) (node (lf 1515685) (lf 1035927976699035702) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 7231799291609604079624) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 1071971072872398928) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 8486457120597125791768) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 7822338327135587500096) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 828753600296828940) (lf 1712209) (lf 1712209)) (lf 3178773)) (node (node (lf 119307280507029) (lf 136349911613468) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 1117019165116121164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026649) (lf 7305703369191469744150) (lf 136903762026649) (lf 136903762026649)) (lf 136349643530264))) (node (node (node (lf 1335435) (lf 9060483144) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1116998272784269364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 1103489671851704356) (lf 5033730115) (lf 5033730115)) (node (lf 60480320979018) (lf 882806693443436586) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 112711552868493) (lf 7822194189957278826520) (lf 112711552868493) (lf 112711552868493)) (node (lf 783720904639398026) (lf 100062672453686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980291) (lf 882806691161735176) (lf 13758980291) (lf 13758980291)) (node (lf 136356019617974) (lf 7969885260326791331908) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29139004497941) (lf 136349643259928) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 1117018064799170624) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912791199888) (lf 1071957875780075532) (lf 114912791199888) (lf 114912791199888)) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 1116991675177533484) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 136353669791828) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 7969885235038023893014) (lf 1826911) (lf 1826911)) (lf 1080949679992307723))) (node (node (node (lf 4630814725) (lf 116554675683335) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 954862084163272756) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 1103490772168654896) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960551) (lf 1071957878195994672) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187979) (lf 819738701508034584) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 1116998273186922554) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 7969885227341442498568) (lf 112713566560397) (lf 112713566560397)) (lf 7382745150)) (node (node (lf 99516071190661) (lf 1116991674103791644) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 1035944469373550664) (lf 12282388627) (lf 12282388627)) (node (lf 48384216547396) (lf 828744804740546580) (lf 48384216547396) (lf 48384216547396)) (lf 3350935)) (node (node (lf 1946320908) (lf 954857684640268332) (lf 1946320908) (lf 1946320908)) (node (lf 105015911276715) (lf 136354743533668) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 936849887898239002) (lf 15504023779) (lf 15504023779)) (lf 918833285130780683))) (node (node (node (lf 1122439) (lf 16644104288) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 136351522308148) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 1103500669920936016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194321) (lf 1071961177267748926) (lf 16175194321) (lf 16175194321))) (node (node (lf 1140957193) (lf 918817891968155672) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1035930175722487866) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 7453151215494289850380) (lf 5302214727) (lf 5302214727)) (lf 3227913)) (node (node (lf 84022336846697872777953286) (lf 1026906483658915868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 131948912394312) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973270551) (lf 7969885233938512265236) (lf 5973270551) (lf 5973270551)) (lf 3211601)) (node (node (lf 1826975) (lf 8855392013067104190508) (lf 1826975) (lf 1826975)) (node (lf 4228341815) (lf 1103490769484300296) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 882806693040783396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954863185621057590)))) (node (node (node (node (lf 548883) (lf 136351924568075) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 8855256909476329340980) (lf 1335331) (lf 1335331)) (node (lf 532528) (lf 1103489670777962516) (lf 532528) (lf 532528)) (node (lf 16175128805) (lf 936849888703545382) (lf 16175128805) (lf 16175128805))) (node (node (lf 1269899) (lf 16644137066) (lf 1269899) (lf 1269899)) (node (lf 1450121) (lf 7822338321638029361206) (lf 1450121) (lf 1450121)) (node (lf 48933703852101) (lf 8191029983444245594120) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 7305793463174249873470) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1026904284635856920) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 954868680561950784) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 828755799320117260) (lf 62127843418185) (lf 62127843418185)) (lf 3293461)) (node (node (lf 101715094462601) (lf 1117018062383251484) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 1035944469373648980) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354006204568) (lf 882806692101259286) (lf 136354006204568) (lf 136354006204568)) (lf 810733704162213916))) (node (node (node (lf 1597603) (lf 126452897726536) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 1026919677798449204) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 1103503965503078436) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 1071957877793341482) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 1116987275788779544) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 1026920777712959542) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 972878683709308936) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018041) (lf 8191327255104513048646) (lf 17249018041) (lf 17249018041))) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 1080969471202246720) (lf 1466419) (lf 1466419)) (node (lf 131955422757008) (lf 7674701295563557027852) (lf 131955422757008) (lf 131955422757008)) (lf 3227943)) (node (node (lf 102814874558611) (lf 8412535047308448284716) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 1080989262411497568) (lf 12953526425) (lf 12953526425)) (node (lf 14966964382) (lf 8781650060673777647638) (lf 14966964382) (lf 14966964382)) (lf 837764092583575563))) (node (node (node (lf 13221568645) (lf 1035944471588290644) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 1035926877187604532) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 134703329247300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957436235982) (lf 7969849220534656024624) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695889) (lf 1116992773347000344) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907620) (lf 1080966172667084858) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 8191327221019652587528) (lf 130306155323533) (lf 130306155323533)) (lf 141303889133760)) (node (node (lf 117108525670533) (lf 8855256896282189807644) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 125351037239368) (lf 1482805) (lf 1482805)) (node (lf 48384216432660) (lf 828752501322055700) (lf 48384216432660) (lf 48384216432660)) (lf 3293509)) (node (node (lf 10537312397) (lf 94565114118188) (lf 10537312397) (lf 10537312397)) (node (lf 104466155454634) (lf 1117024664419172454) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504007331) (lf 8191246166121964421146) (lf 15504007331) (lf 15504007331)) (lf 1026919680147488820))) (node (node (node (lf 1122313) (lf 125351439925259) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 8412553067204515938358) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 828739306377019400) (lf 1630279) (lf 1630279)) (node (lf 132507057660081) (lf 972885284000301124) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957257) (lf 1035911484024619032) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 8855464078357723643962) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 8781316788803793485836) (lf 7449731143) (lf 7449731143)) (lf 3178765)) (node (node (lf 711652314142883974) (lf 8412634117704157593628) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34088551858198) (lf 8486457149184428113996) (lf 34088551858198) (lf 34088551858198)) (node (lf 51682952757270) (lf 8781623037976501747732) (lf 51682952757270) (lf 51682952757270)) (lf 3285391)) (node (node (lf 12819095703) (lf 94565114314796) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 1103503963624030216) (lf 106115691405495) (lf 106115691405495)) (node (lf 60480052543558) (lf 1071957877390688292) (lf 60480052543558) (lf 60480052543558)) (lf 1035927978913873974)))) (node (node (node (node (lf 1138821) (lf 1026926274868150283) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 8412553066105004310580) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 1103472078725873686) (lf 12953575601) (lf 12953575601)) (node (lf 1974503) (lf 7231979452087373643814) (lf 1974503) (lf 1974503))) (node (node (lf 42333143932933) (lf 6346382606463792283672) (lf 42333143932933) (lf 42333143932933)) (node (lf 58827831877675) (lf 954863183003811894) (lf 58827831877675) (lf 58827831877675)) (node (lf 396360752573235268) (lf 7969732104954111623176) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 1108019663920054450) (lf 7674737351848366751806) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 136349643178008) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 8855392024062220468288) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 828759097855049740) (lf 53331750363153) (lf 53331750363153)) (lf 3277079)) (node (node (lf 12416393365) (lf 136349911695388) (lf 12416393365) (lf 12416393365)) (node (lf 12953526455) (lf 8486529211176512684116) (lf 12953526455) (lf 12953526455)) (node (lf 14967005339) (lf 999900282413105174) (lf 14967005339) (lf 14967005339)) (lf 918820090991050763))) (node (node (node (lf 1409359877) (lf 16644104264) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 136351522029620) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 1103489671985922086) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 7969849217236121141290) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980976582794) (lf 810731502253277208) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1117019163639726134) (lf 26941055082509) (lf 26941055082509)) (node (lf 43985633099844) (lf 7305766411889671651336) (lf 43985633099844) (lf 43985633099844)) (node (lf 2105589) (lf 8781650096957661364312) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190675) (lf 774704904928591900) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 112156629106760) (lf 3557187603) (lf 3557187603)) (node (lf 679955) (lf 7453376395475658784780) (lf 679955) (lf 679955)) (lf 3162411)) (node (node (lf 12550660251) (lf 7084387488397454164012) (lf 12550660251) (lf 12550660251)) (node (lf 9150449853405433594008) (lf 136354877718624) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510329936) (lf 828755800259641370) (lf 6510329936) (lf 6510329936)) (lf 94567060275244))) (node (node (node (lf 11074183301) (lf 136353669611531) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 8486529193584326639668) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311491) (lf 134706147819630) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407076245678) (lf 7969885249331675054128) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302663) (lf 8855274908481676066840) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 1117004870256787514) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 6051198665889813790732) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 837755299711893532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140413874196) (lf 16643784776) (lf 29140413874196) (lf 29140413874196)) (node (lf 119311307415701) (lf 882806691967041556) (lf 119311307415701) (lf 119311307415701)) (lf 3293511)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 1103464381204840456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778798116) (lf 7305658340891777351716) (lf 6778798116) (lf 6778798116)) (lf 1080962875676033076))) (node (node (node (lf 79791760533807327459983364) (lf 136354743484427) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450151) (lf 7822284278442500816950) (lf 1450151) (lf 1450151)) (node (lf 98531217785703672605851654) (lf 7231790284410349322248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419117745) (lf 936857586492899398) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456909) (lf 7822338305145354944536) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 1080966172667363386) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 7969669056758351577100) (lf 14966989007) (lf 14966989007)) (lf 3293453)) (node (node (lf 1253401) (lf 8412670146501176623132) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 1026932871938179148) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 7305649325995941199894) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 12953313437) (lf 1026915280154820652) (lf 12953313437) (lf 12953313437)) (node (lf 106115691372703) (lf 1103472078054785036) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577847527) (lf 7969849213937586257956) (lf 16577847527) (lf 16577847527)) (lf 864793387331960843))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217803) (lf 155653) (lf 155653)) (node (lf 12953264273) (lf 1117019162968637484) (lf 12953264273) (lf 12953264273)) (node (lf 864796144299262110) (lf 1103490769752735756) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526599) (lf 828755801064947750) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 684626317392527492) (lf 136354877718535) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879620745) (lf 954863182198407222) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177349128326) (lf 6124994647185017716744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6577340466) (lf 972888582535184458) (lf 6577340466) (lf 6577340466))) (node (node (lf 1450129) (lf 1117004867975086104) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 1026926274868215872) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 8781343810401557757964) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 48380189523988) (lf 1035913683048071196) (lf 48380189523988) (lf 48380189523988)) (node (lf 135802505322647) (lf 1026932872340865100) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 7674593214670058078230) (lf 53332287332425) (lf 53332287332425)) (lf 83571944194072))) (node (node (node (lf 1335431) (lf 112159246352456) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 8412580087702768582708) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231119024) (lf 1103473179177041956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2040049) (lf 828759099868315690) (lf 2040049) (lf 2040049))) (node (node (lf 112709673787525) (lf 1116978479695626264) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 1117009268034928694) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094792527882) (lf 828759097586614280) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130791) (lf 8781587032269226901566) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1035911484293300248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 8486529200181396406336) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595533) (lf 909828289194442764) (lf 132505178595533) (lf 132505178595533)) (lf 3277083)) (node (node (lf 14564139161) (lf 8412526040109193527340) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 8855473099850629562452) (lf 136901614297241) (lf 136901614297241)) (node (lf 14899822746) (lf 7969876227838769135638) (lf 14899822746) (lf 14899822746)) (lf 85770967531548))) (node (node (node (lf 4630618117) (lf 136353132675079) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 954862083492184116) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 1103500667370799146) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 891813893100847152) (lf 7584211051) (lf 7584211051))) (node (node (lf 385035) (lf 7084369463003828371480) (lf 385035) (lf 385035)) (node (lf 130304007577771) (lf 7822284280641524072506) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 7674728314962298044424) (lf 130306155323595) (lf 130306155323595)) (lf 901214)) (node (node (lf 86321931657349) (lf 8486313007608072929308) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 136353132675144) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 8781559983183671934988) (lf 1728659) (lf 1728659)) (lf 3211569)) (node (node (lf 1946370068) (lf 8855301941074556616748) (lf 1946370068) (lf 1946370068)) (node (lf 34088820293658) (lf 8855473108646722584676) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181475939) (lf 7305703371390492999706) (lf 7181475939) (lf 7181475939)) (lf 864790088797028363))) (node (node (node (lf 188423) (lf 7114326027) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8855473082258443518004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1103496271203270726) (lf 125908377182341) (lf 125908377182341)) (node (lf 7583957040) (lf 936853188446388286) (lf 7583957040) (lf 7583957040))) (node (node (lf 1695919) (lf 8486367048604578218008) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 8855392020763685584954) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 7010429357724455305228) (lf 5436465223) (lf 5436465223)) (lf 3318163)) (node (node (lf 1237015) (lf 864776897476165660) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319140) (lf 126450951569480) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098997070629994644) (lf 1071957876316946452) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3260747)) (node (node (lf 1302683) (lf 8412670155297269645356) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 134702523547656) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 7305703376888051138596) (lf 15906676933) (lf 15906676933)) (lf 837769590141796363)))) (node (node (node (node (lf 286731) (lf 1080966172666970123) (lf 286731) (lf 286731)) (node (lf 105563720745104) (lf 819754093060210740) (lf 105563720745104) (lf 105563720745104)) (node (lf 4362584112) (lf 1103473178103300116) (lf 4362584112) (lf 4362584112)) (node (lf 135805726941351) (lf 882806693175001126) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 16643866631) (lf 352267) (lf 352267)) (node (lf 1351817) (lf 100062672257078) (lf 1351817) (lf 1351817)) (node (lf 48933703852103) (lf 7305586267904576503816) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007219) (lf 999917876880851032) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 954846691000483864) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 8412634137495366893632) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412361) (lf 7010510422517748121612) (lf 53331750412361) (lf 53331750412361)) (lf 3195157)) (node (node (lf 10268893321) (lf 8486529180390187106332) (lf 10268893321) (lf 10268893321)) (node (lf 9076626847213796245654) (lf 136353132920908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16644776148) (lf 7674638250666331865110) (lf 16644776148) (lf 16644776148)) (lf 774704900767711243))) (node (node (node (lf 1597579) (lf 9328918600) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 918833285130944564) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 1103490771363348516) (lf 5570601027) (lf 5570601027)) (node (lf 60480320978986) (lf 891813892698193962) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 95118293049477) (lf 774702705234247704) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654346) (lf 1080963973644025910) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198019) (lf 891813890416492552) (lf 13893198019) (lf 13893198019)) (node (lf 17249018103) (lf 7969930296323065118788) (lf 17249018103) (lf 17249018103))) (node (node (lf 46731190542357) (lf 1117024659184680984) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 1035933474525855808) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118928) (lf 7231979437793722482700) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3309861)) (node (node (lf 10404098780955983101962) (lf 6863008545114027376684) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416622745) (lf 1117024663211212884) (lf 12416622745) (lf 12416622745)) (node (lf 794719) (lf 8191246163922941165590) (lf 794719) (lf 794719)) (lf 136349911932956))) (node (node (node (lf 9463472261) (lf 116557293027412) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 8855392017465150701620) (lf 15369281669) (lf 15369281669)) (node (lf 55531042054213) (lf 1103496269726875696) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960527) (lf 7305766433879904206896) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187975) (lf 8412535036313332006936) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 102261024423994) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 8191246156226359771144) (lf 130305886871693) (lf 130305886871693)) (lf 17249018097)) (node (node (lf 117108257235077) (lf 819740898920677404) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 116555346772040) (lf 12550824099) (lf 12550824099)) (node (lf 48384216547348) (lf 7231799298206673846292) (lf 48384216547348) (lf 48384216547348)) (lf 3195205)) (node (node (lf 10537361557) (lf 94564443029548) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276699) (lf 1117024664284954724) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 972878684917268506) (lf 15369789635) (lf 15369789635)) (lf 918833289358835764))) (node (node (node (lf 1237127) (lf 16644137056) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 1117024661063729204) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 1103512765085892696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507191877809) (lf 891820490707484740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 954846689523990552) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 102261695709242) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 7674512144379207122956) (lf 6375989323) (lf 6375989323)) (lf 3260681)) (node (node (lf 100615582834835) (lf 85769021095964) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098979476296204436) (lf 16643866696) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376022087) (lf 8781541973183208931348) (lf 6376022087) (lf 6376022087)) (lf 3244369)) (node (node (lf 10671579287) (lf 1117009267363840044) (lf 10671579287) (lf 10671579287)) (node (lf 4228341807) (lf 1103492968507588616) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 891813892295540772) (lf 1892455) (lf 1892455)) (lf 954863185889493046)))) (node (node (node (node (lf 548899) (lf 136351925231674) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1116992775226048564) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 1103490770289606676) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711999717) (lf 972878685722574886) (lf 16711999717) (lf 16711999717))) (node (node (lf 1400971) (lf 136355549077616) (lf 1400971) (lf 1400971)) (node (lf 1515657) (lf 8412634131997808754742) (lf 1515657) (lf 1515657)) (node (lf 44535120437257) (lf 828747002958528520) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 7674728344649111994430) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1035911484024815640) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 8412670166292385923136) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 7305676342096147333132) (lf 62128917192781) (lf 62128917192781)) (lf 3326229)) (node (node (lf 119307280507017) (lf 1035913683316555804) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 116555346870356) (lf 12416639157) (lf 12416639157)) (node (lf 16644776088) (lf 891813891356016662) (lf 16644776088) (lf 16644776088)) (lf 819740903148535836))) (node (node (node (lf 7158066364012550996100) (lf 9060565064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 1035926877187407924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 1103512761596231716) (lf 14161584323) (lf 14161584323)) (node (lf 16175177933) (lf 7231979454286396899370) (lf 16175177933) (lf 16175177933))) (node (node (lf 6346382602072256233604) (lf 810731500642664472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8855464076158700388406) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 999900281473581064) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303956054201) (lf 8781623065464292442182) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83417800140907063963435012) (lf 7822194192156302082076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 136352327614528) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 7969849200743446724620) (lf 1728595) (lf 1728595)) (lf 3260711)) (node (node (lf 10537361555) (lf 8486322023603420708908) (lf 10537361555) (lf 10537361555)) (node (lf 16711688377) (lf 136354743484512) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 7305649328194964455450) (lf 53332690018385) (lf 53332690018385)) (lf 837764098019508268))) (node (node (node (lf 10000375941) (lf 116557293109332) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 98963160825908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 134703463465030) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957436235950) (lf 7305793455477668479024) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302667) (lf 7084387477402337886232) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907596) (lf 136351924682810) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886822541) (lf 8781623031379431981064) (lf 130305886822541) (lf 130305886822541)) (lf 3162371)) (node (node (lf 117110136348821) (lf 1116992773615435804) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 126450683084872) (lf 29140413874196) (lf 29140413874196)) (node (lf 119311307530437) (lf 828753600833699860) (lf 119311307530437) (lf 119311307530437)) (lf 3342661)) (node (node (lf 86321998758028) (lf 1080958476085690412) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155454618) (lf 136355548889194) (lf 104466155454618) (lf 104466155454618)) (node (lf 1035953273856082082) (lf 7674755346455666966554) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1026919677798285323))) (node (node (node (lf 40133852209157) (lf 1080989262411497483) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508069) (lf 8486340043499488362550) (lf 12416508069) (lf 12416508069)) (node (lf 4899528771) (lf 7305541231908302716936) (lf 4899528771) (lf 4899528771)) (node (lf 17248952529) (lf 999906881764573252) (lf 17248952529) (lf 17248952529))) (node (node (lf 5436219409) (lf 83569997840408) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1117018064396517434) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 828744804203675660) (lf 7449862223) (lf 7449862223)) (lf 3195149)) (node (node (lf 819738705199775878) (lf 8486421093999130017820) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091751) (lf 954875278302806092) (lf 105015777091751) (lf 105015777091751)) (node (lf 48384015122454) (lf 8781650059574266019860) (lf 48384015122454) (lf 48384015122454)) (lf 3309935)) (node (node (lf 14966579351) (lf 1080958476085887020) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405487) (lf 1103512759717183496) (lf 106115691405487) (lf 106115691405487)) (node (lf 60480052543526) (lf 7231979450987862016036) (lf 60480052543526) (lf 60480052543526)) (lf 1080963975187660854)))) (node (node (node (node (lf 1204357) (lf 105560230330379) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 837768493851426868) (lf 12013838499) (lf 12013838499)) (node (lf 17248559295) (lf 134702523662358) (lf 17248559295) (lf 17248559295)) (node (lf 2040039) (lf 7969849215037097885734) (lf 2040039) (lf 2040039))) (node (node (lf 42334217805837) (lf 702645109585575960) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 8412670160794827784246) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 828753600028393480) (lf 1663051) (lf 1663051)) (node (lf 2040053) (lf 7969885257028256448574) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 8486529178191163850776) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 1117009268706017344) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 7305703363693911605260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293463)) (node (node (lf 14563877013) (lf 1117024659453116444) (lf 14563877013) (lf 14563877013)) (node (lf 106115288719513) (lf 1026937270387376212) (lf 106115288719513) (lf 106115288719513)) (node (lf 14966939803) (lf 1071957876451164182) (lf 14966939803) (lf 14966939803)) (lf 954848891969896476))) (node (node (node (lf 2483101701) (lf 1026932874287022156) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 7822338320538517733428) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 1103490771497566246) (lf 15235342531) (lf 15235342531)) (node (lf 15906480301) (lf 8781505956480817807402) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 8486313005409049673752) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299309580) (lf 1080963973644107830) (lf 26391299309580) (lf 26391299309580)) (node (lf 43985633099788) (lf 7674701293364533772296) (lf 43985633099788) (lf 43985633099788)) (lf 2105581)) (node (node (lf 117108257235091) (lf 8855211860285916020764) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 1026932871938015304) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 7674737324360576057356) (lf 1745107) (lf 1745107)) (lf 3195179)) (node (node (lf 12550627475) (lf 837764093523214380) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 131948912394336) (lf 1531963) (lf 1531963)) (node (lf 53332622901328) (lf 7674611231267590848538) (lf 53332622901328) (lf 53332622901328)) (lf 1026915279751708683))) (node (node (node (lf 13221666949) (lf 136353670062164) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1026919678201331764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182403) (lf 1103490773510832196) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974385) (lf 7969930285327948841008) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 1116994972370288664) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 954865382027067450) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 6124985642184786214924) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3227907)) (node (node (lf 7822230220957885309074) (lf 8855274910680699322396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557064724) (lf 1035953265466703944) (lf 3557064724) (lf 3557064724)) (node (lf 1098997070630109380) (lf 891813891221798932) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3342663)) (node (node (lf 6375596059) (lf 8486421102795223040044) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 1103472077786349576) (lf 1564735) (lf 1564735)) (node (lf 55531914428452) (lf 828755800930730020) (lf 55531914428452) (lf 55531914428452)) (lf 1080962874132037643))) (node (node (node (lf 9740205138888510980100) (lf 136354743804004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 8412580088802280210486) (lf 12416508041) (lf 12416508041)) (node (lf 113263053914246) (lf 7305577260705321746440) (lf 113263053914246) (lf 113263053914246)) (node (lf 9445818464107209818288) (lf 972886383511928902) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940557) (lf 918817893310365720) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 136351924961338) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 8781325796003048243212) (lf 16040730831) (lf 16040730831)) (lf 3326221)) (node (node (lf 13745439023113) (lf 8486457122796149047324) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 1035940071327137868) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 7674584207470803320854) (lf 5973385241) (lf 5973385241)) (lf 3219847)) (node (node (lf 12953313433) (lf 8855464070661142249516) (lf 12953313433) (lf 12953313433)) (node (lf 105015911309471) (lf 1103473177566429196) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 8781505953182282924068) (lf 16040911047) (lf 16040911047)) (lf 102263641669690))))) (node (node (node (node (node (lf 286725) (lf 1026922978950807610) (lf 286725) (lf 286725)) (node (lf 864778000343957648) (lf 1080958476085968940) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 864796144030826654) (lf 1103496267310956556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143526567) (lf 828759099599880230) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 136354877718539) (lf 1138699) (lf 1138699)) (node (lf 1450149) (lf 100062001168438) (lf 1450149) (lf 1450149)) (node (lf 44535120453701) (lf 6493929528659879837704) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 972891881070067792) (lf 2023669) (lf 2023669))) (node (node (lf 1712273) (lf 954846690329395224) (lf 1712273) (lf 1712273)) (node (lf 62126769446959) (lf 105560230395968) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 828752500785184780) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 10268893333) (lf 85769021292572) (lf 10268893333) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 1117018065604477004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 7969741119849947774998) (lf 53332287332377) (lf 53332287332377)) (lf 1080947482513244184))) (node (node (node (lf 1597575) (lf 112159514787912) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 864790091615698996) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1103478676735262756) (lf 1597507) (lf 1597507)) (node (lf 136355549855972) (lf 7305703380186586021930) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 95118293082253) (lf 6641602569237720039448) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 1026920777310273590) (lf 102816082649251) (lf 102816082649251)) (node (lf 113813212455107) (lf 7969786148149640167432) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712130743) (lf 8781623061066245931070) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 8855473066865280729112) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 1026926275271098432) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 936849886958714892) (lf 132505178579089) (lf 132505178579089)) (lf 3293467)) (node (node (lf 7969822186296669536392) (lf 810742498040643628) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 1117019165652992084) (lf 12953526453) (lf 12953526453)) (node (lf 14094516378) (lf 7453376400973216923670) (lf 14094516378) (lf 14094516378)) (lf 85769020735499))) (node (node (node (lf 2483200005) (lf 136353132675083) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 8412670159695316156468) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150531) (lf 134702523875376) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584211047) (lf 936849889374634032) (lf 7584211047) (lf 7584211047))) (node (node (lf 385031) (lf 819738699897421848) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 8412580091001303466042) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 7969876220142187741192) (lf 114912724082829) (lf 114912724082829)) (lf 901182)) (node (node (lf 99516339658901) (lf 810733701947621404) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 116554675683400) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 7969930265536739541004) (lf 1744981) (lf 1744981)) (lf 3244337)) (node (node (lf 1946370060) (lf 1116998272247398444) (lf 1946370060) (lf 1946370060)) (node (lf 34088820228122) (lf 1117019166726733924) (lf 34088820228122) (lf 34088820228122)) (node (lf 6778806339) (lf 891813891624452122) (lf 6778806339) (lf 6778806339)) (lf 98965106786356))) (node (node (node (lf 319495) (lf 131950455947360) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 1117019163505508404) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276964839618) (lf 1103500669249847366) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175194349) (lf 972881985465417790) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842271574581133446) (lf 8855301930079440338968) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 1117009268303364154) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 7231790286609372577804) (lf 6376005711) (lf 6376005711)) (lf 3178761)) (node (node (lf 30238650343447) (lf 1116998271173656604) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098979476296319124) (lf 1080990361923141704) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376071239) (lf 7305793440084505690132) (lf 6376071239) (lf 6376071239)) (lf 3342667)) (node (node (lf 1302679) (lf 8486457131592242069548) (lf 1302679) (lf 1302679)) (node (lf 4362592287) (lf 1103486371437723656) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 7969786163542802956324) (lf 15906676901) (lf 15906676901)) (lf 864791188308672523)))) (node (node (node (node (lf 548875) (lf 1080966174479351866) (lf 548875) (lf 548875)) (node (lf 105563720712336) (lf 7822239241346715402292) (lf 105563720712336) (lf 105563720712336)) (node (lf 532542) (lf 1103478675661520916) (lf 532542) (lf 532542)) (node (lf 135805189808295) (lf 891813892429758502) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 16644104298) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 1080963973643829302) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023651) (lf 1071975470918910040) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 8855392002071987912728) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 8855355995265201438784) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434569) (lf 7305658327697637818380) (lf 62127843434569) (lf 62127843434569)) (lf 3227925)) (node (node (lf 12416393367) (lf 1026906484061798428) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 1117024662674341964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564360344) (lf 7969786155846221561878) (lf 14564360344) (lf 14564360344)) (lf 810733703893778460))) (node (node (node (lf 1335443) (lf 125353386082376) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 954862082686779444) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 1103496268921569316) (lf 5033746499) (lf 5033746499)) (node (lf 60480320782378) (lf 936849888971980842) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112710479093893) (lf 8486276976612030644248) (lf 112710479093893) (lf 112710479093893)) (node (lf 837764100167843978) (lf 136351656443958) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 927853687049044106) (lf 909828288926007304) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130777) (lf 7969930297422576746566) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801155093) (lf 6641602571436743295004) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 8855473088855513284672) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823360118928) (lf 7305766414088694906892) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162407)) (node (node (lf 10404224882845061103626) (lf 7084369473998944649260) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622837) (lf 1035953265466703968) (lf 16711622837) (lf 16711622837)) (node (lf 6510338079) (lf 7969930271034297679894) (lf 6510338079) (lf 6510338079)) (lf 136349911056395))) (node (node (node (lf 10000343173) (lf 116554675683339) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 1117009267900710964) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 1103500667773452336) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960495) (lf 7453340386469849055280) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302673) (lf 8486322012608304431128) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1026922976333332538) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 7969903241739952013320) (lf 130306155323589) (lf 130306155323589)) (lf 17249018049)) (node (node (lf 117110136316053) (lf 819740900531290140) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 1080980466318344264) (lf 12550824083) (lf 12550824083)) (node (lf 396363501956268052) (lf 6272631656766815633428) (lf 396363501956268052) (lf 396363501956268052)) (lf 3227973)) (node (node (lf 10537361549) (lf 1026915279751938092) (lf 10537361549) (lf 10537361549)) (node (lf 105015911211163) (lf 1080990361923174502) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 1071957876719599642) (lf 15369789603) (lf 15369789603)) (lf 954862086109429812))) (node (node (node (lf 1368199) (lf 1035953267681312868) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 837769591081353270) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 5460866824533992112136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177937) (lf 909834889216999492) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435957261) (lf 83569326751768) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1080966172667281466) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 7969660049559096819724) (lf 7449731147) (lf 7449731147)) (lf 3293449)) (node (node (lf 100615985504407) (lf 1080949679992668188) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 136355548889160) (lf 1499191) (lf 1499191)) (node (lf 6375923735) (lf 7674755343157132083220) (lf 6375923735) (lf 6375923735)) (lf 3342673)) (node (node (lf 12819095707) (lf 1026915279752134700) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 1103496267042521096) (lf 4228341791) (lf 4228341791)) (node (lf 56631493189671) (lf 936849888569327652) (lf 56631493189671) (lf 56631493189671)) (lf 100064618610742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176749632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 7822257255745224917044) (lf 2885984291) (lf 2885984291)) (node (lf 12953575609) (lf 1103496267847827476) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 999900283486847014) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 136355548889099) (lf 1663115) (lf 1663115)) (node (lf 828759099600830600) (lf 8855355989767643299894) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 7305604282303086018568) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 7969876249829001691198) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 83569998037016) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 8486457142587358347328) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 7969759128750899150860) (lf 53331750395921) (lf 53331750395921)) (lf 3162391)) (node (node (lf 119309428007063) (lf 8855473069064303984668) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 1080980466318442580) (lf 101717107974297) (lf 101717107974297)) (node (lf 136354006204568) (lf 936849887629803542) (lf 136354006204568) (lf 136354006204568)) (lf 864776894657298443))) (node (node (node (lf 1089541) (lf 7114129419) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 98963160629300) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 1103478676869480486) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 7453340383171314171946) (lf 16175177901) (lf 16175177901))) (node (node (lf 7526974222789667537028) (lf 7527082313574408159256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1117018064128081974) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1071957875511640072) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711884985) (lf 8781650087062056714310) (lf 16711884985) (lf 16711884985))) (node (node (lf 83418980732527781374738436) (lf 8412490002516081475612) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 1117024661869035584) (lf 3959857203) (lf 3959857203)) (node (lf 696403) (lf 8781505939988143390732) (lf 696403) (lf 696403)) (lf 3309863)) (node (node (lf 12550643867) (lf 8855256905078282829868) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184537) (lf 126450951569504) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332622901328) (lf 828753601236353050) (lf 53332622901328) (lf 53332622901328)) (lf 864785690750451723))) (node (node (node (lf 11074117765) (lf 1080980467862077524) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1080962874132398132) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 134704134553680) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131957436039342) (lf 7969876242132420296752) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433739) (lf 837753098406936600) (lf 1433739) (lf 1433739)) (node (lf 1062944631225090188) (lf 7822338323837052616762) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062963875027697860) (lf 5534689831825006821388) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3187075)) (node (node (lf 117110136283269) (lf 837755299040804892) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179428) (lf 7114326088) (lf 3557179428) (lf 3557179428)) (node (lf 119311307530389) (lf 6494019607249497178132) (lf 119311307530389) (lf 119311307530389)) (lf 3162439)) (node (node (lf 1302559) (lf 136350985158700) (lf 1302559) (lf 1302559)) (node (lf 104466155389082) (lf 1103458883646619656) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 8781650062872800903194) (lf 1876069) (lf 1876069)) (lf 98965107064884))) (node (node (node (lf 40133852274697) (lf 136354743484423) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368229) (lf 1116994974383554614) (lf 1368229) (lf 1368229)) (node (lf 6912811079) (lf 7969624018563054534664) (lf 6912811079) (lf 6912811079)) (node (lf 17248952497) (lf 1071964475802632260) (lf 17248952497) (lf 17248952497))) (node (node (lf 9731940489) (lf 1080947480969412632) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 1035930175990972474) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 7305586270103599759372) (lf 14027448523) (lf 14027448523)) (lf 3244301)) (node (node (lf 819742003801809030) (lf 918820093004709916) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015777091735) (lf 8855392030659290234956) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 7305604289999667413014) (lf 1777753) (lf 1777753)) (lf 3342703)) (node (node (lf 14966841503) (lf 136350985355308) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405471) (lf 1103463281961631756) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911075) (lf 7305766427282834440228) (lf 16040911075) (lf 16040911075)) (lf 1080963973643681803)))) (node (node (node (node (lf 1335429) (lf 1080969471201902603) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 1116994974249336884) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 1103489670912180246) (lf 12953526449) (lf 12953526449)) (node (lf 16712081637) (lf 7969876236634862157862) (lf 16712081637) (lf 16712081637))) (node (node (lf 80999653353768227677749252) (lf 702645111196188696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 8486457137089800208438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175202411205714526218) (lf 7305658325498614562824) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007269) (lf 8781541996272953114686) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 1026904285038542872) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 1026926274868412480) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901283135817486237712) (lf 7969786150348663422988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162395)) (node (node (lf 119307280490633) (lf 810742495758942252) (lf 119307280490633) (lf 119307280490633)) (node (lf 136902151184567) (lf 8855464092651374805076) (lf 136902151184567) (lf 136902151184567)) (node (lf 14161633435) (lf 7305766419586253045782) (lf 14161633435) (lf 14161633435)) (lf 1026906486007955484))) (node (node (node (lf 4630585349) (lf 1026932871938015243) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8412634130898297126964) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 1103496269055787046) (lf 14161633475) (lf 14161633475)) (node (lf 1080994217999302828) (lf 7969876238833885413418) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 139275) (lf 8855247886883911794712) (lf 139275) (lf 139275)) (node (lf 24741830492172) (lf 136351656525878) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336164282380) (lf 7969849198544423469064) (lf 42336164282380) (lf 42336164282380)) (lf 2007277)) (node (node (lf 99516339626131) (lf 1116987276057215004) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 1035940071326974024) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 7969885229540465754124) (lf 14295916739) (lf 14295916739)) (lf 3244331)) (node (node (lf 6862900449933387776138) (lf 8412553061706957799468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 16643866720) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510280784) (lf 7969759136447480545306) (lf 6510280784) (lf 6510280784)) (lf 94565113888779))) (node (node (node (lf 13221798021) (lf 125353386082400) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 8855464075059188760628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1103496271069052996) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856716849) (lf 8781623053369664536624) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 864774696171208728) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8412670162993851039802) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 6272559594774731063308) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3260675)) (node (node (lf 7822230218758660702340) (lf 1116994972638724124) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 125351439925320) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070630109332) (lf 936849887495585812) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162443)) (node (node (lf 4228112407) (lf 918828889097732140) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 1103473177297993736) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778552356) (lf 7305676355290286866468) (lf 6778552356) (lf 6778552356)) (lf 136351522545716))) (node (node (node (lf 9740205143286557491204) (lf 126450951569419) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515687) (lf 8486367065097252634678) (lf 1515687) (lf 1515687)) (node (lf 1035941177349128326) (lf 7674512142180183867400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091))) (node (node (lf 1187977) (lf 8412634115505134338072) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 1117024661466382394) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 6272586616372495335436) (lf 13893198023) (lf 13893198023)) (lf 3162383)) (node (node (lf 48929945346069) (lf 954848890023739420) (lf 48929945346069) (lf 48929945346069)) (node (lf 100617327796375) (lf 112157300359244) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 7969732112650693017622) (lf 6510288969) (lf 6510288969)) (lf 100064618266635)) (node (node (lf 10537345169) (lf 1117018063456993324) (lf 10537345169) (lf 10537345169)) (node (lf 7084410014100092207262) (lf 1103478675124649996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040911015) (lf 7674737337554715590692) (lf 16040911015) (lf 16040911015)) (lf 102263910105146))))) (node (node (node (node (node (lf 548869) (lf 102261695397899) (lf 548869) (lf 548869)) (node (lf 86871888822416) (lf 136350985437228) (lf 86871888822416) (lf 86871888822416)) (node (lf 860289795624386718) (lf 1103500665357533196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127008828350631) (lf 7305703377987562766374) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 136354878021734) (lf 106507) (lf 106507)) (node (lf 12416491657) (lf 1026920777310076982) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 828744803935240200) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 999913478834339920) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 8412670144302153367576) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 136352327336000) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 7969732107153134878732) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 84122774184073) (lf 1080949679992864796) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 1035940071595622476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 828755799991205910) (lf 48933972287513) (lf 48933972287513)) (lf 136349643497496))) (node (node (node (lf 1204363) (lf 116557292929096) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 8855301945472603127860) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 134702523777060) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 7969786166841337839658) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479126669) (lf 774702703623634968) (lf 112710479126669) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 1035927976699232310) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 855785093397463048) (lf 13893214411) (lf 13893214411)) (node (lf 16577781943) (lf 7674737355146901635140) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 1117019161626460184) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 8855464081656258527296) (lf 132504104607917) (lf 132504104607917)) (node (lf 131955422773452) (lf 972878683977744396) (lf 131955422773452) (lf 131955422773452)) (lf 3195173)) (node (node (lf 1269787) (lf 8855247897879028072492) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 1080980466318524500) (lf 106115288703129) (lf 106115288703129)) (node (lf 122059885199514) (lf 7674737329858134196246) (lf 122059885199514) (lf 122059885199514)) (lf 1080949681536499740))) (node (node (node (lf 4630683653) (lf 136353133191244) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 8486457135990288580660) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1103489672657010736) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856897071) (lf 972878686393663536) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 81605370723245044590002182) (lf 7822239225953552613400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 8486367067296275890234) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 7674737322161552801800) (lf 130305886871749) (lf 130305886871749)) (lf 770110)) (node (node (lf 117108525703317) (lf 8855247889082935050268) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 1026937269984591944) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 8781650055176219508748) (lf 48933972254741) (lf 48933972254741)) (lf 3309873)) (node (node (lf 15944663597068) (lf 918828887084433452) (lf 15944663597068) (lf 15944663597068)) (node (lf 32438948806682) (lf 1080989262411546724) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181492323) (lf 909828290133966874) (lf 7181492323) (lf 7181492323)) (lf 98960878764043))) (node (node (node (lf 581639) (lf 131948912312331) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 1080962874132480052) (lf 12282355879) (lf 12282355879)) (node (lf 954875284410613892) (lf 1103500669518282826) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17248952559) (lf 999903583229689918) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187857) (lf 1116998270905221144) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1026922976333529146) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 7305577262904345001996) (lf 7449747535) (lf 7449747535)) (lf 3211529)) (node (node (lf 3691192343) (lf 954848888547246108) (lf 3691192343) (lf 3691192343)) (node (lf 9002839869819446395028) (lf 136354877718600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376071191) (lf 7674737328758622568468) (lf 6376071191) (lf 6376071191)) (lf 3178833)) (node (node (lf 1564831) (lf 954857686116761644) (lf 1564831) (lf 1564831)) (node (lf 34638576148527) (lf 1103489669972656136) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 855785095276511268) (lf 15369543845) (lf 15369543845)) (lf 100064618414134)))) (node (node (node (node (lf 286739) (lf 136351924568071) (lf 286739) (lf 286739)) (node (lf 105563586494608) (lf 8412535051706494795828) (lf 105563586494608) (lf 105563586494608)) (node (lf 4362584112) (lf 1103486372243030036) (lf 4362584112) (lf 4362584112)) (node (lf 9076870067985174806694) (lf 909828290939273254) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 16643866635) (lf 1155211) (lf 1155211)) (node (lf 1515697) (lf 136351656247350) (lf 1515697) (lf 1515697)) (node (lf 48933166964745) (lf 7969669054559328321544) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 1071978769453793374) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 1117009266021662744) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 1117004870659440704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 8191102043237306908684) (lf 53331750395977) (lf 53331750395977)) (lf 3277077)) (node (node (lf 14563877015) (lf 8855464061865049227292) (lf 14563877015) (lf 14563877015)) (node (lf 9076653868811560468630) (lf 1026937269984690260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006204568) (lf 855785094336987158) (lf 136354006204568) (lf 136354006204568)) (lf 810733698323546123))) (node (node (node (lf 1597587) (lf 125353654517832) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 98962489540660) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1103500666968145956) (lf 13356277955) (lf 13356277955)) (node (lf 58830449360938) (lf 972878685991010346) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112711552835717) (lf 8855211858086892765208) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199679471754) (lf 8486529194683838267446) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 936849886690279432) (lf 1679437) (lf 1679437)) (node (lf 17249018073) (lf 8781587036667273412678) (lf 17249018073) (lf 17249018073))) (node (node (lf 29139004465157) (lf 774704902646890524) (lf 29139004465157) (lf 29139004465157)) (node (lf 8855301943827497320592) (lf 1117019164310814784) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 131955422773392) (lf 7453340366678639755276) (lf 131955422773392) (lf 131955422773392)) (lf 3211559)) (node (node (lf 10671595675) (lf 819749695013699628) (lf 10671595675) (lf 10671595675)) (node (lf 136901614280857) (lf 125351439925344) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510338079) (lf 8781623039076013375510) (lf 6510338079) (lf 6510338079)) (lf 136349911965724))) (node (node (node (lf 11074084997) (lf 1026937272333533268) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 1026919677798645812) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 1103512762401538096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110620845065368920025317422) (lf 7674701315354766327856) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 8855256894083166552088) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 102261695512634) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 7969930263337716285448) (lf 114912724033677) (lf 114912724033677)) (lf 17248952513)) (node (node (lf 99516339626117) (lf 8486322014807327686684) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 136353669611592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734747664404) (lf 6493992585651732906004) (lf 46734747664404) (lf 46734747664404)) (lf 3260741)) (node (node (lf 86322065875085) (lf 1035922479140896812) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 136354877751398) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007363) (lf 7674701303260138422298) (lf 15504007363) (lf 15504007363)) (lf 98965106982964))) (node (node (node (lf 1630343) (lf 1035953265466703883) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 7822257256844736544822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839556) (lf 5534653800828964536328) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177905) (lf 936856486981271620) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473609) (lf 1026904284635660312) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 136351924879418) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 8191020978444014092300) (lf 6375989319) (lf 6375989319)) (lf 3326217)) (node (node (lf 6715326495144419672198) (lf 136349911416860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 954875277631717452) (lf 34638307581975) (lf 34638307581975)) (node (lf 51682952757318) (lf 7969930269934786052116) (lf 51682952757318) (lf 51682952757318)) (lf 3318163)) (node (node (lf 14966579355) (lf 1035922479141093420) (lf 14966579355) (lf 14966579355)) (node (lf 4228309023) (lf 1103500665089097736) (lf 4228309023) (lf 4228309023)) (node (lf 61029808136231) (lf 972878685588357156) (lf 61029808136231) (lf 61029808136231)) (lf 100064887046198)))) (node (node (node (node (lf 1106053) (lf 105559559241739) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 837768493180338228) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 1103503964429336596) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712081639) (lf 1071957877524906022) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155085) (lf 136355549110384) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1117004869988352054) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 828752500516749320) (lf 48933703852041) (lf 48933703852041)) (node (lf 1728691) (lf 8781532989073698357310) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1080947480969609240) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 954868681233039424) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 8191120057635816423436) (lf 62128917192777) (lf 62128917192777)) (lf 3227927)) (node (node (lf 10268876937) (lf 1117019161894895644) (lf 10268876937) (lf 10268876937)) (node (lf 136901614297269) (lf 136353669709908) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967005387) (lf 972878684648833046) (lf 14967005387) (lf 14967005387)) (lf 85770967253020))) (node (node (node (lf 872488965) (lf 131950455947336) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 1080962874132201524) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 134702523793446) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 7674701312056231444522) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 7822230218754297856024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 1035927976967716918) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 7231979435594699227144) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445854497302812229816) (lf 8781587038866296668234) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 83418980840614172431630340) (lf 8486276978811053899804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557187619) (lf 954875276826345544) (lf 3557187619) (lf 3557187619)) (node (lf 680003) (lf 7969876222341210996748) (lf 680003) (lf 680003)) (lf 3326247)) (node (node (lf 10671579283) (lf 1116992774689177644) (lf 10671579283) (lf 10671579283)) (node (lf 16711622809) (lf 1080990361923141728) (lf 16711622809) (lf 16711622809)) (node (lf 6510329944) (lf 8191102050933888303130) (lf 6510329944) (lf 6510329944)) (lf 94562832187399))) (node (node (node (lf 13221601413) (lf 136353670029396) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137507) (lf 136351522226228) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289283) (lf 134704671424600) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080995317645164718) (lf 7674737344151785357360) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 8486340027006813945880) (lf 1695883) (lf 1695883)) (node (lf 1062946280693858444) (lf 8412634134196832010298) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 936861435992506508) (lf 5682263784414951669772) (lf 936861435992506508) (lf 936861435992506508)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 8412553052910864777244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557179412) (lf 131948912312392) (lf 3557179412) (lf 3557179412)) (node (lf 117112149942421) (lf 855785094202769428) (lf 117112149942421) (lf 117112149942421)) (lf 3227975)) (node (node (lf 2080595991) (lf 7822338316140471222316) (lf 2080595991) (lf 2080595991)) (node (lf 102816283967642) (lf 1103463281693196296) (lf 102816283967642) (lf 102816283967642)) (node (lf 6778798148) (lf 828753601907441700) (lf 6778798148) (lf 6778798148)) (lf 98963160465419))) (node (node (node (lf 9739988966106397196292) (lf 136354743771236) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 864791188845625398) (lf 12416589991) (lf 12416589991)) (node (lf 6912794691) (lf 828743704423596040) (lf 6912794691) (lf 6912794691)) (node (lf 16174948529) (lf 909835988728627270) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187981) (lf 136349642981400) (lf 1187981) (lf 1187981)) (node (lf 11745452199) (lf 1117019163908161594) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 7674521151578461880332) (lf 14027448519) (lf 14027448519)) (lf 3260685)) (node (node (lf 819742003734659206) (lf 1117004868243521564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107859607) (lf 1117009269511323724) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 828752501456273430) (lf 6510288981) (lf 6510288981)) (lf 3252619)) (node (node (lf 10671595673) (lf 8486529189186280128556) (lf 10671595673) (lf 10671595673)) (node (lf 106115691372719) (lf 1103464381473275916) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007367) (lf 7674701308757696561188) (lf 15504007367) (lf 15504007367)) (lf 136351656796214)))) (node (node (node (node (lf 1597573) (lf 136352327270407) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 864790089333997620) (lf 11476983971) (lf 11476983971)) (node (lf 17248559289) (lf 1103496267982045206) (lf 17248559289) (lf 17248559289)) (node (lf 1974501) (lf 7674737338654227218470) (lf 1974501) (lf 1974501))) (node (node (lf 81000833945388945089052676) (lf 8486204919017992585240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218878664867) (lf 954863183674900534) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291179273090748661770) (lf 7969741112153366380552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 7969903271426765963326) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 8855464059666025971736) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 105560230592576) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298487312) (lf 882806691430170636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195163)) (node (node (lf 119309428007061) (lf 7527082324569524437036) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 1117018066141347924) (lf 12416639129) (lf 12416639129)) (node (lf 14899888330) (lf 7305793441184017317910) (lf 14899888330) (lf 14899888330)) (lf 1026906483658555403))) (node (node (node (lf 1409392645) (lf 112157300195339) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 918833287144243252) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 1103500667102363686) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 7969930282029413957674) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 1116991673835356184) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1117024661197946934) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633050636) (lf 8781505937789120135176) (lf 43985633050636) (lf 43985633050636)) (lf 17181868268)) (node (node (lf 117108525670547) (lf 810733699665920028) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 112157300195400) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 8191246158425383026700) (lf 14295916691) (lf 14295916691)) (lf 3309867)) (node (node (lf 1286173) (lf 1116994973712465964) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 136355548889184) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 8191120065332397817882) (lf 1859683) (lf 1859683)) (lf 136350984929291))) (node (node (node (lf 1105927) (lf 126452897726560) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1117018063993864244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 1103500669115629636) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584202832) (lf 882809992917844030) (lf 7584202832) (lf 7584202832))) (node (node (lf 1433759) (lf 864774697781821464) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 8486457139288823463994) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 6493920523659648335884) (lf 1695823) (lf 1695823)) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 864776896805077020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 1080989262411497544) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 972878684514615316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195211)) (node (node (lf 6375596055) (lf 1117004869317263404) (lf 6375596055) (lf 6375596055)) (node (lf 4362592315) (lf 1103475376321282056) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 7969759141945038684196) (lf 15369789637) (lf 15369789637)) (lf 136351521865739))) (node (node (node (lf 9740205143287027277830) (lf 1080990363466727526) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368201) (lf 1116998272918487094) (lf 1368201) (lf 1368201)) (node (lf 126457193447558) (lf 7969660047360073564168) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 1071965575314260038) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 8486421091800106762264) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 918839882200711232) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 7010456379322219577356) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 48929945346057) (lf 8855392004271011168284) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 136353132838988) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 828753600967917590) (lf 6510288921) (lf 6510288921)) (lf 9060286475)) (node (node (lf 12953297049) (lf 1035922479409578028) (lf 12953297049) (lf 12953297049)) (node (lf 864796144299327662) (lf 1103486371706159116) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16577781959) (lf 7969885242734605287460) (lf 16577781959) (lf 16577781959)) (lf 918836583665713163))))))
set_option maxRecDepth 524288 in
private def p31222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc7685003820a3b6a05dc08f017502de04780b686cf1a841b343698d420da2256c095095909be036826e855f024c15742a781260a9a154c09305510aae04982aa9d93024c76442ad81260ab22aec69f0ab905be035816e82ef01ac0bb40b5811e02d2059c08f016502e604780b882e301ac0b845e98d3a17a22b1c69f0ac5157e34f855e8ab71a7c2ad45618d3e15821b2c6a106c90dae350836a86c71a841b146b78d361ada0dec091037911fe037847e890301bc2404ef38d423bca777c4371ddd3b860288ee09d7b01b475e500186023e0a7ffc11302e701ac0b94f7981de3de27fec1e502eb01ac0ba4ffb81ee081a7fcc06b03ca062c0b74f638c760b4239dcf630e753fde31d84d488fb0084017847c9feb19a42974ff383d2081a241c06f09053fc635a85929fdf07a42d84fed9df616c27f5c20d1fd303442d847658e921d9238ec7790e393e7e04380eb0572010404e4735802a3e7c39a4fe783ca0392765c0931d953b4e0288ed284bb019412e470381fa020e0348082818f1c0c0634fe5820e3f8e27c80e48ee33dbc050431b86360392387c7710e1d3f8632e851c9fbf040c0724fdd8eaa1b92335c4fb0cd53bf60308efc9fb70e7c1c34fd98b8e18aa37fc0c70ebe1bfa251c42d09453d867b080c69e8b0b8c7a2466b85ea19aa3afc77b0ebd3f5e04982ef01c91bf603080c70dfa1de4372807b000a3d227eac32901c93f4e08182069fa30dfc2034fcf8b521b1a7e6c06d05e203927e5c4930a353f261b78f569f8f00dc0504fc58dd21cf277ec3111dfa3d127e0c4e100c210b47e04fc380c23f0624684788ecf1d9c28e4fbf81ee0392383c707018d3ef606386fd0ef21b9403d44a38c4e128a7ddc6fd018d3ee633b852e8ad715ac3414f499e9209727d0cfa10e693ed60308fb49f6f1ba43a2407f80c201fa7dac03b00ed3da60308f3e9eaf01847b4876f0e6a096c00780051ead3da603086ed0e363da27b0cf6104c11b6600a80c70db21b5a39fc76f0e7d3ece0898fb180d607cc0b8474d8eee1d323adc7490eb53dbe7b780c69f5f1bfc06346df877a031c36f81a89f5b0184074809d00f23eae37486f485370ef414d4fa985e6100a7d3c08b05353e963b687490df53e8e39f8fa18ede1be27bbc08f01f20b247bb4f9f8ede1b827cec199084519ae33586548e0b1c140634f9b866a0d5a7ccc6190cb13e5e14482d69f2b0cd41e34f938732108a7c8c271070d3e3e2d586c69f1b07b42034f8b850a108a7c4c1e708053e1e19d83e907853cf607b8f3c8e171c2c3bd86e69f0b0cd41e14f8389f603923acc0f50eb13e0632c86190ca93dfe19a83548e731de439c4f7d842e17bc13147318eee1cc2374c7770dd13de60328f789ef704141064b2d81c2101a595cb2b0c8a2cb277cc04d1df13de601c80768de71dec3794f419e820c3a7bbc05501653dae0458065042e3dac14e872f0ef61cea7b0cf610e613dd627b852e9ee701947b54f71889217727b7c6fd0ef21bc27aec0eb05720c3a3acc08f009602ca396c937128608bc4c546e38c86264a36ac72d0e6a1b5437186e50eb23d72380c701018d3d767ae807a8eaf1ddc3ab4f6d8e6a1dbc3ac4f6b842e09727b4c077000605a27b3c09d061a3d963798f638ef61d0a7afcf5f018d1c5e3bb8716965b2cc43248b2c9ec31ddc3804f5f8e063bdc0b447478dc61d1a7aec00708f13cf604781d11e791c563bc87149e7f01dc0638f3f0dc91c8e3b887229ea73d4c3964f5b83ae05a23b1c7790e591c7e3bd871e8eab1de43aa46df8e3e1b663bd86fe801306ac38f87230db21b7c37f8763018e002424e4f598832100a38cc7190ee21cca7abc16900ee3d5638a8f538ef21b927a8c77b0e153d3e1ed86c49e8f024c7a34f4d8dc61cd27a5c5c30c513d2639a80c70dc61c127a3c2f905553d1610b825a9e870c347a0c0c70e823cfe3bc86fc9e7b014c0594401819e101a1ffc40101be0ffa79dc0e10805088e11082230d313ce628b85b486a7049411583529e6f029c26e4f2d8d423cb279ac30308153cce082820a9e6314d42a54f2f88ea15ba796c33d06c93cae2bf85b69e5307d420180e30b613c9e352869b0d9a0e7435b4f25843a00ca791c1451e431a6c19f83af06c93c7e34f833f029a0d92757c64508ea3aba78ec57d08ea3aca78dc16706e13c661e983d506960aa278bcf130d313c5633286be9e2700b401785d29e230be41534f0f85ee0aa2298c63708ba1352293c52701a214c2786c5791e1714d42a44f09803600bc2334f0787a60f5c782c09304320be41544f0386be045c0ab4f018d420e941b14eff8226055a77ec72d0ef21d0277dc0d101c2081a23dc06f08f53be603480fd032e020a77bc7710e313bd623e85f78bee17fc34c4ef3867e0d8a778c0d701ba00ca10ec21b043a1a62777c06f09fa11ea776c6b51dd7068c2ca4ee981fa07940c582049dcf141c0724ee589c2147a771c0fd03ca062c1034ee181fa3b7e03481a101053b760898158841f032c06c820a8413083c06682089db713e42974ed981be082a76bc103065d3b56037842f08f93b4e034810101053b4627b847a9d9f094411f80329d9b1a2435f4ecb85f60aaa764c21f054d3b1e3448ec58c761afa761c53d0a7e00ca760c3070cc53afe19d83dd07813af610f82f704dd3aee288851716fd) (ReplayFast.packedGroup 6 0xb4a8b2c5c30bb1458e35086bea2c3085c369515f8a5e13628aec03700f23eac3bb515b87ba10328acc02701a605da7aacf5502d1455e02b80b6a2ab1924362515385320f028a8c6b9229f08941138698a29b16c4066852ca297019410986d2a2930234275876ea28f0ba40f08700a28b084c1195143874e45060a4836aa27f03e416080b6a27b07b41e681bca277040c0f380e4a273040c89bc1e901c944d673884931d0944ce2ac858ca2631414240512f89ee14aa896c2ef057e44ae10c82a6a253013c041512788961772892c5c30bb520ee8928823089620ea892c44d088e20b2891c17b03023632890c10501ee33aa88fc0370966027a88dc2b52235447602c815ca23702747d18fa6a233189c24f511783ae04440d45011a0221bd288acfab0139419e07480371e6614a40df9066a04f011c813511381260be4072511181de01da887c4950a8e01e43858134a21b085415b8fa6a217173c884c6a70d31441e06880cf0ca91cee16d830d0e763e9a882c1eb023605da86dc4fd21b5440e0f683cd05f20ff2880c3cd1e2143fe35283970d6d43f604d84bea1f718ac87cc3db052e0f4282dc4030796416a165c2cb01f202da87bc2990c8638ea87ac3f121e70d141e850f187d21b1a877c53521db15dc2a550eb8b821762874c14506c9439e1208362a1cb05341d38364a1c71b3435f4161822a06f20adc1610036056a870c6430d8922161d7836491030be4202487d8a76156a437c08d011621f443790b5110121be442869b0d9621ba86fc6cd21bb0ed435b50db886e120a86cc44b1e19435e29a854ea1ab1b2c35f50d3810e022c237c22f05791196232801f08dd43462628526a19f132423750cd81f602da865c6950bd1432629d855ca18f0cfc1eb50c58a7615821e2c3df0789430e043808b0575430619f8368a17f0e9c1b550bd816242ee0da81d2a17309241b350b788ba17a285ac6430c5942ce0da85a0a1630be420150af8e4e1da2856c6cf0d7d42ae0a88560a15317342e58032a14f14242de50a58a76167a7eac3171fa921be43786bea147054c1b450a1828e157215dc3070575427e09881c6a13b1a7c35f509b84320aa284ac08d010e425284cc08d0116424284bc31f0845425628984baa127022404381c490df0234045863110de21f4848c5c30c5d3e3617c83cd1f19423e04684ed0edd3efe0478fbe9fc7015c05a4fdd88f23f7403d4e5583d204147f14e539caa396424a8e529cab12242478e54a11b012c05a508b83d6046c0de50898c76136a843c121067e06f2842c1dd06de05a214ec0ef05c6085c14e5083822a078c0e581bca103079420c820c85930b240e88208a0ff079c106507d83e205c283dc03b00f5182627c85b08c07180c3048698a0f3174c34c42c9883a3cf40e8805305960b2482a869f20ed10ee21d84390d311b7e04582e50dbd3d4e7a9825c8e330dbc0858f450e3205a283bc4210d7d41d600d8170a0e7084c7da8f5304b541c619e8362a0df01ac0f880e4a0db00dc24984b700f241ae7d5809ea0d306341024fe780d63f9a833c4af013d19c633c86710d7d41962e085daa0c703a401b8076a0c30b9c380505f8c661afa82ec3bd03b206a282dc403080a41661a283d6a0af0fd40724fe585e607d47f24ee783ea3b9a82ac15902c2045c1b1500183e201ac800505382e24146017847aa09f403c235504d8a0e4092825c38306f61a62824c50309053b9e1808ee6a08f140c2405045813a04cc38686f4a08710bc820c50308f540ae8158132a07f13dc81745e18bc21a6281ec4b7013d40ee0c68174a07340dc07b852ea06f19cc33686bea06b0cd41e05033819e03342015031859a1afa817c42f08f540b6018846887870cec1e1502b8e2a1c223b3c76f0ecd40a60168252a04f151c09a50258602195a811cfa301390a7615a8037053940860f88174a03f0874129501d8dd201ea804c0ef092e402280dc0f702f2012c0415019884e11e280bc4f7090540562f3846aa0270eec20483fca0231ba403b4fc5885e11aa14ec29d1f8a01da807c43508661a62806c055059a134c05b500b80ee3d547ad50098cba139c28e500786021012802c33306a93fee11987290e793f2e16e8f6781d6010415c8f669f8f04142944fc38892144425c4fbb822605c27d6c7311e890e360e88ffa870b0e14348838c9edb09847b68478801302340044f67810e3d9a3b8c0870ee13d260328f489ec301947b04ef580de3bd277ec2dd1df91b5603386d48537022c14d4f7d81e23f2a251c08d09453dae0338f7c8ef7021c7d6477989c63f0a3bbc0871f8d1dd61718f6a80f7018403d407780c201da03ec06100f901e60308078835302240d4425b80ca096a050c08701410a76045829c835702240d541ad811206b223cc06708f10276043809c893f023424f425f80ca097a131c06504c50986032826082d3018c0b4449d811a1272250c08d0941027e043809e8ee7144c25c46db8eee1b6a394c7770e511c363bb870c8edf1de47dd46d38ef21b4a3aec7790eb91d263a487748edb1d243b647538e921d4a3a5c76f0ee51cae3b7872a8daf1dec36b47278ef61d2a370c77b0e4d005637080148dbb1b7400a46db8db6005236bc6d700291b4e36980149e8b01947a24f5b8222018c7ad4f0f81263c3a788c0931e213c0e02c8f029da3)) (q (ReplayFast.packedGroup 6 0x125c75847858f0a324424b883b04ae01bc03585931b5235a46c3c17b0f0d1e1606e80d91922125c6c3819f0f09366630f84689b0f324424b825701ba03642c987858b621e12665c5e30d7d324641d806900de47746654c798c7602c426e486d842646ea42fc19f0ab2165241dc48d0916095c06e80d900d216c441d484b8346083241dccd1196620de0d185929063067c2c9482d885a12723c1c22f0bb9095e06c80cb1d6a324412b86b50f0620b42c4820c905b01bc0348025002e20b465591bf23c920b60348025002e12342428c789047479465547e7802600147ee47818666460a12bc3b30f72324475a82570b121e02228c03d00f2114439386e684af188412b454d87b63e3a12bc61b192215d412b882d10da3cbc42742578fce20dc12b81250fce153431188548a9b32442ba854c8fcf3ad46488257024a15d43f38829109621742a6c44b0a6a15323f3c1250a2e43bc413425784ae32442ba8eb5004a005c3c187f108d6184c30e88230a2e1f9c42a482380de217c23a8d5a8fcf3cbc43f4783992215d42db882888ef124c6cf42578c36208c01c8783107601ac0ff8eb501e21ee4037805f23ba39f46cc848d02161dfc41380790f2e20c4372847702621b4c3e2825723821f9a442cf8b06d520ee06e80d900da16c470a47838f723ad43c0c6230f061e02411c7b90d9a1a6c06c8069004a005c4118781104e07fc3cb81310f8a221434b90870c4211ac6548c93107607042d28c7109961afa411c069004a005c4118c79a37e32a2411ceb500de01a42428caa8fe301bc3f8848d092635923f8c06f00d231ec2428c788f7301ac64886b500da1ee41c287ed87b61b1a3dccc910d6a3ad48ed87ed0f721234249806f00d6364c735817b0ab2356a3dccc9123b61ad43668eb50d3620a43f381670c4220b435f87f10f72208c28988378c4620da3dcc7c500d6472431d8d77045e1ee23f8cd8702a61fc26c3c1790fe7036406582068fe3036c035802306ca0dac19f82410ff61ee415488330532361a3f6c7ed23ce1f9a3f6cc910d6a3ad403780690fda145c8f387f30c2e1fc423a8caaa3cf059c64886b500d601a464347ed8fda01ac0348167190d479624684931cd5478e01280170bc611aa8edcc9123b305e42c64eb98c721afa6d8c12d0aa132466488eb51b623ac68ee878580de01a4668848d1d611e0e3c185170f0936c66d880d901961e048e791d89b6332441db91da84b33ed437282590edd324675a91e100d601a41db91dd034a3ae46d886b70d9a083c0a38c91092e209a6d8c0dd01b61a8c3118657192236c424b88370c8a20c28e0c6a5072e470264ec06f00da01a4245849719393ae62bb857910513ad675a83b71d720364065820ca3c347842bf8581105147863c1857d0f014756393844e9d730ecc75a4c9180de01ac0348cd1192215a46654eb5a3ba47526d8c06f00d63ae475a85691b61477e32286c2a3bb037406c85b0a3b3037406c806b23b2476c0bf85b11b31476e06e80d90b623a2a8ecc0dd01b201a42d88cb2a3af05ec6ca51d58d3603740658e870a5e4354336c0dd019619b28e9c0cb01ba474681b852ea39f0ecc10651cd996636640bd8d60a3970f8436351c9802e008c31b863b04a5471e09a870b8e1601da8e2c639049a470e8658362a38301b4035833d071546fe310846a9e5f14d479751bd81ba032c7fa51bb85ba3d2236ac6d504b908a63498697045146e61a283d2a36f084c8dac2eb04b946ce28d901da03a1daa8d8c04b01ea020a8d7cef1090546b62828482a2370384068818f04193f4617e8fd08def034406786588537040c20c820a835304340e081aa80070ef415a829b0352000c007911a85371c94391873f0dee0a6c002809ca2370b6c88d51ab80c6077c38251a981ee073405951a7887e1a623bac18502e1098e1718262861317bc0468627042e3d2412e87750e6e0c243a4864ea34b46943c6812d0f35469609581290f99468e35283a10d6d4686225919f8b86175a8cec3951e59466e22485d6a333079c88951978b82175a8cac34302820da28c9c63b01620b4a8c8c3e10819463e02b80baa31b108c8c5c3030cc1462673a8cb5091239fa8b4cc9b1c16122470648099c06383c3138e16900b1e248b4822b048a20148b28808a2d31e24047809322d1461e0928358901b20343c44f53811e024c31c824d05a920360478093063e200612082ce8ffb09041b547eb8d9a162435b47898fd61e2440947b39ea601ea3c4c7eb0f12188c3d9880d1002035c06487fd0a5e145c04780931a4a38b415a82b71c8a0a146f6518582561eba8c1c5c70d05460619d83e922a5344615c8d10a2ff144432f47eb8fd616a4733c0950122168a3f5c7eb0f12035c06a80d3080e16c41f48e668fdf144c2da466d8cda14ba3f5c09501221fbc3f087eb22fe16a42d1517f8aee16da8bec3e921ed45ee22685d6a2f318c435f51778c7e1b123c4c3b30f1145d6096835690b70ccc42d517186660d5a8b7c08f0122074a42dc12906ad1fde1178f7e8fc30254048916a8f5f14d42bd854a8f13204c8b787af0fee0cec04a80910b4616942d485330a76216c8b88789074e1f848b9c13106ad45c60b3857b0ae145be3fb833b011e02441d287e103a604941ab516d84563dfa8b5c53b0b4945a618f82ce8beb17d434c51678c6a) (ReplayFast.packedGroup 6 0x3984174836f0efa3d7a392c06f01ba0364065850d0a5e46f4690865b0cee39fc07480771c860b8437386ed0de61d1c188840920cd11de14d806f00ea314c8e991f680eb0a6c0cf80dd019601bc0358025002e0a3c23b80750e4a448c72c84971cae3664037850d1a3603a401c84af0f0e1b9c03b478781d201bc0358d8900da381c01c80210de6027c0508289037e07046f18dc3056e359c7129073227a0dbc725472580ea11dc8f1819f053600e40378025002e03bc392817b02161e1c2868c9d05ba3de437286e70dda1d8c7a886e10e8e0a246fe821304ba17ac3f984d319ea11ac2ea82350d7e107c358861f112533d63f980d90196005c2a2845d026a06fc05982b1061a0c3c204865b040a0edc31247f38196009400b80b508ce06fc70f47878e4a05ec077803900de1e1c64e8f790dca1b9c38a86f30dc20a246fe87f31a76125c69e47f38426009400b87f3057212bc11a85d508d11e1e06e80cb004a005c6cc84c1095e05ec07791e3007201dc37286e70e2a1bcc1448d0d05ba1fcc3c3903720051fce0378023013e02840e08d4b05620ad46c38db3220237723c3c06f00be34fc69c81df22911c96077803900de01ac6d484970302369c03b86e70dda1bcc3a3850d19ea1c9425780a105720a246bc472580d601bc0368d8105ba03740658025002e14ac234865b0bce0c3c15c8d788a1b478c06e903880eb11dc8f1819f05360a3c037806b03463f7435a82890f0e05ec03a8da71b1235e48e78d9d0e4a33d43f9850d039a04346ba472580d601bc036817b1b02068c01c80cb00be021c15c83b9037e04a47f991451b561ca4272914687730ae410982dd1ece37d420486f50e521cc48a2825b06a20db41dc450d80d601bc0368d8105ba478c7ee8da70346032c02f80170fe607349008d750e4a1c8c04481d90e8e031c28684e1061e369415884c9016d4806035806f037e07346ba81d90355473e20a884aa37f134c2344df5857202723c3c6b503461e1a0b4c1df02d1361e037806b1af237d4085908488ef0a6c037819f239e46fc35a81a31b0e11da8fac307082111de037806b08ee369a8f0c44b0af23aa28e7c06f239e474a7eec0dd019619b47ee852ea39f1a7c77691f4a37f46fc24b84951d4d46fe75484931d59387e2a281349acf01bc01082dd05d20b8c725913d1c4935960658017058a02ca646c08b042e1b5a645c03f038204d2644c70d0e4131fe3498560853701a40378cab053601ac6458c7d0346332263ec5670fe315f48df429b80d201bc06c80cb23c233248e78592833f31fc41b80dd01960a6c297819f00d22f8c81b429b833e387c0378069053632ac6548485195d0a6e70f819f0fe20a6c63f483180d601a4644848519191fc603487f118f9067e4188c7f106e067c0378c5323a520c64188493033e31fc0378e790536359a6a5c2b9014120c663f8e1f033e01bc7358d6505371ad4418419f833e05e424684891c3e31fc7f8806f1d6231448e9419f89120a6c70f8c7f0ada01ac6c88d4b0d6a067c3c351ff86da3d8270fce1f18fe20de35a8836a3fb084c12d4ebf85323afa8fdc6450be147be32291ed87c21b1270fce1f2377478c8e94e1f98fe01bc0348e1f0ab231dc6ad848d1ab9387e63f91bb1c3e35728ddd1bb00d231fc2468e1f18ed46ee63f806f1ab6387e0cd91bb0d5e16526b4c4891ce131fe14d806b00d247ec8f78c7f1c3e35a48ff85651ad301bc034806b1ad2332270fd1ed00de01ac8fe8e1f092e159c6d34e1f80de327472c82891c3e37f28fec06b091e12342b68daca3df47f490080dd019601bc297920323de319481b51efa4060374065852f091247bc81b5203a3c215f41db8868a40347f414d806f00d6480424785671b254806037806b1cf615b46cb51fd853601bc035806923fa33248ffc56d191d47f614d806f00d601a42b28d698ace322a63fc06f18fe47f46b484971acd47f6247848d1add31fe037806918fe31ea8fdc28f23da03740658fb8a3db01bc8f691f7a3ee123c8fcc48d1d0947de73d84971cf147d6632849518b547ce10b8f48a3e308bc1ad51efa3c6317a6ecc2e31ee536666cc852a9127224c18388209a1b03bc037806d1bb2343401d82b920221dda8f6c06f00d232ac658848b195d47ae3708742a3d318d435f51e78e6209728f1c025002e1a7c34e846aa37715648dd855923c5476e1ed91c1836a46e270fc0d9019601bc0cc8207041a06fc0e884091f9634f264ec06f00da388464e8e1e9bfb37fc24b8dfc85370a6c8dfc25710d131fe63f848b18f946ee010801722c605728c1c75f0e5d3f261748fc8a02b42b41064fdda15a212a14dc29b1f1715f42da484b81b2032c4254eb5806e3cfa758ce791b3f12247374785804a005c80a429b84ae01bc034883b0f0a32ac24b91e51cf60a6c6ad85590b150a6e3c2806f107601a465584971cf647940358d9300da3834285850f0a32145c12b80d902f600e40858d9f0dca1b9c37687150de63d443a390851cc23ac46908eb5053606fc09a85450b153ad6035806f1b2601b470680cb00be005c72182dd061e0ac405b80b3099239dc046876f03ae07346e24eb180d201bc655803901b2008c04f8777037e07041588dc522020a6c71582b51c85367e034806f195600e40358d9302f601da648d011013d1e1664887850346))) (q (q (ReplayFast.packedGroup 6 0x427c7ca89592122255a3cec1a7052e025424d82a1037203943d1909f21221e723d1d09f0f451e3617d865485830b0404b859d034e0a5c24d878d005a06ec15782fb0fb236ac6d981c5216a251a6d9c1c5128936ae3658daa9b5f18bc33f85c3078e28623ecc6bf0cf61a6c6d7478d8582025c14b8095093636cc6ee86b90f1a1f64019914f1bc637f635586d09bc71b346d747d98faa42d43ec478d834e0a5c04a849b0d961e3401982a31b5736ac6f18df58c5e170c52f4de3878a286a3c6c1c50f19377635f867b0d36370e14b849b1b5d36ce17d8f809b5f29ac85a8a689b571b3c5144da981e246ca184c2db0611000e16f80028dbf076436f4c9d808e32726d3c449232d369627c914c8e33077438c4da381de3bf26d0c1032101322e0868c8a9a9701046a54d9d83b606b26ccc0ed20793636179913a9b1703b483644a389d2128a3f9c2e71ed51dee01b877a8fd713843f9477583ca1dd21dac3b50fd536260f88fd09b0f07d4803477781d21dda6c2c33f07a1360e0a2919c9b030bdc76447c9816a015c3e44d7d89960b1c6bdc7c71a7602da6bcc05504a535d630c84829acf12b429d84310ac135962568031087a42cc1564d3b803a007c69cc2a901c612b268dc5ef0da934360da85a299ef06d4438c5a10d2e0f5a41ac08901163e523e4c05321891f1e06780d1055200c425647bd906a1f1c043808b0f9222243de863108de21c23e4c7c7106a33dc3e44cf98a0e0bec0724cf7811a022c30c886f19eb171c31747c98f9233d4257863d011a022c31785c719ed33d631c8635213221ca3dec8890c6a1ef241ac7c70fae1f2467a8834999706d444947c9811a022c3e486310c6e20f641f90b510811f263e4883d0c6621cc43887d7811a022c85a47c9a1a61f5c31d87c88fb70d141c347af825a1eba3ebd0990f791f2684c883e8f8f1f2404680870f8e1f5c66587da99ef18544374cf5811a021c665c51109751f4e2ad868f0d6d1f263e486370fa51f5e31887d38fae42643e94c9d8a8e04da646c69707151f9e19f83d28dab1f9c36a4263842e098a642c44d2249320e22690fc990343ac2ec85c3170d31f6322864316c50afe1eb82bf1e0d31be5d2844d17111e1e01b8786983b084c174825a983703d484648938a761682434c1ef02c1212e34c900f1077174401948318d9e19ea3f9c429096212723f8c5fb23591ee610f8f0e8f0f03a488a80768ca7453c157465180724442286c1f1080911de32880e30ca5107e02b80b2883b138c2138491096e010c076857b0afe113c857851a853715ec2bf8b96833f014404140dd86661a0a03ac5ef2369009606e80cb00da01ac0cf8075053611dc012841d091e00e4244848d1b0a368c6d6850d051e33e46c680e90a5246f42578daf0bde0a246be8d4b1f4246da20ec06b00d2323c2b287f0804b01ac0348477053601d406c80cb00da009400b878717b2320c0d18fdd083e212c10387b9081210740df8c850512320435f8fcb0bc646fc637478781ba032c012801709121fcc3c385290f7211a420f8cca8f0f12243f980dd0196474424488310fe61ee42698786906312243f980dd01964744246806b01b2032c0368d8319ee068c144884b040e0a3c6bd8409037e3f2c6c547f380d6478c60e47298dea1ca411a47b980d620c4244848d1b4116ee0e680b488ef16ec23b8ff105351e1e35f841f883e212a3c2c69b0b151c96339852e8cdb0db488145bb88ee068c14d447780ea15b403a866d08ee123c24685ba8cdb21a42b6825688ef31f403480d901ba11dc2d88cd088ef15b403a429b833e01a414d84770cda05ec0be8cb08cdb11dc03a806b00d2321c2478d9688ef067c14d817900d201d4035866d190e306c246847723ad19b614d817900ea0364065856d041a1ee42c9447781ba0364065866d202a14ba14dc07500d601a414d8c870ada0a6c034807508ee20ec657447780d20a6c5f191d285370a6c07780e900ea123424484771c8a39042868d1888ef03740658fb900ea123462a84770cde19d435f447780de01d42468eb1053603a4692819f00d63654085806d1c22315401c80db01960a146f6821308ee134c83b832f0162083a23bc0cb004a005c23480b70fe6175415887110e5608d214dc19f007201dc37287150dce01d4246819f00da01ac14d84771b2a384408590851cc61c940cf8075091a01ac6ca810b23c63d443798039004a005c3c3846708d215142f1878502691e1e25784c70992349404f8785837e083c3bec41b0d7d1c960cf8075091a01ac6ca810b00da38443738f510dca00e402f8025002e3a04046842d229632346f68e2d0f0a179c2a28469026a04dc0df83511aca472426c4477a3760a6e03a848900da382c2468e6f0dda1d1c372876301ba036c065806f00d2008c29791bd0cb619dc8c48e410bde0b841878f7305620aa4714407581ba032c037829b00ea314c23b91e523a239e223bc29b00ea01bc0cf803900d6364c0bd87251cf203c4085806d1c1a01a402f802323ba39f40ef84e50efa11dc72182dd1ef21b943b7808b010e02247158d211b8a0a54162910088ef01d414d819f00d601bc6c9817b021600e423b87251cf203c48ee8e7d03be13943be80d90196106410581bf0f0e15148e34787804a005c23586210b151df6035806f1b2601b4706805f070a) (ReplayFast.packedGroup 6 0x1a4c34b8ec707a60f6c0f3841b0f2e005c036806f02ba06641c590070c1e1e743e688530fd21e04428479d8f3a36cc16b8303081e43bc40a479da1de1f3a3cbc0331b1a19d602c82d687f7037c106405f852e126c02f85a10d121a3c349854307f619d43ce8797109e1f14253878d043e12a414b849b08f6183c85a8cf51745213e14b849b0d7e38943668c17175120a61ed90348f3b12a414b809509361e7441486bf0d96213c42e886110c9213e8488b9e905342b414b87c595c235cc58b479d852e126c3ce861d149919d602f83fb043e16842a186930d1e1a2429984a709520a5c04a849b10521f1433a878d109e21740af8865043217a4221847b0c1e42d442a8987176e2d5c098864912b1213e14b90911c0e42d467a8bc28ceb12a404a884f10ba219410c85e9099219d435f484fa15a0a5c24d86bf0d9642444278bb30d963e3c4b0c3df15e5213e4b0896316391f162548297012a126c3e2895510ba219442782190bd1213e22190b51e1a28da3e2c4a90d7e1b3c14b849b109e21743e28861843217a42648674909f42443ec8a190f4e288a414c05f0b4214cc1fd88291d9a218414b884e90c321843668dfc9c4b12a404a885d10ca08642f484c91c3f0c7c16b4e0788f6183a6fec999026243bc5de4d7387be40d26b5cc7d16d1256623a8d6a90ab15dc2a4484f92b2213c4b1885492b335cc4b183df12b135ce1ef8aea92c704c48774865855e036c0194861963e381c4b14855a06a2562427d03515d520a63448a1b14a61e9c51286bf0d9a29a23d3c3df1f1d0fee2d085430d2e1a4c347868907a61afc1fd884e8f2742d45e543fb85460a84253829710521e3441483db0952025424d83fb1bfa305c42e8033216a21521fdc829094e12a404a849b07f61e4c42e815f006601b4037860f216a1e9c4324793a12235cc8778131216a263a1fdc3db10c200cc057854d130a1e4c09880e507f645c45544e07826243b250bc13122e120a6365809509520f6c24d88290066217450b90911f1e2eca6fecf8f1725285e7c78bbc90530f6c0128f8f105121867c7886092ab4244316864314b9213e2d0869707a60a8c2a18693052e213c25483db093642443e2885d1f1e293a42ec461049e17a23e2c0950f8a00ca427c3db1f1e294a413c67f06ad17864cd813117550f1e32286c485830c9c418405f834e0a5c24d82c100be209c1e385e112aa3e54317884f15b50f1e24d8297142e294c317867f078d209e25384a9012a21744138de3804a20a2413c2a30376209c019846109b9217615181bb094e12a414b809509362174392879b0066378c6b987939726261409887929bc7149419484dd00ba0b5a3c9c7931b6708ac1ad4d73a12242d45d8485d852e126c3ec484f8cfe45ca392c861212221722f0cf9515d5017e16085e100bd19e6098835a8bc319e42538a150e4a17823eac1a7038519e62f084a7095202543ea8827019614bc33c8c0a8f8b00943e24827854606ec3cd8033020e093c16b47d5854606ec2f084a709520a5c04a849b104e213c3ea4c17a12242d45ce4827904e1782609c58316c1303e2c18b6a904f14242bb85bc8fab1e6c3ea80328f2f292c85a8a488bc31e5c530809509ba167425488270bc2303c6fe86758cea179c16b4c119efe2bea607c6b920ee302e12282d68bc31ae48a882af01b60bbc01982d7024217825ffcf9515f5209e530846a8f2f137425384a9012a06ec1518797104e2ffa3cbc2a3037613740d384a9012a302c2308033004a1f145eb87969817137425384a917fd209e2308033004a209a427c8532122213a5ffc09508d6005c02e87930f352fde28b85bc97af04c40e147a38c5e175c52d405f80be28543d1421f843e0bdc1574a61803a006c15780df0379285606780cd055e00b40de497994ce28d453085171d5d1e8e25382c100be1e8a42bc1e304151e8e04a87a28fa30f7c7c247a38f460bbc3e847a38f460b5c10c82af01be082c10383b108451f4615780231119017e16084a709520a5c04a82b103760f3c1e682a30d7e017c3cd80330fa21f56083824305ad1f4626e805d0f270c8416b405f8d3a1a1434d849b095e005c035806d02be0e3c4bc84c10fa2215c037806d00d2017c3c98a15234a04c401287d4942b305c6078c111816304c5eb81e100860ba427780e90ee11e4e036806b17fe2fd45fb8bfb02620dbc3c94979a3c613723eac06d00d601a43bd879317ca2f741b78bd88fa31f4484887d48583129c25484c9098a02bc05482c092ab3e544aa488d83c603923ecca4f2122294a3cdc2a103720392160c0950f460b1404b859d034e0a5c24d82c10f36422c3ec869d0bd21a54346865305ee0e3c4bc8a150c3e223254fc6491e3928565708a9f07d23e124bcca151f0e28323ecc1a7052e126c3ec9091038a25e2446cf95216a2b8a43fc2fb1f311f660e2897c8f470be489e81ed004203923ceca45212229223cdc1a7012a06ec1518033038a1e6a160c2c5012e069c14b849b05821a742f486bf0f3a21fc3d1861f0c421b423d1c6cf0f46427c3ec487f8bd2089c2df8297012a126c0dd81b90066082c366862f11191e9e3d3887f026219242d58d728f3b16fc0d38297093618bc6d942c1812e1e741604ddd8a9636ae34083568fb33e5485a895a8f47427c7ca89588f3b069c14b849b0f3a)) (q (ReplayFast.packedGroup 6 0x185c4a150afa15e06d43e685a1176643b634b90d78b561fb41e950af8c462642714ce2919ed423601191991ae7029c6b981d287b3017c85783d9211a435c871c22f0cf1435e3118a0693671ee43ed4831865620c21ecc05f215e04c424d83d921ae47c409890e322e234ec30b89b2a1af0f64098849b22e22ad469d8617155d0f66098849b21ae424414b90f507b247c431189c487b30d141ec862321c746844ea50d78262435c87187d51441438e3118b28a1af0d1424d90d707b304c41ad83570cfe18bc14b82b70566427c20581a707b60f6286bc62313f942be85790d38c4629a2857d0af21a5435617d83d0a15f1f3485750d38f9a297a85ed0f90d8942be8d08a38865b1924532431b865a0c6a855c26b1fb541961179064a11b188c5e450818c2e2e624f2c61713c93e66117916494773e6451d5073845e11344cc89938bb6170430b89929317264469d898aa0db08bc8025067889a424425e82b7190940f621e91a693bb27747b589f89ff72e1430b8b809fbf1f544384d3b8b8e19243144a3f897a111c5184099a12211347a582e7097a321404d8099042a3fec8864963a34228aa112c9631a7635ec3dc80951aca06d407180e109563bc42d081d31e320894347815d0eea06640ff8a3e9a733b342d04a3f871610124c5c617131528861a283f107a5285635387da934b026c15e4963805a00bc69c420f934a296c51f844d0393026c25e405f8c46017c10781c91302017c10781c912c628545108b1b1e6b103c208833106063f7c1aa4a219e6a28827ccca450b86466c5164f35881e0d148c88a0c96fb08ac4c2c30305a1072602f820f12c628544c281c8942b1b3c1938f9905a20b4c02a80b5019e03ec50a49858646286a207c3d707a2069c1ed81c5081e025c18182d28393258c02f820f0936072479a8baf130a2df47b98a52a00f04c46d54f359766401c5bf41c980be083c0e48bc914d22e2c4cc8131089a15dc2a841c992c6017c107849b039226448038976839307245949007161d072681e8131038607240d3809707aa0b4c1ed8f34a07b297c5209007889a12f48039124a02b170c8bd50078456025c16a4ff186463f7e11582d09fbb19247a54fd1887e174a4b1c61f12c53e8611583549f3313d4280867a9f03150c0dd85a09ef3126c8484ec989ea12b26d5cdab0a9d258e14b849b12c63b2484887cd17513b265cd8cf51732185c5cf49638f9a3b2414b805f041e126c4b1909113322e2c7b9c1311ed7113486b49639d92017c107849b12c62f225b2c5771765258e14b8b6512c62eca764c7cd1d913c7628784b89e1f143c2de4efd8aee36ba764c49b052e37d2763c535089a15226e1c345221536be2d585b697ff10dc27e84ac944b1a5c1e9420f836a168443886890a8610f415190ad095a03440708ef10156074c0a1820c80bf017c67b820e94370914168420f80be286c107809500be129c43881b9037612a45124a619faa00cc05782d2944b3f5416882d3015e08dc0194a1b894e42b4193868b05a60f4426283f3142b3e6416049798112021c84f4955898221f2432c9290b022daa3ecc60f0c491f1627a852e8f3b0254761855b0aba10c409f8032853f0344070820a836f03842024017812a14ec25484a70b42005c06d81b7016206cc0d7879710ca086414f8fdf05ad1e5e22f90aa836f14ec2d080170952025453081b708ba158408a88650f8a089c2f441b78f2e14ec2d080170fb206dc0d3829709361e7242bc1e303791e765ff8f950f3920ce1cc83848fb314ec2d080170a7616843c08a1510ad1e5e0db853b0b42005c6e1853b0b4229843ec84c90f2d1f662ad85610b121e8e08a81568f2f14ec2d08a61094e1e3450a84a9052e126c29784dd08ba1f643cb847b0d4625544bc4797888614ec2d0869f052e025424d914f10ca048434c85bf0f4506de29d85a1002e129c50a80db034e1a7c14b849b215a286c01681b7022a0abc7eb856105f6130422e84c90cf61b2c16b822b10661e5c6084a1b8d3e42b429d85a1002e025453081a709520a5c24d8865044e086485b909d0d9620cc5ff87979f2a1e5a419c49b0fb236bc51287a71435005e25384a9052e025424d81b5037619d429d80170f37009441c4725804a20ca00bc01704ae1c9422e855b0ac216240ab47258b561c9233ac1bb054614ec3cd80330152117c26e8561020e19d2758c2f91d5f07b42014e57834e3e52725c02f003e05726facdf514d139061ef83c09c530a5c8484e2586460b5a6fec1f701c936ce0f383d29ae707f40ae4c178aea152a605c5010ca92d968488990962f45c455e4ae1863e302a54fc5c101b9286650c8ba6946f04142974a23975e449c5c94a198c8a2e824acc6430c922d92430c6430c922eda42ac6430c922e8a429c5490ade12142da4851969e2a7c5d2484f80ba11aa40ac13103911fa607987668f9f44d465847cd8d36435220dc68b07a5017e20d805e8f8b086412788648f3b424485a8af08f2f4244579441b812a12a425380b108361e5c0e985a10a861e7416b821900b221923cec0db05de040c1578fd7003a07dc0ae47978836129c25481b3035e02c43cb879d05ad1e5e04a87968f3b036c1908fd681b7008c06d82ae8f2f086412188648f031a6c871441b8162129c2548095036a0a8c85e85a1024a04643ba85330d1e) (ReplayFast.packedGroup 6 0x451e5d491551749214651c8a570b062932230c6370fc211840da8a3f0b62451425385a50d2e0f5c34785030a0e1a4c3dc860f0a66110c89185490b162e5c4288ba8947f034c51f514589f2129c26a44618c6e11846865135811e025406480d722bd448e8919134a27b408c1e8429ba26a15dc14d890ea26b44d45cb513b8c3e1b4289ac57916b1448e2bb857d169d44560b88384a213171c320862a931b26342ad50fb89fe16c2857c57d0afe22ca6d9cdb31ff542ae2c98562a1030f4c1ea8093204541ce048809307a9419e06480d30419408e1a5834d00653fee0e980f704193fc62c9855a8fc314ec3f08ccb036a169427f8a3f0b611fbe5e987ef17153f7e21884ac9fbb15f42db4fd58b563e2a7d1c5171f153cd62e3864921f61b1278ec5130cbd37d632186c29af7190432f4cf58d4e42aa530c6430cbd296e14b83d107b64382524c6450cbd28fe06f81f51e3128ee34e86370d7d2856159866089730a5c25c49f98c8643e24fbc1d31af6129c7df49e7860e19824f2ccf7044a18dc23049dd845e43aa4d9d0f507e226ca4edc513133f16ac2da495588ea47ea33ac64521f1017e311801700be332c33a853b0b42069c5c58999177a070c09290c90aea16f42878b6a8e4b143c87e4675802e017c29d85a10e4a129c25480950c3e2554264867514d2110c5e48783140d19d631981b91faa19d4169495580be005c665853b0b42255429d85610c66137404b8125034e071c4cc495580be005c4aa85750a1216f45de40178c46005a4c6c561028e164a4c5c6a70ba21a624c2c7b907a125f60e7856092eb0f5c1e9897385f20aa24b8c69f12c718cc85649458a1e16d23d5c3d5052e18ba25cc3db07a9005e02f869f093614ec66585a1034e005c85686350c6612e44a48a410f5626a225cc05f0a76005c34f90ad0c6218d4665849b097224f44c8822f0b8642441968297066643d44a944b980be005c25c89450d3e42b431a863313be126c4ea84491e3a27d24a2c05f002e3e6425c432d86b20cb42ed47c98886158225cc69f215a18cc318863513fa2e1404d8b8509362d845d9850f097504be29d855b219210c402d8468814304948b840178c3e017c66580170a7616844a2897112c612e424d853b0b4212bc0d383bb014227d4117853b0f9102867a5909105ce07140e18125025e15742b08575088616f489280ed045e44347d180a092c7017c66580170a7616844a284b900be25c400b849b12c627d45bf809b097a11245ac49638a7616840d3896292e3017c66589910a7616840d38963176525160d3849b1352252452f8df50386071409282b70ac2208622191248fbb026c0e247c9a24a0cb41ad47ab813612f40e3832d888604942b04017865a129c254863500be14ec2d081b91f02332c04a80170f921eac59488210fb91eae04a897113221eac3eecfd512891f2631a87dd14521f244a449458c6a25124b8c6351e692516168822b22c925062ba89408f9329841a5840e865b18d402f853b0b42069c7c08ccb09360cb44a28b290b8618bc7a582970c923fc459791250f92110c53f85610666461a4a2c53b093625144b889632322254a4b8cbb3155a424480283e1052e08ac4c2840a92c7070c092855d0aea36ba4a2c69f0a76126c1a28945052e1f242078d3b132d1f261a2853b0d3e1a9c6e18699095a174406887c91de125168488cf50c5e2f142df910892830494864484b8d4e212a3e4c7c905aa24e629d893180ba01642b048718d360d143528698858318d41604815880a0f4225cc93d1f322642196c49b14be18641968f4a857b1924361420f84d6285204cc0f70165017e04c805f0c6618c431a90af041e12e45b9897d13ce026c5cd822f057a0a5c43881a7038912e6107805f013218c424d84b91f3218c431a849b13ca27aa25ccb9f1a764202107c05f0c6602643188a3b1491026602f86330c6218d424d90af0132083c4c68945127241cc4ba420f8c6618c431a84b9041e04c48f8813113b912e65c18a5b102a27e204cc49b097224c4833805f0c6218d431990af0132126c4c540999262026425c881581362052498c05f0c6a18cc85789310c6218cc4b8849b1282185c4bb49419fba25ca498c0990972017c319863121c6126c69d8ffa897302644a0893112c60eec24d844d1e9642443268c85097a12e4118910d01da408a4b1c94112623dcc04c49319282017c31a8633215e026449881310936424414b8fde9283017c31a89410c62185c4fe49418936250480a86330c6a3f744ed49418c6218d469d89f68133026402f86350c6642bc24d894120ce18cc4b149418c6618c451e8941013618cc3188a3d093628fa04cc05f0c6a18cc857805f0c6a126c1dd86310c6624b44d18099133d43e62d586c2a15f089467b508d8d4a0e741c3405f8c3e188c02f49e593c63d2c32489e487b30cac211405f80be0f645268ba913d63e645cf4e2987c23e3a429c5350b56214a230cf81094e06d467b85a10d261a5c78383d30bd20be4230908d05510f6630f83d893271a9c1c5496b81be08121ecc3d900be38a4857896b036a1f342d090ed177925ae4a28939133208bc4c9844b12d542be3e68bc89c530f6402f849b215e38a487c5111955a41b44fa50f9893643e47cc9110913704b444d5111927a3d2c3248617126d43e64a48f4b0c92)))) (q (q (q (ReplayFast.packedGroup 6 0x108a39ac2130e6a3072956c0b12111217631d885ca16f18dc85b4d4b81d6352a3bac1130ee90ee607483b884b3019412c4f5f80c63d7a955c493007a01e2954c04f1e490c96192831501c94a9e2c88c56a54b013404152a382ee4a861a18364a53f04ac2a5529d85ea44e294dcd5f196205ec6cb529981be038432a52979c8e37bc6938fcb1c254a56047809509b54a4e04880950b494a460b5838a81eb03d405b400381d6000a947c0d30b61182e305869891830f7c460519583ea100a231c46323294a360f390b0a517016c0ae41b1806606c484052898dee19ea943c2d505ae0c5c157526384a2498a942c33d221549d622d853d0ac1389e0f38e23a06608326edc09101260f5a688ce231a22376a6f2ce2f1c8e0ad46934ddf9cbe39cc3608e749a3b025493a4d1583ea0f4a683cd071c4e347415b8de49a0f341c15982b91a29341e68382b51bbd26ae1f083df13554a0e30485a2a45306cc91452818b62168a8dac0cd236949fe6f78d270572391a93ec1eb02e136660218d98a4f708641565279867e0d9293bc2991f2949d62188032a4e70c9c16b527185f20aba937ca69135141f61c5907d070d49b61c38195071d19661808658a4d70f7c20652699d161b0474652658a8606cc9329267a3361692932c59f0b4212b40d98ef0a4c73b3c9299262a4931a9c9278698a46b48d49245263827a0d92536c3df14d949862d58aeea4bf00e403c525d96360f7c572525b8716496608f8698a4af391c6f782b31c5d29a650e829914d1495609e8032a4a70d041a18032a32b116c8ca524f868e493a928c9d513ea160c4f5524f869200ca926c4f90a5146560a99194a49714ec2d281cf2191492656483e914fd491e0d985a4a48b0f7c3635195a32a0da41a08032a4872bec3248af6a4833a243608e62a47f054c1b5523d9d8600cc09f855ca47702c426c5239828a0daa91bc697070d11862bb846095872e542bc8b5694f32b0c1f48a78a46b0f841ef8a74a46706bc2d252318d4a48b2917c11702321a628dec0d1237948b61a483869bfb07f46fe522b87be0f1a331c5110cc5488e2879222a453150c2d05223888e160c755505787e6415a0fbc1f706c548869119220a44f08ac22185dca44b1a5c2ad52238af615e44795221921616045a5521f836a169290ec2b90f0d486e06780cd08094866501822f14c9485e217847ea42b105c1b15211889a4842909ca09045e29aa8dfc6430d8a0f6c8df47698ebe1da2908c44b168546fe8df83d0a41b37d45e5483b845e44923f0c5cf1075008e3f08022a417262c0195205836a0f4a86bc4570ac126ce1cc89b29acb0e641ecc6cf07b12d06117835586b60d54092867f1aca15823f3c5930ab9105e11c8247006507de9028f068047008c20b81f70fce1a5c5e490b30b520af46fa8bc50c322f2a3f3c1f70046105c5a08bb283ef008c0fb89f50fce295c117916517792d060da90d68fcf482c01187e7177a2d045909191155a4834115912508962d62907c63309b9482e19f920aa41b0e4c77947e7836a15343f34b41804627ac5a0920d149a41b455181b51441483619f8b41241706d47838f009683008c5a08a4d13d63e645d44b41836a1f9c1ed8b40a4131d7437851bf852e475a8a2c24706d143b6079865d05c23d025a0c40d163527de226844b16812796226844b167126161cb91448fb70d144c287da83ef06d487689e4804707dc8df89e50d2e14ec2a181ff036a25d4011801d07a60fcc1fa83db07ae05744fb92079f9e3432902c1cb06c9480e1a68974a05301648144881876a1a3c44051f78aee3b1a8a2c15306c9446e13a838a9e471fb41e84db3825a37726b9c12d06b5359622185da947f190c8eb4881828e16242ae47c7819e0fea112c6330f9907de0fb81b513ca1a3c34b853b0a8625d41eb87c7003a1ee4791915f044a28fc44083a30eea0e2a0fbc1b5082e47dc34786970a7615044ba83d7003a1ee42358d651ae628fc2d88881228a0e8c0fb911b071535ce0da91f70d2e25d400e853b0a8635947918d7307a60f5c01185a3094e46626b2c1b523ee1a5c4ba801d1e0e150c29d8d651b6508960da82250b4527960da90b30b4a28fc87d47c7836a0f5c78389e50f8e3bcc51f8397110107de34b868f0d7607dc900c3a30d6d07de0da81f7110147de0da85a52166129c51f85b0a3c708bc8eec3550cfe17628ebc5c30c55474e2d485b6a37f0cfc0da91be93cb27944ba516b836a45aa8e7c12d22e147268078468a38f18f435f51bf9e0e35961d68ef29477014c0ae44618afa15fc475441788c206d419f8f071de6359451d86b10fce105c89d4feb8af215ec4764d65867e06d47838369028a3bcc1eb87e7082a1f1c51f8fea8f8f168c6b287c7237b038410651bba1f616928dac0e10a5114b6070852ca35b144c2878b4ca34f190c8f6514b87a6079c440c3d711020f4a4f2c01d005a36ca3f7c6450cc1118631084610fc2187c4f285a9234a06d48a591a70fde37d48d651b3893612ea8d6c6c7057a0f6c5e886c307aa0f4c31f87b90d2e1a443078bff0b491fbe2bb87eea34f2ea46fa8baaa34b2ef46fa8bbea33b144c2dc519b89fe12b24f2c1b513ca168a8c4c51314c1461e09688f6a2bf074c07b80b6a2ab111c7865151803a00c4233514d88b217a28a5c6950b9a25d26d9c15d1b65) (ReplayFast.packedGroup 6 0x3429053ad81fa448463693a300764e929d5c17719a94ea6007825aa74f4e9c66a870383ca1c0a9d3c56919da068477090c50b191c0e0c5817100361c0a9d2c0f100f50a361468ce0a7471234245848518da33b47708ce486ef0acc187406d86ee3382006c48d0ef23f040068ce90b5a01b4677437386e633829d0ceef19cd47ce04591f2a73f440c66b539d8c1233ba9cdcf41098d4c3e2f784f10eae1cc423c8013802601d27a0c0f305d6123468d47b389824c3a286c2dd00ca3d247a08211042e0ac44b98cdc898f31b4143c28719c10006000800b0f6501b627f809500da075427184c708f21d5c3b58fe1095e466c2cd802f19ae07640eb8ce319aa0bf41bf80e50a1a080c0b744c783aa2fd4212842723363394263859b19ae07640eb8ce319aa0bf43be837f080912f653d8ce0801b0034170865d01e6138c0338767085a109c25e539984e633829cbccdf05c203cc2468d1b26df336c81dc27d19c133160f88ac582ea338453ec191032a31b42478cec94f7075481d4a73a20a335a538c07519cd17e61498ce08beb17e42fa49b9937233142468eaa937312142448cce935b0d8c796805902b126ae31a832326dd25864b08b289343268453d83e9158926861f083df14e124ce53e83e107be29ca496c9ab135a0fa44dc48a5963625940988a28913322644528933025a24b2452c1290256268244cc8a9113204c44524d6da72e35b425a8ceaa72f12dc2588ce8a5c70b7c7de501d81e24074971539583ca05c2637cc6f17893d7e0858f5ea703022c9c05363a6c631a28aec0e922b9433e02b869d0d3e433a9c1c05b02bd4b8e25892e2a6874e0c16a4fa59f4a14724bdc0572685250e1eb81ed07a1230e44f897b025a250a460c8c111854e4e22490fca7234a04072538f824206f29c6c101254929b61f08a6ca71700749c4c03108d54e1e0a9916ea70b05148b752958c6e117494a4ae18c722b829c1c01900520c8c129528181ae034c04a809125014e061728f5e9a9f0adc15a8d4e901b431c4065167811e024c8b34d5782f6355a9bfc63722694166049809120b14df639181aca6f70a64688528f81ae4a3a863c0930122431a80bd0db202e13629bcc24124714dde31a87cc98ff117463f90b681b70b5416b80db1fad4dd6017854126e71694986d30d0b3d420601981bb2101422622b84a921114dc616a80f9016917362e6823d216d4dbe12082d086730ce40938356a6db1a7434386850d36189413c860ea6d724642898902a6d33eac3bb536781fa44a29b2c48d18554d8e2468c64a6c303c40778c4aa6bf3edc188425f8426097a9aec0f306194d6e13c842298bb125424b8c5ca6b30bac16e8c4ea6af084c9aac2dd04b94d4e1448be2a6a3133c7f1534f8de6027a955c0f125554d362598da8a6974d2c62d8c51091e0a4c5f3534b890e1254629829317d14d264c48131172d4d1e34d869f22454d16350869b0d3e214434e9251045e2d965b28b9e98272d446098b46a6871a7434f8fc4a68322fc1178920a67f26040968948a67b05bc016826ea677249c0968a64a58f011c963438f8d4e0e3a99cc3e90d894cde0f18fd2a66b0e941ec53338766425a998d27d071d4ac618192b0a65f0e1c1c581f124b605c2434c5a510d2167a816c01d20594cb60778fb4a65703f4103529d8a0e4a7268ac1ef1a29212e927884aa3d71a7435f84d30c72455a19bc33706ad085607782db042a00ec159830d23d608ca98ad3151f6903d602580f4a653016c2ad45c58c8618aa222c2b90026001c39786f30dc2352c11a85c5088a175a993c1150232168291bc39320e12b1e347923694fb2b1c1f48a7c9a3713c468d532581d201ea340c2fb055d15ce27b848086e30dc434085728e53010415c87291a954c8e1808654a64300dc04e531f822206aa98ec17902e14c6e8a782a6a633179c9705317a29e3c4298acfb706194c4e174876ea62300dc03c452d819a14b2987c4f51fbd4c1e00d9306a61b07bc0de530b83e605d2984c08b011233f239dc21505661cea983c02f08d14c16018802f069e403a981c08b05b60acc7a1530185b60c4297fc5eb0426097297ec7530df54bee07e81e504193fee0f28ffaa4fb046c93e4eff809a3bfa97cc04d02b94bde07e820ca5eb10c48cd52f387620c7c21192f18d760b42977d1b105294bb631a82d0a5d70ec41ec52e9a0ae36147eb8422a5cf16842d284ff0862415c84052e5829a0daa971c4e10a394b8602e8252a5bf494c019813906c94b7619f8698a5b7054c79652d98d2616842d2843f23354a163509284930b0cf44c252d78c4218f2957d2af21c14b4e14b903492bf4b4c4af52d58c8a46341e352af87b64aba969d2d5130e262430d89830c8a462c96952d58c4626228c6c3db23194b4e4c4861b07661b344c1842307b6188c1e38986a5a30e4479652cf872241c2958c5c325621762966c05d1a393ade31a90ac89e713ac27284f31d6d3f860798fe0a59710a402486dc9eb3079c7ac4fbd80c23ef2964c6011da9443e01c910ea58f109c2438547089d4b16709836f1cc94b0e19d8370a58303bc03d52bf824a43127c2c1a71f094af60da8a24a5770e7c1c2479b83fe06f22b7c5350add095e6f1879b0b56095a95cc22b21d54ade70692b58ada3852959c6950d1a0e2a958d1d704560a5c16852af8606)) (q (ReplayFast.packedGroup 6 0x336a1b9c02f08fd0b8e017847f20a2140c677801319aa137c0ef84f719d64f7406184fd19d2023403187051e9a17ac300826119b509a6134807a851b4b04134c00504b501b61b7825a802733840c6801304d233c417f8cdb00da0bec66e8f4506da1bf40ba406d802609a4678811b19ae0c0467182fb19ba0ef40368109035b06b43974269802609a466f82ef05e2337466d828d0e5e0b8c2f58dd885c70a34397801304d2337c1788cdb05de337410b8a710026038c23e428d8236335c009826919be0bcc67182ef19ba0ef40368109035b1c7c0d6426985c6339c1468cdb0026038c017826909050b8e1468cdb0bf231b4030811b19ae004c17e8ce305ee33741de93d5019e042437e84f10dbe06fc171840920d23382171d3d50e764eba143d3d50bde21b4143428d805e0a349ea806d00ca046c66b808901861c0400980e3005e1bf423d8ce70bde4c3c7b0836d158901b600980e3019e046c66b811f023a030c0178021004e02fc0ed81d919de338c77385f91b1a0bf46788c6d19be336c0368ce71a363d042448ceb19ca493426085a480db2fd477a4013823e04740178bf5002601b477a8ce6857f3b4467540c599d217ac86d406d818a33c401380210dfa004c072806d19b6030c07385f922424e8c68d8c6c818b004c0628ce3023e04745fa85f50cb106461dd8d9c8027046c08f801319ce140c27e85a680270afc675806d19b606440098cdd042e137c032811b19ae0224061810905c633c42838cef03b6031c7a487230bda36741df856a85c7085c26f811b19ae030c00d80750bde1cdc8f9875b03b60b8c677842d09fe33a215fc1910026337426f80d1018a338c0368cdb0236335c061802709ee400427c8ce719e233bc2f781db23e506462fc8c6d01de4ee2009c0c519c6004c670837514f5004e26f806d19b6019408d8cd70112030c00d80c70e0a1c043918f4d0eae064467882bf09fa13d46738ceb0bde004c171c4df01a211e43bc848b18da29cc04142bf8236335c04480c309be01b466d8065018e1c8c0c88cf10e021d5c06880c519c6042400d802d19d20abc1dd8d9d19de140c27c8ce719d617bc2168fc108f231b4662816b01050646084802d0a0e33bc15f8d9c818b0644391811b19ae0f6c08e802d018a076408483bd035906460c882e30236335c0ec806d19b60194044811f023a030c5fa80c706e6138c2708ce719d2180c86d43738322046c66b81d90112030c0368cdb00ca0b8c063802700421bf426f912101c90b8e01080270dfa039c9ee80e509f633aa0c8c021004e1bf4678819101ce4f740728ceb09f24f32062c0c519b9064667882e3279a0dcc017904919ce33840368cdb0bde019408d8cd70112030c0ec87010dd21d5c2fe930b02f2064453e93d918d917f60368cdb0bde046c66b8089018607648ff437389e213b49da42e38bd633c408d8cd703b20f6c0368cdb023a030c01680c519ba47cc017828d89ce13c46758ed119cd03161e982ae80db01b4062427b84fe0b8c63640c5823e04740168bf504de031467382778c0e183434c40c597ea047c08e802d04de0314678811b19ae030c146827b18da4eec13b81db19de13e467582e384f24e5a15fc3bb055d09de5fa80c504f631b467884f100ce022413b82be851b4f1c01380210dfa03940738bf5023e0474016826f018a33c427880670236335c04480c304ee0a3415fd3bd1e7d0a3601380210dfa03940ed8cef224244e49cb42778dfa05e40ba40c385b20a34678802d018609dc2fe826e84ef030c13b8cdf05be0dca146d3c501850316302860a8187336c1748ce305ba337c01380c300423632061ccdb05ba337c1748ce305b23d641758cf10a0233a42828ce7085a141c677802105c6337416e8cdf05d2338c06280c3021200bc00d80270776408c1e68cd71b3a1c8415f8cd904261b6c01d828ca7c3077c0ed8cd519ae046c9efc6fd267b4cf40b853cf89ce0bb43804f8385ea3e0a7fac18f1ef51bf69e886fd1fea33ac9e78ce701c2124c9e146fd9fea33ac37e84e503d233ba9edc01f01051bf67fa8ceb27ba4f6c81d8cdb03aa17e40f181e718da335c671808905d21bf29eec0f127a14f6e2f593cf19ce038424053d980f2001c23c53cfa79e07a49ebc56d19dd0a361468c6ca79f079466a4ff581c203349e78ff519e14f5607793d0a7a740bc673437386e6338a9e8c5f918d94f3e0f481e719de1b0467153cd8d8233ba9e5c4390ac14f2627884ed19ce3bbc67453c784f631b29ddc0ef27754f1617093ba84ef09dc67053c3a05e33929e0c0f11f794efe0f88176a77b00ec9d74ced8ad2068c67653bb84f2337a13dc27b19c14ee666f93b7851e33823f4c65d0fd1496608e9258a76b33a486d8ce6a76705bc66a501385b60acc98a90131f4d4eae2b693aaa763197418753af99c209cc66c4287850e3362971d2e319d94cf60c68ce0a5c706546705149a242138c27084e719ce33a467885fb21b53ec60c78fb094e7064c676400da746019c66f80f3007601ec3728763001a336c16e82131e82096c678836d0a0e14046778ce92292077c0ed8a7319a900369d18cdf01e600ec03d86ef0eda1b943aa84df001a17ac9cb8cf10a0e14046778ce9011a15b42b28cd519da063c99e927d06fe335c67181d925c5003626f80f31f8233a42808cf10cba) (ReplayFast.packedGroup 6 0x33940068cdb06de3f247b0828d00de17ac03982f11daa339a006c37319aa338c0ee85f918da018400080e700261dbc372826919ca3384139800d19b1004e671837319aa00040658013011602340058cdd19d2031466c8219259a339413486e50ec601b49cc8cda84d300042fc8c6d08264482062c08d19d20dcc66a8ce3000240ec66d836f183a1d8c37293ad2741003600080d1001901be8908000801b4eb49648ce6800b040c66f4001801a339c00080050a064f846774005801a339c9dc903b19b600040028cd503ba338c37e81d719ae024403781df19de3b9c67883bf19d619748898cdd05ba4f5406286ed0e8e0ddc670828919b100161df8ceb077a0034673806f277240ec66d82dd0bf231b400986fd02ee0db406286e50ec63d1412d826119ba00142f5809321b63b540728ce919ca0bec15f8cf0818b0efc675800d19ce17e46368413278500061df8ceb077a003467393b92076336c16e85f918da4f541348ce5007a124c7de8001011a0312134c00d19ce10bc0068ce708f60efc67583bd001a339c9dc903b19b64f5428284fd19e233a432e808d08fe17ac134850d19c5104e01e849327490efe13d800d19ce11f41df8ce919e2003467384f70dfa01bc23c841322263374313903b19b60ef49dc82dd1bb21cbc39b875f0e92193c32d852b095e128223cc3bf19d202340068ce709ee0ef403793b92076336c16e93d50dfa128c8f9826908f1128e0068ce708fb17ac2b94269877a4ee481d8cdb05ba17e463693d500c2004c37e8f491ec200141b6836f1e7e09a466a441399c613dc37e81e10b6233ba1dfc00d27410ef69e48cf1001a339c1bec5fb22610dce00993de801b004c37e933d001905961b680130dfa05e40b293b28503063c0b8400d99aa003467586fd0ada4e72006c471277240ec66d82dd0bf231b49ea86fd1e82003424684e319e21b542f5828119ba024c17d80e500d633541b9877f00c21dbc3808fbd0dca1cc4002807f02ce096a1b9c1dd06e6338a140d03b19b617e463693b905ba138c9ea848d0daa17ac7a08cf108e20034140865919c50dce5fa81df19de413417fc6671e290a0681d8cdb042e022c27185f918da12349dc82dd27aa018400986fd05fe1dbc38086e50e6201fc12d817906de0a0217fc5f918da12349dc903b19b60b749ea80130dfa077466a82ff04b61d8c372931d00fd0bfe0ee8cd506da12f217bc2b1061d0bc624693a4857f14242498d6d203a10a49d286410dca1d7424f4287842600ec9d282350e561bb2134c17902dd030e2718485203100366738cdb0186003466c40c385ba019c9ee84df00261bf49cd8cf10a02141c6748cef011a4e8c06187050ede3d3437293ab06da09a426340c383be030c66a400d8606038c37e93a7001a31b2110c22106fa09ba140c17119a909ee082866904c713ec29741ad885e1fc2061c0130dfa159497181708043041c7c14013857e339c0d68cd7002613bc27482f719dd004e13d8cdb06e633bc15f8ce700264f749ea83bd19d6337c07183bf05ea0bbc6788cdd0bde098c8c1828680270afc673801319aa09ec66d837319de008401380c303ba338c2fc828118da33c41718e5519d63d0466f9139083246f46768ce085c7038c7f740c385fe004c66a82f102ce0db41718ce3057e339c03180c30e021ba4209827b19b606b466b801319aa018c061802d23e63d2466e8213079a44048818cd9225a0ac42048f4319bd104e23a807f27a10bc61b98cef08260a0467842e3857e339c0098cd504f6336c03180c306de0bc417187010dd21cc423e8475183a09a42638cd888fb030c13d8f6119b5104e13d8cdb057e339c06185ef1ec20bfe1b98cef035a0bfc66b42f186e633bc0d68cd705e20bfe04682f78b3633a2178c27b19b6004c66a806301861c0439882f119e20bec7a28cdc85e30afc67380c30bde098213dc37319de09ec17b8cdd05fe33c404580c305e2337c9ea801319aa018c17e8ce303ba1c1c3b28287835a335c15f8ce70b36128c674427b88260afc673828704f633c2209c37319de00840138e5519d50ef601080270dfa039c9ee80e509f233aa171c1ad19ae00b404582e319b90dce0098cd5057e15b467342e383760aba0d6c1ad19e20a1e0098cd5057e339c2b68cef0503141c7f741ada076336c0098cd503ae0afc67380c30bde13c414081ad19be4f541b9836f0ad6338a0d6c281057e339c81d8cdb002633540eb810905de0bcc66e8ce3077a0dbc0d687f285030b8c15f8ce709e240ec66d801319aa075c044806301861c147a683730502337c143807518da00140b38f3e8503004c66a903b19b6338415f8ce709e2075c061808900c61c147a685ef050246dc66c4373857e339c278801319aa075c06180892076336c2f78f6085c70afc673801319aa008401386fd01ce4f740728ceb09f24f5a15fc373057e180466d42bf8026335401782bf03be410467742bf80263354171836f19c6030c1b985eb08fa15ac1b686fd19c20afc66f841308090afe01787f101864f5423e83730bd647cc66e801319aa0b8c1b78ce306da0afc28685ed011210249cf42bf99e200bc32e82be8bdb4f5428683110016479c3a2456b85e60be466f8cdd27aa47ca23ec02f09be11ea23ccce3222633721dfc01319aa008401386fd1fca041c6718fcd06de))) (q (q (ReplayFast.packedGroup 6 0x23da003ce8d1bde3a1473d80071c2527865ba89e09f9b0e4c7964fc98d2e14f429f841721453f0626c841f09a93ef64b5860e9f3f145c6bd4f659a963d947ae4f918b920ef20afc02f003e057a7c1c05d0bce3f127b6c237048600ca7b0cf61267e04ac0948a4c9ec3243c4518131117d3d6628785830b793d5e19a91749e934e3c78b81bc9e8b2ee415e8bbc9e7f09e410f82ce9e570ba41728e029e4b1a4434586970ca53c6630a8bb29e2b1a7c82f4eff88f63bbc28190a4829704ec0a58032909705ac4254ee7a0e63c62429c57910a53b4625493749d9307a41064eb989ce3f82278c02d09e1000e0ec8002905b13a4416468d8d0e1a3266fc6cd19bd3ad6367872a9d5b18ec8b14ea7833a4a92712c1e51fe90a060f282809c0f0eac9bc4de7830e3bfa6ecc0e9262136b619392ec9adb00dc9924d4983164bea678c2f31eb11e36280878c99df18d4939471f83a21c7a676c0872611331e07d935080d301a49544cc38692496a660c635250d323627390ec99171a8c70344f1803649920fbc33f03ed0c26278830893170d1c4c54c89885e4f2a3adceef207e136239bc0f71fc506a60d48c89191516ee07b85ba8e2f016479246d782ae056c02d887c85ef1c5c39893a921090bc615a9320800f0bc40038d2685e3084c03a87630dca01041788cb104660a447234007842601d439b875b0bde030c73887310e8a0bac11582550dae3a0c26480071c8e0a54079865d05ee03d236bc21300ea1cdc3ad85ef191a1cbc033842d1f8232c436b91b0991b084c03a87370eb617bc043808d10de349c74186150c32434474280c31ce21de602b8431099211a236bcef90316357c6cb804502161b5a003c5ef236e1d8c3728779000e0bc464647798bde46dc39b875b0ef232361488cb085f70bec84d49d385d6274a4dcc68f191911f623e89b9091e122c2438cc288fb11f466084950922331a660cea7092e330223ec47d1d51208e4118e788d1b1a3434a86ec97eb1b345fa4305860a191c3304ceb9d8a008a529c589240128d652985ab146933a60b38dac99cf1a748bc468184321a02672c1e91fd9299e1f48f8e946b28d48698a6714a6145c7c58a5299c7172485b4ce184d620ca66fc6a321b9337634e8eb899b714d494f4cd982ce4b0a66bc63b213911f623e8eac943718e418f8a1a89471b3c2514cd5a712094a662ce311a520ad47244c6d98da2f443248bd298db190c3228bce888b021c03080e91d6908ce109806505720104043872f088a1bcc37086d71f3e0ce411949d389e217bc7b64395872a4b7c0a48f2c9397171c32485f2920b0bec32b446188c23fac5a285811209229e2ac8a728fdb040c10643af8fda26bc1d780a11339060e0b381828fdb229c4e0839d0d9a272c2d587ed08461dd413c8384914f274c45389cb182f16ac79549d38d4a0e8c60b86b70d96274c4e5861b0cea273a60bc9cb182e0d147c783df1375305e4e583a30d4a06242a68388925f0a5417e826e8af707b420243af925e04941d789c90af614d460b4397872e41c260bc54b13910ebe60b89c1114e0ebc77989bb07be3e3c4e54c17925e272429a81250d9a305c5fac3a9139b0d8c34886b6925f18844e68153125e049430d89cf1396465c221887d038615d40d385b70b52224a5bac5770afa2722562c4e30a3929f6021844f25fa027a53dcdd71bce0dbc6bb49f793ee2d342248b7480db13b40364a7380b6392c2354a71812e0ad4688496b887611ea469c01d005a0562461c0cf12d523065188a2b089a28b245dc05b209d21b61b0911c8fe7230c3f9812b026222ea3f9c9090252291a05cc0f701711dfe275849c8eaf016402a81d28e930324069820a8e770a648844739875a439a39ac33d250a482a395c63521391c7e07b870780a602d20c1c12903051bf61cb8f2c8ddb10ec23f46d580620ab2336c19d271919061d592388c1b18d41218e248c17494c1b4460788be15821b3c33d072a05241b34605848248da301c63b05ad17f619e92cf07223e4421145f98cbe3d2c258919e8beb00bc00f81568bdb025427f91368b7f1aec211456b9b2a35740bd8cae8a1b15842c744c7a536131c6a48181190d131e0bf817d18ed12f61708f6689470c9c211447d9372124c664447987b2189220ac6cd26b642321a9c67f0b7e117485b83530ac10efe1a2828c877b18e42f443778d9e458a1b9c70d02690afe221849b25590a36859921f1a2a43ea139c1f50b6109a631d802284b31aec0d8c4d509b603ec05941658c7648ea062c4e503c21dba060c8c107c20fa4469407382160dbc39a406f898a433400f8ec880db10a488c401380ae3472005c08f0015003614d8d5e801702b40d840058992455a000d36f19c2000416e828f19bd0006000914926de001467084150bf231b437e801319b2084c00080e7019e001403686e50ec6096c1b6800b0e724edc66f901319ba09741b98cd5001a440c12c81d719ad002e0098cd9042601b4372876304b63384002800101ce17e4636806102ca1dbc20a800a80db004c66c85f918da00ec00080d12242104c17893d319c9004e1448ce08017022c044800b19ba335c336825a801b0dcc66a800101ce17e4636808b0112030466e8cd70cda3d5a002c001000a000407385f918da01841b98cd519c6077400987010e621dbc37280d104d2) (ReplayFast.packedGroup 6 0x2a3a924c1e70802081a7e4d30b1b2d0fa60a993871f910f0e1f486c70b520f0c0d3889299b30fa466c4fc99f921572828c3a50ff92b065b68a8f15a60fa48708b6a94ef190c8284a6d94da29dc53683e91581453e8a782aca47b14ec5a0523b9efe2b4a395c72b0045060e2bf8182a42b0ec484b4025829a0092905d3270dad4806303803286430c4c19080e49db3033c76c420581a203841024e6da40239b425984b11a3d39b673684b71a4548066928e81096a39ba097c12f22d547fe0a99278a3e74c1423451e7a2260e2a8e4cad31f3628e28d6cf7f2307460c51c4ffba4fa3fea8ccc1531f993ef634986971f79460e11789d49fd7472412b489b8256226a469c8d306d1095e12b8fea8e17095c385488d84ae2232788c2571e21355e12b8d568e2f095c38b4fc984ae3f227b6c2571ed9052e12b814a9097095c425439584ae0e5218dc2570635182e12b860a8bdb095c2f647e184ae1f8239ac2570e69002e12b800a8027095c009517984ae4b32010c257004145d612b9248a103095c84050a984ae42a28b0c257272144f612b913c864b095c192515984ae4b9a8a4c25725d144e612b92dea26f095c94e4dfd84ae37f268ec2571a3944b612b9262a0af095c82b512184ae48f288cc25724a5118e12b8462a227095c927441784ae105a811c25720451e7612b879ca203095c8cc4fd784ae3f5a876c2572271439612b91129b1b095c6c64fbf84ae3efa72ac2571ca93b3e12b8ece81cb095c072403384ae00ca761c2571d8543763199162825704c409588b2a1a7113447450cd867e0eac873508d96da2d0c809908d16b142fe4ee8a1ea16f0a6431550a38c761e02846c5131d5542160cd87fca0d343ac5b3505d8c7602c416a5051a5621982826d1ad1689411634d8624a0774af490f502b81f20cba80ec3ab1de5406628385b0a0272d3c9088b60a00304e47fac25724293dc62268b009bc7095c67b90b30546355a64ac4570ab531ee12b814f24a90c5e12b80b10c060c5c19481d3111a148c253816498e749640b84a5387b63f3a141c2eb050526f6213844e936f10641c24957849a0b5a4a9ce7b1c2617bc746483982a620e23ecc1530fb2428a43bc64923ad20e685186970ac120160a985628c0702c430147c9828a49e2392d2c51b2d16b60a985610d2e0d920d4c5c10896175a06cc6a30d6d032e31a916280d31a641e7931a804b0ec40bc869f0a8a439485f87fb100a091c3fe86970d220d0c11585750b12009420b80691dfe032c06c81ff1bc602cc843883910ee16f42db85dd090a124c2d68c9518f606a4639402587621ff4872869721ae07fc3fd8589004a2ecc5c289fd16c226443e48724804b439434b90d707621ff40ff87fb0b123cb401289b7155a2a5c4a98957151d009601287fb0b1242fc872869721ae08ac4de8f7114ce2dfa4dec7fb0b1200945338b5892af143c9c94805829a0e9c796880c8ff7053487287d98d2e1572203c2750fb10ed60718406804b439434b814d0ac20e9c0a687fd029a42fc02e83b5074e3c7c796880521ca0d0c5298ff512ae00cc01287fa92af053422190e50d2e0e9c78f90d708b62b5c0ff89bd159a143c87e89568ff71fec0194ff5829a489c85f43b5874e3c7c8728691076a2bba529c34121c929163528a52947b12cc3bb475998363fdc3ac488d81222232460c8c1148a111c51e4d0585663412680c087011a34027f6c0d3218e100a67cc10b19f13fae7618560897f113425f4fe5843e0b4a788c6991aaf150c2a080329a9f3a3432e8e469a37079c1054cf983ba4e02678c10308320cba5c0cafd24d62cd242bc593025d1fa66ab8ca6888b05ec222470b812633e2375c1ed07964e3a36ecb3d16e2112c5c0428381d2346a138ca8508ea2a9a10bc0cd01c214ba099c05f214902f627387e88133353c000406b851632ba001cd5d017a49e4141908b1b9201ac1a88f2d06d60d948ac8343000639147bb912d04e234947168e11007e070410b80650132109420b4099821a022436d86dd0e421c3c82e81331cc605e40f8816e80070dac1208f2d06ca0d0c14180031cc607c40b781790d221a5c1b58d5d017a49e48458dc9021a0d4462a8099262e3494716803f038203ac15a904480070d941a1836b1e5a357405e92790506422c6e4810d06a207643fe80991a4a00fc0e080031c5a44ac06f816f02f204cc384871d03550a0e141836b04820262141c36b048235746ca92790dd6391489682711c5a38441418cf10e32398a141c2830ad51bae6ae8d25007e365405e927906a21bac10c8d8122563c4470880cf01be398c1b7870b1b92070442b8179040d215e085902b1eb51c2e05e908706c91bae6928d5d017a49e41a88e2d0dd607046e4885702420d92375c2b501d6357401f8d950216027437a870d026605e49b3856a813302f402a8098817b0dac145836506860dac0df92791aba0d44657806100721c2c6ca856b021604cc384870f0dd601dc03e8651017a03a40128e451a4a44b4138808f1c5a38447f284168e173cb4882836506863cb4385817902e51c2e796927922b201ac6ae8dc9021a022401c806106ca0d0c1b5821b037e0d4409987090e1603a40778d251c8a0154138912d006638447168fe5884a4582385cd5d06a200e40df8dc9021a1c2c0994fe3820e14ba7f0cb590afe)) (q (ReplayFast.packedGroup 6 0x2d52511c5790afa2e4a305cc6d26710a761d38bcd053a288c5d4853516d62f4c5de85171d0a149c31b85490a96110c092860a979b0a742c54a23853a2f245d487fba1b22daa14ec29d0b121fea432cf8f16a90a76432829c92e739c43e7828b0ae61ce665884891cf50a761d390df0d220d940a48bf50d9a05e41018739050a09d414582390166391c7ce8e131962349c14e89731c5d21964328b5516963cc40928f210dfa2b3c5338a8a90cb188436683a70c36080c0cd8f210dfa0dac1158285084607ec575800310ca288a575c3b50a5d288e5e68bc703522e9a432c51714450f0e58f83c310ca15d46b4922087872c7c1e18aea977748941b14aeb977a2dac5fb8bd287870f0c6d78bba87871b341d483c317ea1adc3518477050a353c48acefb146d0f0e1e18daf16a90f0e1e185fd8d4a0cf496786cd075217f41fc827525211f86261900321490f0e31086ad07520f0c3508915218e0cfc77992790aaa05040aa8699043a1f84554cfd1135b3394852491597ee24545548cd915d50f0e4d683a90c3618841e190cb17262fdc5a543c3863e41441e1824126524152865d16d21962b3c5458c7d2671432e85c8bf7175d42e622585490cfa175a6b4c3a90d9a1adc34883650d1e2fd4793855b0282458c2f3880d100208e498584570c792cc602c8159005e11fc73d8621051611ac6b449ad87524b3c968833d0d4a26b4089911a963f2cc4582857d163d2cc65828b31163e145c2de8b1ea15b14ec93384310b493d4e88587e122e93306301905d05de194a63fc1b300650ca619480b51981182e12490cb217109363058f53049a47141b18149267d21762c58e128b9b06d496c425798fe11742e6824f04ad182e126863b06d2182c34a914c8c1709347a983690c161a5442e5087a10e42b29a1c6350126023c9a182d29ee311247b850b9875642e280ec24920390c6e18d867aa6df110c862535188ba4312939c03106463db431a9272a67f116488c533396262c0c8aa8b0aa62b40041b252678a76499c4495227a44e48fa987d0930f514c26489851311fd42a62d6938708b644b2792c151027e42a23f3c1250fcd0ca631a80cf06523c941684877853221da977cbc723de2f025b9cba116e6369c5a54b7988ee3a3249fc51716f1226e191863525dd04ae095889b127d08fe124823ea5df0b4416b8ebd25dd4b7e23f84390ab5400634b93089bc70cfc80044639cce378a178c0e905e108fe2319387047d3b3e9c38ece99e30bcc67852938d9a4cca764c1051d9113c601784f09a03022468050d78a7a435a20ac39d082901ce0328072a2b34a4c8ac43b9806e0ee24d6c33d135902f617080bca293431c8a44a71860629c2840d07321014b2e0779314a3d703dc8f552a1811a4b2a887c181221d44f6839913ca25b44b40a74d699ad232c2012c3a525be00927ffcfff254205ca400c3a50ffa05541e1831f261e2002231d38708c54cf63478fbc902b250c40a532980a6013479f829490030c7c82883a5048248fc0aa88011e7e03dc05a532785ae0c4c16a5325a0ba180c189c313055d4c3e1208f63043e20021aec69706ba4c3a400d0e704820a548d880831002033c7925321a01e11b602d846ca28b112c22488f895ab112c2248ad491771a8445d9145209d489e91385ac84a30944550531d93e62eec555918115d93fb606a8feca63709ac1c3838b03e20dd298bc1411fe94c46123805b06d54c3e86b9308a6171cd420b836aa6130d0439a860722314abe32192af0cc12b8e1d5911915c514fe1d286970a7e14f47fa4ae3a27200b47fa4251974e27a48c08ae2847f054c41c856104a208fa800c3ab200249e28a1c2472285238646583e111c14c166c7817f194d1836055860ca5fb06e497d85a30d2e345297dc1b90b493afe02f85a297372b7454d8b9b13c63afc58952038376480a0f6c6eb03da42b60b083648c6318c434e90aca5d3053c123823925d1053e1b1836b029e4462974cc7b22320d922bdc33f1de64ba42bd8f06a5d30cfc779909b07a1234e1a088d2a5cf208443e50a18aea42847f0423f847e3b0a767c15324ea1f642ae853f1d9d4b8e0d381c68c83092432052df84924b920f7c1ef0b614b360ad8000a4ef069c93b52c98532152433e862aa58b460457852c39aae167a960c249246d092e1a28f348477092c11d803292af18e44ab4263a20e098a95ec39b07f205b41c24f33a36a3cca958c5250a460392954cf13245d4a7e7f48fc09acb0fc46b2529d8eea0e1294dc53b10d14a461ba838a9fd303347f452878d3e14ec34c5285809a1582939c2a305a10dd619e837502e2044c1b2473582aa1cd2932d2650aba156c22b814aa4cb14f4761814b08be158a931c5b103de169292dd3290ab9495629d92548e6b0504019439f8d4e09ac1cf92590d420d9c39a525986924a4292ac69f1272407a1c7d27d071d494e1f88399041d031616f80c4a35b044c1c5416b82d600ca1b3c24706cd45b619f8f01074a091c7839279209b04540ac4d4f9a9e3a12560d04d166d0f0e19f83a521cd0c9e5608a8f249e0c9c56983c31d6a494a1e1c96f169e495450b8a38864f2b049278a8f15a60f0c5b09255147246b43678635064e1afc92c916d0c0549665a78b612422119462891cf076223da92ac6cf0196494e5b5918113a9493e5698b0722b6) (q (ReplayFast.packedGroup 6 0x4cd40f38207019214fc7f885d18c460a762e8829d12d5174600180250632036451185d119b1288e5118fe09003000c01288008633000c0128593053b000c2048319053925664ac8d6a8e6b446439a49018a1e145c48040d98d9a03622e8c4090ba20a724b5c2490c49184e2b68c8685070d7c309817f1b2633cc1418d9a8c27349c73d82831d190d7e709817f1afd080e75d8b8d1756488c5df41fb9cf647e465841199c1a123470840038232000c1d28ad0800707ec08c88d3259e000c36783a50656186449741ed993238042468dfe82b3016c235411983f64d9c1d2835f03f6000c12086230536080c3678d690846091c13a916d03da25ac31986650172046426386128233079c0ac811915d52d2e7368b4295d73bec2d885a092d70ddc00143a791de23ac7b588e886bf07ec00186230b210c46232882284070cac00141fb874e07ec145819706d507ee1d380030d9e0cac30c86230b1607ec6e68203259e0d8c184c341125d080e001862322463364001877506be04e48a186cf0406090405992eb1e0a09d411c86230b16448c0fd86190c3e0cac1d381790cb610243508aeb012207b420b83f1229212ac35488bb12d62d2c23e83110cd213e46528c8f199233346698ca119a2077c1844aeb80060d7c8a18203048202cc13a86230b16448c30c861f06560e9c0bc8f0715d6184c898847d08d63b4423246138656196c204861295d70e9c0bc840915d537367968e2095d7196c33486128623394c16e8311006e2baa64fd1230f9d2e2e6eb8d09056e380a596cb2d09012d2e6e68c9e862303bc1888fb700ed255e5d484471715247631c8956800710241a880031695242e479890b224e2472710d2a303493876017801f02b1373670e84891c41367e0678d9e88032cb410b84010a5d367e06f8206800710240014d699ffe0cf458f4d378d4e3f6a694c4f71fc5336e19e86a7070e0fe419e86a7252133666d78b58998b27ac8d089fc92af0dac0a48ef30d4209344ab82d1016a033c3294bf78bfe25ae21d8ef112d52f3646d88b123022342415cf8f10552cc601c803700012bc66508cd30c4e3332497c92f08452bae01e8d3695c7492421145d180060c642e84adda252020c0aa836a95a33be41b5482390463b746cf8cae95871564554c4572629174601285d1144715f42c0891893373a2474086271c591f8629f855b0aba115c0a090011fe917461d280250b260f0c2f580250ba239ec3f08cb123620a2c13f82911a4e37bc7098e4712e7084c11993548fc3123424487e11d0a39c435d8527226a115c29f9001262e15722e8c02510023bbc2fd85ff1d063a343138e2f01261a842e8853f0d320cfc8a747e1891a122474287e11ce125b631b909c8fc3149c2fec4cd21390c6601283190aea35a218cc6cd0752009418c85fd0d6e1a8c23b8e8d18fa1f822fec61b0bf91f865ab8959144517f623b80250bfa20343f0896d18fa0ea47ff8d9b1df6339474784810ada39fa4b6cb57151a299c56843198d9a0ea418c8bf50d6e1a8c23b828b1d1a09d41428cb112e625b47098e471e82485c73d47e18a7e0094400862107523bcc93c8247047205042ac930b0f0218f43f084a90b3e135c7f480b28633009436683a91336108c77d8ce502060c644f1c88d1125266e35680250c42186c1d486a10bfa203429f899b067e3bcc34c82391551266e0f683b51125218634a84408ba31a542e785d10e6b1cd41b240038006218239cc7391ce125fe56e829913c521861d2846112fe266c430897f133616342308efb146e3a1428b89191312336c5cb499b88c2163436686b7139a1a44351836508ee2cc463e8e8c92ff25fc495899b230a2eaa4bfc4610b1a1b3435b89cd0d221a8c1b2847716622564746486192de2d3c66d88f684c70a644f54003874e000c891858b10c2214c1318b590c8616ac7468e8b25324062131c263172e468478c426390a6162c89185171d0a098c3218e8c90a72db45df8853175522162878b8c90c30e9c2c591230785000e1d386cd0006337c23b888510c23a349578ac2910b0e9c366800317ea437c3488365032e337c23b888512fe31f47468149074e080c120828501662dd47ce8f05198925fe5fa85170afa25b64b98e850a4e13343c04885874e2fd486f869106ca065c0a48cdf110a2d344ac85771d1922161d381790afa080c120828504ea02cc309ce8d1962391c7098d2705d603bc9af90628007000c0cd92d080071b341d38003110a184c9578bcd12d9221600186cd074e22149578986910b11dc0018ae30aea0e9c66c88850c8616ac74748858b5625fa001c61b0d9a0e9c23b888510c2000c0fd819b08463c841b58d631eee421c69481c11b99000e442847715c60e9c4308b2d090239fc138800326722b2a001c3a703f6066c0d0820315d632d42468002910b2214571c19b1e41221636683a715e222145968481074e336423b9143101a080c571852f005e2fdc9df851718fa366c73f856d1d1d2bc63108af09dbb47942428ca895e30e9c842819b06d608ac8b28ab315e246044fd4b2d81c62cb266cc6cd074e0ed4442c19b11090ed60fa83b504e525fe4b689951e5e25fa5fbc19b00052f364c791a112fd2d2e14e8a34963f0d8c1b280591db9288e2d58ce51d1d0f0e6368b78853b2c7c1e18025053a00945118b4b0aee) (ReplayFast.packedGroup 6 0x2f3a4abc95713f62a144bf45d7930a0d8c1a0833110ca0dac0a4813900060d0c1ff89e50c3e493c91a82ad0bae1f8423280bb150a37cc6958e9513b238ca542c44708962e124fdc44908962dda4f2c98506c60d04432836b029204e41a18003246a0ffc9278665055a1f8429380bb1d7637dc7508d311c6e276615b925093af46045e449858686162a2ebc5d713d51d2675d82828687000c432814d25ca0d9411c869706861d2498590d726e612ac6b3496ba60a3992486c29b1cc9242e2d58bb89203233c1e388cc91f72c1c1f08a8e8c4f3a7c71c86271d49175e5d4915315c90f764d089330b82175c6d3844b15aa2a441ee8b0891eb3a8465e848d1d352196001820887530adc1d44287850e32f207fc6a10c7e46c407f80cf0c6d217e5368e6490570a2c23e482596062bfc7b885da901b037c066832e900b16ac5de47e19da24a0401947d9a2ca177464090eb089a2e823c4d0830cdd1cd60e884da8cdf46ec2d0466594122f4c57e9181157d18fe8948083009a0daa31bc653059d17965b183c716d1174604a808f1cda20922e5cad715262e0c8c089d8894b1fa46c7440193ca2d121d2c3a513f50ed65528ae7175e45f44f643a5874a2aca1d4c4490896275a1d3c44908962dba1d2d2c5178d0dde54685d115010d7642f859506ba0da218cc91f08962432143cea109263a520aac28702aa12242498e98850f3a4c65b848d1d2107b64f585871161032e017846a804b4d9c568400381960e94012800306d607fc9b340cb9df2009600180cb004a0ea40ff81ed0b1a4e1c56185ac83db000c01286cd03fe0ea4065858d130a16b491f90a923fe40b439a90a5050a0ed421140258196162c0128592819707b45fa80cb0bca1e02065c00303da0ea436686b70d220d9434790ff17ea1a8414284230396032c67583b50b41032e0f686cd07522fd406582850d42108c1d3877c83f74e1c0a98aa883db0a1c0658003074a07b40fd85e708b24dfc0a741fb83da000c0ff83a514460a1c9888443019618941bb8fff101a1f849748fc5086a07ec11582410632008c5e6890a8633032c0018287074a07fc31283771ffe203497484330862131c14ec1cb0b4907ee1b1869106d63bcc193880d25d200c43f0862503a20a7435d863b03f6085468382790832183c392863f14ea2af49648aa2853b1a8483b8e1f0daa341c10accc5140d07b600181ff074a288c143931101961a8429383091d9e178c2f3846706d610bc0928615042a07b479888ea83db06fc0f68613199e1c7c83b8d45243a0a7210ac2872622000c7678467085e07fc9678f0902e60dac8a880cb0a4e288c0df84090d420d4438f9077052a09bc75e82d9080207b414e82151ece1e2463a430987d2119214ecca51cb6123472c4215999e085471f4287853a4b0414e8003074a471418c912d0b960a1c35d82490bd10a1e14e84a5053a000c1d291c5063244b400f8031100a0c2489185d50c6e092430a91c3125e07ec165827919623a146f78e2f1a4e384c15b82868c6f000c1d28309100a327a252c63722c51006547828319d10c2614e83a50196149c31b824923850a7600181ff01960e94312829d0d76000c1bb83090802135463c8eef08fa008c193440181960a7418483a5000620148918c9f0c610c2631283a500060ddc40692e90b9e3ffc4029123061209d4120802308021c945518ab521b20c9a184c5270d763c0434b830909b611040538f748613149c2528a36853b000c18486a119d620140ff829b22c63ab40658625074a0ddc18c832725d21f3c31285cf074a28dc14e84f709f61a3c34b840706c518c6293908c8613032c29386a1000607fc35f8625074a0ddc18483a7848218f2184c0cb0c4a0e94779832708fa180414a831f0c790a0e5b68b430a262d62065c00303fe032c31185928197032c36780030c3e0a0c0a987d911ea1572141c61f01961b3c86e84648197032c00181ff0b260ea42d6858c81971b3c00183a522c6032c337802308460a0c184861721fe2cb2184c2830d9e0e9400191630cde108c065802306123cb430c8b2c86130a0c77786cf074a000c2d681ff08c2458c0fc86a10c6640dc1c687cf16950a0e36783a5000607fc8b1866f084618cc33286a1206e032c31883090c46000c2d6847d07b608040fc802324f6118419392d106ea0fdc092813d071a219441583a7082e09d4072828309562bc2184c6cf259e458c33783a51e0218641844003874a000a47ac53d00ba3c54234425da36e097416e8e5c91db23d4474851311d9055665c84851975000e001802502aa03f456e4735a62202542188734900349f41c24789892e123469e46139202245c28888fa8ba3144c542453f8c2632aa08cc1191935130e0bd8d9286ef09ac66d4319a18e1e220fdc2a9055a033c06f80e322910556001802503f64b3c779815506ee1b3c3378ae282ab000c0fd836306820dac0aa8801259e3bcc3c48735063210c494d431983f60c645dd8002853b149c51b84c309ee11020fdc0030472091c14e8025266a079c10380c90e6a25ac21a853f0d9e17442c98a231e2a3bec7e382490d42186457581fb064e1aa496e41fb804a079c10380c90472091c39a842f03f52bae14e80030472091c012933503ce081c064873512d610c4017853f10023c1487a930d15d525ae001829d004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c12841ef81b600940a98003028a03fc30f8623249e18641ff86a103de10bc232923f206e0a2c0fd9227178a19245e441fb9d3a3a8c2468cbe83df16b42c789fb232e05ce8cf8bce82a718640f740ff8006188c91a402ba37a3fba012c02501b600c40a280ff0daa00ac00183ff02a611640b98145004a036c0a9802b03f6110c11f800307fe39a44ac82830bba42e4115863e84a32ea41318ae482e70e941da82510a2e197c3218b2525de2ac20a9c1730872036c1bb802b02a50a0e42a8a1882e7000c1ff80db0b5a08fc015802f05060c4c1b190e9051609d40b9858d08c218c2141c4a9004908fe0158003246a188411f8443065108fe00180db246a29b431089a1005616b42eb834281ff0904992402b804a185406d8003028a0ffc30d924f246a00ac1bb842f255a16b4891858b0daa163c3138e9508962ea2015c00301b60514012861b246a493c36883ff0d4200ac0fd843122c63b1426686d50cca448c2c586271d42145c5de402b8b9e007c01580310952355c220402581b6009421c842f0b5a0ddc07f8153a08e167a07fc42f00060ffc30d85272246162c927923504063a82012c14501b61a8407f823f0c420094232830902a61abc3fe91c6804b036c0a280ff047e18842938025000616b418990e706c60a0c115828b08fa29b41b543138d2e2182141c0db028a03fc4f2823f80060ffc91a862518da08fc320859505363a9207fc61b0b9e0ea430a84650cce09d491f40258a4e0514141861b01b610c42d6843d00060ffc01290e70482381c34880ff08c2163423e8a6d12b23a92012c527028a0a0c30d862101b610c42d6849b0062000c1ff82ad087e1aa41898155051648e4012431387fe256418982511e963a5c2268b3e8d53036c2d68003125a29b423e8291051603d431f8d06887f2794141436b86d60942141c431087e036c0a28003246a0ffc29383a918da3a747518e97090a0a0a333c3a90c1e0c2434890e90b2518fe91c84608753149c2d680030c2a493c1d484070c1e48e413f859508f90ea634883630b160ea20a2c0db000605142f2d2e9270a419a0f7c2411c0e226a0a2c0db028a10e40f78377812a10dc974414586ee199c0a2458f95e62ad44eb89fc828b179400183ff0c7e036c1bb81bf0da23ab48b18ecb220e4a6491a832f028a134c26686650b1e05e487492390d2e167c2d4924f0516469428b8e371c9e34c465d82b50f0d163e001820c828b036c2c790e9028a1a5c34a916f08824ba22c7c0db0b5a163c486463f8c7e0dda333c6330cce458a31fc0db012a12a4974437786ee188c31f41ef8b3e169428381ee8c7f17941bb457b819e034432b437786ee1a8417f43a98006149c184857a86ef036c1bb80030da2381c32086a1238d0dde06d859306ee000c1f4861f08ca0ea4927432f85ea0cba318c72512d624021bbc00301b6164c1f4829b0a4e0ddc31891070c7d18c600183ff246a23d22f2c61b08ed15ee415924e87530094334852686ef0ffc42f4025804a11f2126cd150b61036e12680db218e21946f190cd00060ddc06f857a86ef15042cf85b101c615ea126c24d01b6431c43284a91bc509465ad8b5f150e47bc581424d849a188c06d90c710ca378c19f824d0c32407478f800324f23bcc11586a105160944354843a84a3049412884650b163ccc23e4251969e09448348c1284a32d849088550849b219406d824d00064334779901d0516094414f848084a3149c78f846524f20494779822b04a211f418983a90cfa153c1bb85e5266638a45a845e5a1d6113436e4377935e252c543837719062a021d4c8250bb22d6c5af91ef150d0c4e5a48b4d160247bc54142519e3e49e409285751e62149c2328823158216f45a2424d8c36036c86388651bc64074128802f00623bcc78f833f0d421194293858b224605241458bf708f90526232863081b721940a480db04a2090412686390752439c1a086910d2e0c4c48e40db90ca0524873834104a2261406d45d788960ca64d091971265036e432814904820ca487383410ffa09442eb89cd0d760ea415780cf01be038c38380da8baf219484281488b97190c5d543a9a6e20b42194c14910ca439c1a08251130a21940a4824125ca439c1a087fd00060ffc1288329246a1194927852707520f764fd8a85173d0ea6749819b04050dae8b285dd0bb2179422585c117410d0e53c83df07c229ba128c247228105264328251029208e4123898482932194128836b06c604e40a483410fc109462eb86210686000c1ff846504a208ac93d8a8d0c46186c293847707ba0ea41d283b51736172c911851312b23a8a1d4c3a922ca17921d4c5d921d6170c5da8b731eb22e1a128c5d70c420d0c232800307fe2194350836b06c6052434b83310d2202ec8a786230a4e2a3430d847707ba2aa412883a5076a145c6fb8ea11a6238dc15b8b7484a3149c1d489d9154627845b9825122a63e7c56f4aa988ee25641d78dfb1c760adc69a4aa38752160c4ecd31d074e276469591971d26467c2598b86875337e46998e3907523a52546c5d70c46279631086a10d5e471a1eec3dd14d927667e183a7232e2dea4abcc6d165e47b455c45d78bae091c11c886512ae26163f08ed1004e44e24abc5d704720ab400192350686092492783ff08ca26148918e9512ae38e24bfd0eb224a) (ReplayFast.packedGroup 6 0x4b822ebc449169117462e089548b9f23f4483844711dd07be8a281ee8b5b11fc4114375805249ca0f8c1f106e90bde1b782f68a7b14f464a458fa142448a2a7c025203d01ce022807286eb0dd4810445984ea3cfa17bc2e905ed0fa690590c88783078c44943ad8912317a1d5c6cf0e550ea641185d0873f34749614397868a4cc41e9439581c63cea1c9c53b0f1243121bbc6931e4a15821b3c39909450d8e2ae925b0f4509661cd8258842b14ec10a9286867b0d141f890f50f720f02180c1e50709052635387b905563b2c0a4914e84b30a54123c18b106508e60f98892843b355c8ac4215a71e19ba0fdd36920c506de536847512650626109823300e90536807814c82db0f74738414d843a41e20a0c75722bd04f62938e84814f2dfc5bb858512050096012813d067e029c1c9826b13261dd4796413d842a009400186a1027a029c19e86a704d6264c69b816d1fda100c1cf80e306023ef209ec215004a029c19e86a7263502ee02b9326804b02ec1d68025014e0cf43528d831f9a0e5c09e83aa804b029c0db8141029a0d8c05d86a506ce0cf430283ad0c42009400186a120e20e2c1c3823903123fb41ca88bb21fe40f412c414d814e06dc0a081fb0175050605d86a5067a0eb40a0814d20fa09d41cb41fb8d4a0eb41b185e4836f02ec37e80a6817702ec05386050046029c1c980bb0c0a06dc0128633246e091c11c8f2d067e431c78381fb1aae04547fa84a907d106de05392c10c4902ee05d81b68493355c25485a50b3e48cc0e781f78c12136205dc249017606de00185cf024a448c7988458817700941d48239048e173c0a087e0804b0854012833f21ce07dc05d402581760854012833d1b063f3491b813d06ee02ec10a80250c0a4b046c19199246e08ac93d81b688b349748a344178192020a0dbc46505360f742c88e3d12fe06da1bbc6a507550d8e13a92368493085496d80a68273144449f40bb842a02ec93c81251de6092419f90e71e0e069c1bb81390c460d8c79a858f0a9d04e61bb80bb042a3bcc19f90e71e0e091c93c904d218e06ec20b8025024a092411586a102721a9499087db08760f6c2eb852710562564362413998da42f409c4377842a02ec0018f1f041105868918e70827304e463790eb0a9d04e622c8b85132226944fe40bb842a009405d86a50c420cf435085ad075208e412392811aae0ddc78840bb842a0094302800302c20d9c05d862725820f742e78139075208ac11c927b0c624dcc13a8d571fda2b1a318d0db12fe18c2313c14d0b9d05860b0829b0b22189c23283dd0b9e049470e847f1d5215441dccba508ea2d3a0b0c003042a00942e78141075209d429d83b901be058488a8a530b4118c65c2899113fa2f140db8b61013611d46894627842a4b0401245e5804a0cf458f838a8baf062488d43dd87ba404a2e7c2150b5b3cb4012458f974a2e248fb8bb88a9f2e7c8778bb288b3176c33e85c10a9e2e920dbc1b7179111064f58b770136260221fc61311d910f604c8d4c87d305cc2cf43c190020f4a1dcc3b5222a0e140f9908b11250ed675791950b410eae13a907c875348dc05343a5886a174a1bbcfd110d10d7612a83098b8217ca120c64513cd08561c980a78006029c1208025075a48d2053c40d0482029c01283ad000629fc564833b042a0c244d54215800600941d68241042909465338ac884830d741288241014e0c8c31a82d703a243021b1c1c313310d76011825085532dac3248b6683f7037c1548942814f029c01283ad000607ec59a8abf18da47b20fdc00303f600941d6923506b90ca614b862a83f7000c01283ad014e31b4194833f06c60f6c0fd83e107a22ae41b5c2971fb10d8e0128003075a0d7605383c712ad0ca60018025075a2ccc0538b2f0b8e190c19f86c507b60f4414b85c4814f18540534309852e0f02143cb3523222afa131cab523222ca210acb3314fe27148c08ac88407038c13741fb96660f8455e414981c63ef206dcb0723962a3a06ac9290c8624aa053c025075a18940128293004a0eb400186d107561a84147828904fa052476286d10d4217ac05381fb19d64304469833f0da233ac06a8e1d053616544ba904d00a6080c06d91031a0e08544ea40db87a234cc70d8e511bf20aa4119821301b60972101c97507b623ec1e882a9019e038c297847d09ae167477a41fb8536165436883ff249e08240df9163246a386c7288df9197a0ee469984d109a60a1a053c6d10d420824675883907d2180c053835c829300941d683ab0a4e07ec14d859508ca052410183dd1d5507ee01283ad075607ec128c02500060eac10441fb8b260fa20f7c8eb21a623ba06ace1d02b1029e06a80d7014d06de579829913f905ce304929e82ab0a7c51b41538f8a136a0a2c1d105ad036e071932321a9029e32a80a6804b036c012833f21ce008a07fc0e3036d009606d8003004a1792053c09307fe22443e08813112e48d487b4025804a051400183ff01b61a8431186190c3e493c07f815303de18cc0aa8443086210bc2c7903709b2029c0b981fb2486465c5018bcf047f460455c4173851648e40cf4155804a07bc31980db0062054c0018145055a03fc30f8623249e18641ff86a10b5a163c11f8251089640dc26a84371d2205540b985ef04fe3862128cba90c922e9211fce971c76)) (q (ReplayFast.packedGroup 6 0x164c352800b07860c4c6f3804d0bea479a189c5930b1a1ee435286550d3615840288083019a1fbc819834510e2403c2e9430f8786002c2c987b904921a9432a858d08b20c3c4538151027e00cc83e8345062608e425583850dfa0e9e81983fa861f1a9432a87b90d3615847fd83852566079c4388cc31e523ea4852917905290926346848110e2038c070812f88061fba005c00b078604bc13f86230b26288c1918e470c6a0ac432d826b04ce099465880ef04920824306889b1aae0efc1da8e6505be0c3c3a286e9074e29cc7388739007a01ea1d3c2651aae0efc3ce924b1fc909268648d5f04c23d82097c27f0016188c1e18a230b2609ac13282490412226c73d8145025e11940b6412f8b2614ec42b812f210616920a2d0c91abe05141dc42499446164c44d8e7b041214f41dc81451abe1b545398def0e72460c5b04145902611d499d400b8016092413586250d4a099c1e1827f04f209d410483a70c4e163435b86bb0289189e1e1826704d61894124827f04f209d410483a70d4a1a6c13281511d860efc0e88636874f0e9c2c6846104c2391a1d3c6a50d3614ec86283bf0c6e07348564249878609e413a86030411002e0058527078609ac13f82490b1a11841d384651d0a39c43e7843f15821ebc46043af83a6078c97b400b84d618943528265078609fc13c82750492163423086b71bde32c472386bb01de00ec10481bf110a09847258a730e720ebc03d925724fe1b946c0800b039e1c741dd837f1b96445c6cb42619ff6365c13081d703aa07746e58e65036a388a124c53b049113ee10b8f7a84930924011845888f313ec32b424984d61894124863d0c4e194423c887c8ca3420c8564627a19211e6357909c8493099413586250d4a1a7c22c879708f200cc22b824888f30d2478b445984120f0e10a86210732164c5118615078504f63a4813c8787187c1e143e9863e09143014393846647f2186d34111610b6e347862684c3365c658836d098e357c328810b1ea9085604c83990b26288c1c981bf042a0b6c31285eb0d4e09ac32a83991c260fc41fb840906da106472382dd04c21cc43a2830d23624d9c94b430d9c26391c16e8cb1052a03bc18682b1225635e46f242db87f20fdc0df839908120cac1008e4701ca0fa465891b126ce349c6f78cef1ece116416d8e2e87d3137c72386cf0cb60fc462b840907d238bc8f4845987e23d1a1f4c0ef00c206fc1b6808b1b460b6c9808e130e861d046c486f30ede365c17881d71a4e07346e542158732085423c439381320e642c98a2319ca0fa40ad8f611abd08561cc867c81330e6435286550c46186c20a8f270d36163410a83db07f202643dc845904020f04400838b06921f0418f82950456090c1c98443073e16a43f0861b233e3e3c15e8bac8fc328d47bf8af5078e2be23e0c3991e4e163410083c110be1f0222cc099042a0fe4793858d07321a9420a87e08783020c0cf928481330854793858d07321a9432a8623082a1b3434d837904ea09e41e086a90132428c167845901563faa1e0c6a50d36186c10a841507f23c9c2c6853b0781085610a83990ffa3c9c4d6858c842b0e643fe8f270b1a1a9432a861b082a3f4410a4901a1623ea416948fda6d624aa47dc0af10a923d67df82d691db3db416748d38b560af209cc1390a262cea45dcb5108ea2eb244dd04721b611fc21c859e910b436c2b9921709a921a663684771ae1219695884d890c315f478743778bbe0dda11dc42f0475217e352925490ab4ac490746078d4e181a41cc99902622ea2419cba50262265a3e2c9eb026224f215fd19f057e18a20a9c1530a4d026635f87c50c790006000809905723552180c3010fdd20ae2fa8c88904b24f409488b09027461c51c480198e63c4c0b843c19e921e2210ac3c1042910561a283f108291f863f082148ffb1b340fc935b0fdd1cae221872a878333941e047efa46244523f0c69325661f6693e866e8f8b14ec0fc8797049219bc22b8c7e8f8326dc14a47b98d4a1a6c313c6930d2e4cba11cd27d04721e22124d0c50a761e5c09f80330952092485285a52466189c30484d68eb7112c2ec46fda06641bc4dc83b48a7b14f4890845f02a2158a089c34902261bf236ec01b24b61a5c83e46678a4e11942c586dc8bb3160c78544019dde1d6c26d43a7804a199c4fb85d70b820e9c20085d90fde1ee44e491f7138d1ee61178307143d0e9e33a83a68ccf009433346dd87ba448c3a48eaa865f15ec19746678fb2467c33345d78baa1b7422685d68f47162479347498e922efc4428b6c86eb0dd40194667946a08bc3338a048bbb467c2ee9197146a08bc4ff472b8e56465c50147898a7619ba3abcb89121625145b3472b8f06465c53247078a2e292237ec26b13251b5602c82528ccf27fc33a89f08c0f264c089907c82971a7c29d86670c0e370c4c5814a8c0f1a7c29d86670c0e19c61a28f52871319c426c426d8126023c169416b8d4e444c936838904da05aa18bc22b024a0c5a354d271043e0e1a33ec26b0d4e338491693948ccf1a7c29d8ed11316052c9004665a2ca28d222cc1d10396288422c4655805a0d1c132907c8c830b4410f82948c7f3eac6b6463184320a52080c1010105189e269897c8c0b03cc0778cae80434a640108c0b02c904060808f36875b0eb463245e5a05a) (ReplayFast.packedGroup 6 0x43b470280cd1f7e342407e8c9b05f61a4434b841b020a38440738c37096e16bc6da860d1b1645740e082b10572354c6eb811700b21c5c2a784250baa1142306c0cd019e03447df8d0901fa326c06490ed1c0a0bec34a8691186e05e46398d7f02f6354c30682b105720ad46eb8e03069e3c0a306c1051c2212dc31f45af819a033c0688fbf1a12041470884b7019243b470280fd193601a43bb86f10eba166c2d7406985f61a543488697019e30dc15882b500d116be3f58e0e80d301a470142fb9fd2034461b863705f638341be8481267a17da17dc0cd019e034470a8fbf1a1218f4707860d019a033c06881051c223efc684808701fa326c03081031c0a106c32c82b105720ad46eb8e0305f6385c2d780bc8cb3033406780d11f7e342407e8c9b0c7f106c31f87768c7b041470881031c0a033406780d11f7e342407e8c9b09ca10b4259863d147a1bc4328c75d093918f606782b105720ad46eb909b1c0518de70a80f71a1203f42fac6370bea383a31bc0fd193600dc0828e1109ca106c6d4860d820a384406884af096e3f7c705460b8dd235b2303c0f71a1117d664d8037020a3844272934d0837106c06885f5205e382a2fac1051c22124c251c0fd1935106e08280fd02310c4e1898e02881f0bec70142bf8b860afa1fcc61b17210fa62f68e5502c90e460e982971cad0bd66ab9247006500861c882f500410e463018681232504ae09588eb12ce04a45164123840a230c4468fe702450cee14d859502b63d84434431d87be438214cc4971b5108fe30f83e90d3a18843688ec4843f0094532831d053220cc10f8b2f132e2e9411f8af7081a45c45eb83db1572069c8dc431d87220cec18e8cd7043e44ea1c8cbc5043e2cbc14c8997047e2bdc19d831d0c7612bc1588883081a46441ed83e307ca2ae420891b9068a069c5e7840f038607142e18297007e03ac315864b0ee10cee10f8b2f14060cec1838bd107220094532921923b90cee10f8411165d0a6614c83db047e2bdc10f8b2f23820f8455c42c19efe08ac205903506060a5c9764299843e1034597423f843e49ac597421f97720cec14c8af7043e0fcc44383f5047e0fe416092b117122d9c7ac8eb517490fe610f83db22ed087e11f833b0c6a1b3c14c8af709460a24677821f132e073420d86be843f009410f83f9124e299442d8ab887f34bac19d43f785420b4a19dcc6d0c6d0a6619d8bd10c3e0a6219dc65b07ed0a665e78bc50b86087c55c833b0d060a6429a8ba485330fdc75a823f97720a6411f821f15720fe45e2802514ca0ccc90c872b257e0d621fcc21f157208fc9a88125004a45c4532423f8bea2e9411f8bb9106643ba1fbc21f0c162ae21b3cc6d0d8508fe5018bcf00462bdc11f821f843e07fc2fa83670c1a3e6c57b4367824a4b4444383c2843f087c18ecbb905332d9c2be8756843f183457b8bcf07ee280c14c831d004a29941b3821f07320f6423b8e3087ef265c18e802514ca183457b8335043e0d5c7bf812904564bcc493436798da0fdc1b38a0287ef183457b8f7f045e0e4630f8bc4863b0c746368f4e863b0fdc1fc821f110e18cc958831d10621bdc32c85011f810c763068af71b5a08ac7bf85f4843f183457b8297043e2994414860717a21b3c1c8831d1f250e463038bd10c1a0d9c155421f843e4b441c892cf043249c494e46078c0e2f3a31bc90b0d85189e413862a8c1b2f3c6b28bd10c0f27e45dc45f5804a299222cc5e708c910f60128a34884f10a425a877f2412027a20bc5592515100e2a9846a8003000421e43fb81164182006c59500190efe3e289a882a3054476143b996da2d5c87c861b12b1083e1d0820e872f33d41cb43b5891a0ed2127c019082d08f6127823d006505a60858168876b2cc403c43af85ba47f205dc05d01750e9e82c86708727008c155434f804649ea189c219004a094a187d05707a5098634583d684bf22c414c88da849309243b487ea849313842588f7c84730f2c1a74149890a2b120a2c18120c504fe3ae87ea827b2a4c1f08b0a825f46f42bd83fb0cad032e00d80ca8227120423f80d127b500be26381e502e2006c017811f0aba11aa080c82b08fd013616e83928017002c1e1836d025e01342f586a70c3619545118e1318ae0b6c08081130c0e1b5c1a281bf027a29cc0ae911d147639c401a8def1a4e0f74257813f25f232c209fc25f01d24d3c397413da4b60c3c4c641018c36288c6af90c91ec204048d883ae8203186c5118c5705b643246af8f61077e1a9c32a86191abe32c401c861b21923d840df8c571c260db409e86d1095e3b140808d791a4e03a404f81490dea3eb47174101852a20343f6404d825e002c1e18145024a04fc51186250412315c16d889b077e08e45398e7107ba18cc8e48739009a040211cc239070a0e9c1da413f825e002c1e187b91df2092431186a50caa04fc2308e7b14e639c42138e1306da1ce44e98b78827f1a9436e855b04c204fc83e8345061f08e41cf8f29070909862fa8157222646b20a2c2611446051444d8e7a84c31a943dc86b70d7615742308d5f04c246c4148828b075e49fc16b889884c3157423082091ff609841df83851c8e0bcc1da412f8b26186c00585930f721a942c683c3061e0c4c1dc804d027e020c83e80cf019a0d1409743b98b1a3b842b04313861e))) (q (q (ReplayFast.packedGroup 6 0x34243b684cf20123842088c5672082385200cc019022238340c38eef2149061e821887c822300640888e12809f15a402781871afd04462b487751afd013e2b285691c2a3ecc6bf4019803212bc0274019803238442ac8e0b02221514004821b033a085a10dc0191c22156470581110a8a002403492a5042f326c01e92ab0dce1c9c4de844f1c1a10a47778e0e822301a42498ea71935013e2ac8e0b003238442a2800900d2013c7068ea71dde326c7078493007a4aac25884290221013e2ac8e0b00323844242819b009d04468ea86e6809f002403488e90b2610fc25b8d0900a64ddc05b401983e2013c00c85fd10f9035e2b38d7e809f00642578545001219b42ac8c9b1c1600f40cd804f1c1a45a44de87530dde376403c8d0901de0b24702404f89ee3c5451b40198032066c43e8e13003212bc26784c11c1e065c684800900d230dc64d804f1c1a123c6ec80c58dca1d74416404f89ee474200cc0190982013c2ab859e809f3b24367900280331aec61b8019206e28da00cc4f50e6a3bea004c1111936013c0348179003238440048207041230dc8da8963042d00260df80191c2205e461b80d72266382c81b80091a12044464d803701d2006470880691db614bc70a84f50189035e00c8e110222326c61b8d5302f635fc71280d71f8e258c51b40d78222326c6a9817b1afe07940bc80d702eb00941e1817482230064708817900d23b4c088866d02fb05f40ded0ab0b2905f63118edb0a5e13d4852858c8223384c00c8e1102f201a49c680831aa6006c0be93951afd010e83a8082801305e408880191c2209242628e0f09a212bc02181cd1b6a07446a9810d037e05e461b817b030235fc7098e25043606f43be90771c2a382470284eb05be03bc0044249803238440f8cc37206e149a088d1b11935010e0bc8069040e406c64d8061003238446638e0b02f207540f181e903ce07946da8e151c1235fc044817b1aa60b2438f8e05095e131407782df1c1e10a427586ff0efd00660218e0d00d205e400c820703ca35fc0f492b48033010c70684e300ce0064284817900d230dc0e881cd1aa636d40888c9b023205ec0c080391afe384c0f2820d0436045c0f8817505b60c0428641f183ca023c0bc817503e20f0a0dec1e50379086e0bc81e503b638540decfb1023e1f6208bc409193603c40448c37022e1df483b8e091c0a0b7c9e0411780ae01a480684d31bae455c16582c71c0a4c0c7014111a0360062021c01902f246c400c85091936010c0888d531dde3cf47fb871e8223326c0218e0b02f205ec6bf81e51dde414c70785031c2a16ac1244043803205e40348c370086354c0bd81811afe384c0f2845102ea0b6c2fb9216808705e40e8820701c240ba00cc0191c16010c070902f022e35fc02181e9256d010e02181790fda010c21081171afe30dc03481790032382c0de819f193605ec6a9821b1c1207740318d0901da081c0df81cb0d7e36d408882a71c2a139436f8e0305de0b0c1c942a781da021c03490431c1a138c36f8e0305de1c2c2f68e171c1e0bb47b7911e84370bcc20c8404837b0e140bc84190fd9045e02180191c1605e43ba8d53022e326c0c08e130b2607940ba8da10fdd045e0bc8069033d010e00c8e0b02f201a40cf8042813b03b47d2809e8087326c021804f9c260d7c0c087751aa5010e00c8e0b052a179c02e8c9b00860094684817900d2229c6a9817b1afe079402784af0966086c234404f806e4e9437386f301da027c0df8206808714240bc8069186e067c64d8119052a125c2178f831c26154c2ac8d5302f635fc22881bc80333424076817900d212dc00c84850926383464d828b01060a446eb801f1c0a0ae46a587f10df2385c3a382e12761006668484b70086110c284804f054e027408b80951c1e135c214844f004a1514013801902f21f2c0ae812d1aa5045e1818c9b00c212dc076808702f2045c20986e70dde1ba4379876d1b321ddc28e81bf0562196c7e98cf103aa38249e78660813b013c64d8d090ea60272153c04f19363814684860b096e1bd43b587771a963ae415882b51bae103c70b41bd8bee11fa027cd09037a007c02782a71bad0bee1408d7e854f12dc0218179052238146a586f50df61d343b68eb91c2e1fc4706841d137a384c2a2858c837b05e40348082822f139c2728e17226e3852073c4b714f903162138e0e813b1bbc6b64069822e0bec34b85a10c0e0bec03481bf024203340de83cf1c06022c3758e091e56045c70a81e10946041470881171c2a139420d8037278101a60828e11022e385417d841b01ce03dc684808701fa040c64d8e0500c200dc15385b31c260cfc2288d7f0b5e4c7c6da806908b6027470480c50de116be305872088b7040c70280fd19360bec20d86eb00d2072c3bd817b1aa5114608e8280867f045c70a82fb03b6077c0f08db51afe38241bd9104854f03f407b8d09022e17d470a421b8862383a08bc2fb0d2a1a440668c3701fa326c08b8e0b043605e46398d7f06be05ec8998d528437045c70580c901a2033c8768e05019a3efc68480fd19360414708821b095e12cc97a8e0e8437106c6ec86e70de600dc17d86910d2e039c06780c9186e45746a5809f05620ad40348dd7037e380c6da821b00ba153c15381c12046116c19f815f1aa5045e06480d1019e) (ReplayFast.packedGroup 6 0x382c04a80690e020b6407285011c2e0fec32382e11c06052470284af227d02fe2718009001e382c0258c9b25561ba4078806100d215b470a859b0bda36d416c808903ae1c02059c0191aa6042408582fa8097016c684805500d2012c76f405b801e015400c8d5300d202cc6da81c1002202f402d8eef22d1016e034801900aa003c6a980b31b6a070400880bd1936382c023800900b612bc16440bd834205f2059c055013a35fc2cd8e150ada0b0a007c0550032354c0078d091dde38343d98011038236d404e8d7f0ada061204ec11b0501003e03484c9001e384427a8528801f01a4264915700ae02d421884670ef217542a280191aa6027464d8039037e3bbc70682b1012a002424680f100f21b9c7a886e1026a0424007823d046a375a04ecee100ab02740ae8d09017e13142648e111c16086c05f815d1a1201540588e13012a02cc70685691afe07cc0c581751dd102ce05f815d1a12015405884c9098a039c6da84371c16384c7088491095e022403481e9040e062c6bf806303ae0a443f88e05017a385a02ac01902ba342405f84c90ac6382c0348d5301ce36d408684af098a384402a80b3037e002470990270e261d4c96382c280ab00646a98e130a8e011c24880090096015464d8dd725561b9c3938f5108aa327411789c8817f02fc00f919a817f4bd470585970032354c0738db5021a05746848e13001201a461b80b5037e409c384871d09e24b640d580bf03ae07648878d7f1c12326c8258ff8813b027470a41eb839a34220aece13012a00240ae8c9b1dde38342478dd90602039e24d80e7030b166c70a415d9dde3834709823b008701a40f2818b0085039e707809d9c261594161403f81d23242008c15d1c0a039c64d8011007e017400c8d53013a04346da810b1afe00242f381850ef60ac415a8312830b326c02e80911c2230dc08c8497085e3e0c709847f24fa44142a9884a82bb0a1401fc03f01cf00646a9809d021635fc00880690316067a01fc03f193600243c3403f8596326c00c8d53013a042c6bf810d1b6a07ac0848e1101da00fc04b800900d22e2c7eb80770dce1bcc88f8e0f09fa13fc7068e150aca0a04709409d81ce3bbc008809d1c26039c706815d095e4bd40c2415d9c223834271809d1c26039c17880ed0032354c01f8009013e1bd437d870d0eda057409a42f189160b0e7778e0c81cf027470980111c2203b400c8d53007e002470784b3013e1bd437d870d0eda04d40738c9b0586122c2c18e0d1dca0a440d68e050cba385a161c0191aa600fc7088e131c1e12cc076809f0df61db4270815d8aee146a073c49700b5027670880ed0032354c01f8009013a326c0738e0f2022447a073c09d193638447778e0d01ce38542b68d7f031e0a0493e811f0b41039e00c800901da025c7778e0d076a025419f409d9dc2004604e8e11012e00247058d8b1936004424284911c1a384c77784d70342184a008ce111c1600246c58c9b0032354c0ae8e13002215140d0858c8023366437a870d01da00fc0738011026905766cc86f50e1a03b42a390270022039a04ece1101da00646a9803f00120b0c709809d1c1612442a38d9901ce1bd40088372813b0b0c709865b1c2203b400c8d53007e0274217815d1c1e12cc270809f0df61db428f86190b66412470a415d813a186486d409d8586384c32d8e1101da00646a9803f012e0024706848b09c6027425784b31c1e0254178859b0b2e36d42ae835f193605741da435f8862014423342f19c1a061470942c38586384407680191aa600fc1788e0d1dde383c259809f0de21d747708eef1c1e38443f58e0a85e3196c70880191aa600fc27182f11c1612dc242809c85e33b84161c65b1c2200646a9803f0012326c1788dd900b61bbc259876d1c1e02547778e0d0586385419fc59b060305746da42c381da138c290856d1afe0a0408d82c285e338440048c9b1b16382c08c92170c2e10bc77f858a8597326c6eb8009243a38120aec0191aa6070408686e50dce1c74379815d03550b2600c8d531b6a070464d80091c16362c70884f51f8d057600c8d53038201a40ed81d91c2a382427f91011b1a0572161c4b31c1e025425b8e0b086212bc00c8d531b6a0704004850f0586326c3bd82b10592063c70985b323363852164c1e5003201a40b882070036457a161c1e5031605d46a442a78c3215ca14cc4af0966119c02b8d08849315a4709423b8ad235fa088c1111afd057670182f11c09035e0eb80090e2a1c743b78f5b222e0b641f3836d07760ff4704405b9bb203a4835404f8cb619dc3348e051c2e0b847ae40198032057400c804f2246384a027ce1300b6382c03480d7042e384410d804f1c1a186c823421b8012326c95586e50eba1fac707818789fe3fba06bce151c261dd406b41858aca385202dc1870032384c230805b1c1a15a40c28d7e842f188c76d4187803205760cd858c80b7016c00c8c371f8a05740c392170b9248bc351912310b9061e012938282bb006402d842f08ce3f140ae8029004e4dfc30891ae82bb057400c805b1f8a177c2178c37245e17fc23f415d8032016c7e2842f225a119c019815d03363be411d81ad1c2e375c7098211085e12bc2ea8c9b0076061c30f8615208234a486d8e151c2213cc2d98298830f326c6eb84af0012381499687290dde)) (q (ReplayFast.packedGroup 6 0x2a422b845f2046008c31980250266024c68a8172815301a431980b3017a02cc034928100c602a430f80230c6619cc7e0846b01a200c42a09263073d02f602b867309b102ce012806300d2008c367805f0b36294c76c8ee6815300b4901409380be4a0425384a90b3609cc81183d280f3415c1e840698c3201a4031863300f213640498fc10d7e1a2490f409381f24a2203cc0690c4618cc30c809300f216a4766859e80f3087c7a282bd00f1024e291863322c604cc29d926280d318cc034916300be166c130905e80fb266451a9173175101e65d48c0f0b6d01a6319806900c601e435f8d39094e1a2c4ba82a501263454958863310fe0c6a03cc59b0d7e1a8402f40698c661afc319868925f6167c0fb86890b3e4bec3048689243e018c31980f71f81018e319806300d24bf403c8ce71d5a4d0c191807d05ae0b4405482a10e164ac433d407d80d218cc03c86bf19ce3ab49a192fd00c601f415082c510c901f634585a91e4501e603492810d7201e405892fd0d9e02a4105406980c618cc2cd84a700fa01a405986be80d31a2c1918d1507a60f5c87280a90a4a01a2059c32300fa12a404a86331eda027616b92f1015e0a8c019407d80c612a4253802d003609cc840406380c63e04733859f0d12150403c80af06e901e697e863309b20e241fb92b080d318cc16982d7241e0a8c8bc4063804a017a02dc643057d01560128a1080a33d84966404f85420fcc1ea404b81620e4482e40438062007c1294019972e0064588862300950066204804f172e010c5c880250032290a027c61b172d012e5ca86cd07f20ecc96a404783ce4caa021c621171d006600c8b950c462e5a00ccb1100862a649158adb068a0062021d1dd046208b411791970b82212442680dd22e210ac08786db0e7a010c8ad8ada80870c141dd8fa722122e4a00ccf35172500467dd8171023e157a007d1dd0cc900260288e11001e0024061400f80a23844021804f08f610e424080471c16004464d801900d21254709852f0ac2012a004c0191aa6004464d8039001201f40078e0f09d601540238e0b085219443724055817e01460078e0f008e382c00881091935013e0238e0b0022326c021800f1c1e002427b80e71c21011e00c8d530022326c01c8043001e383c004842f207e11ec70884df0a0603c470a80471c26125c2d980790dde1db428d90c90531011e021842f08f61fc490b8c370166011c228818f1ffa0b6c2fb40478086140c70a8011193640fc70880f11c2e137c2f580191aa600e40078e0f011a00246bf81df009e011c70282e11ed1013e0ef8011193603c470b8061001e383c04680191aa60024701880907f60b9c37491ab1f5e497c3a5875f0c9e144425040478086140c70a8d7f03be004464d80f11c2e03840718061001e383c04680191aa6002402386e50dd21c5438e93cf02d238241b684191f1a0ff40c88db4808f004464d80f10032354c01c800900ed00460088e130086011c217806900a2020c0c58110808f00646a98e0b008e003c7078429009e384425880111c26151c248844f0e9e1c3c004805b11d62cdc0c584d71afe042c02a902680b7004400c85628023013c00780191aa6002403481a11dc246c46848e6d09ae009400888b5026223e429d83c0809f0064034804f1dc202f2027c043207e010c27b804f1afe07940c59052809f384c705804309ee30dc1458dd7009e40e4684404f8032354c0858063001e383c2148047011a016c027801480b7003c7078429096a00646a98547008e016c229810b001208b409b804f0e21016e3a8804f8e8e159c70a804f2005010e02d81e51c1a027470985651c2a010c3048e108087383404e8e1300b6010c7718c9b091e003c70780090032354c01c80f100f21b943ae81171c1603146848737095e20b2062ce0d001e383c259882c813b010c02d81e5003201a4140818f004e047c08e81750245010e02d81e500860a0404e811f0cdd010e0218c9b037e383470985651c2a035c02d81e5018a18246848e1100ae045c70540d79c1a384c2b28e150086326c7068e13091e016c0f280d700b6047c00c8d53007206fc0f2800f1c1e38342168067011a00240628d09011e07343048db51c220434078811700f2382c37284330da6084401940d79c2606fc034858f042e00440f5866e818b016c0f286090021010e021805b9c1a01a46bf805b0ada15a470a8e1303423fcc0df91b11dc200640348d09017a004202dc11b1936016c6bf8e0d0ada38540f480c50c120462062c0191aa600e40078e0f1c1a002406b8e1101e2031403c40d79c1a003c707800901ae133c4168d090ec21ba46ec411b8032354c64d803900b6003c7078e0d001245a441687610dd201f208bc00f1c1e042600480e7a55604fc37240d780d24932061ce1503d2182202dcd7f00b602fe70884af03e1016e257800f1c1e383425984b11a12382c02b87370b7606fc6da805b01e2326c770824880b7075c28480191aa6003c7078e0d09d2019c04680090ada15a470a8e1303d23b8464d8119007201e408b80d70dc901560df87588097185c2c5400f80b6342400784f5098a3f1a007ce11058600240078e0b0096326c95586ef0eda1b943aa86e901e2018402d8d0900aa030c05f8d7f050202740f2801b1b6a022407381db030e3852073c4e3001e) (q (ReplayFast.packedGroup 6 0x27f441284491ab100066888001025229a20a8c999127a4dec4ae40a79df246c4677824f065610240df8fc7037a054405341db82f2188c14591b119de093c13f832b0812038c06882ab033e4a940ed81bf037a054414d929683b7038499541d9849e0f0a0ebc0b102a631e20d8cee10ad503d621d822304ee174a053c0f51cda029c94b41518ac6156c1148150835316641b141919efe04fa06cc3b301b105d60548f9b027d0376032931281b3009406c8a3502ea234c08440d98c4603640ba817d02ea06c431183b9035206c431180dc81b3036436687d281b3188c06c81b101bb05d43108bb111a62f1a06cc1b101ba3c9c0c8862301b247c44da40d982ea17042ea844301b208ac2ed40d9a1460c7c36686b70d1e03647938465205a24bc77c855c836306c40ba8645231506c60ba86451e9e1b3421141ab899a149a0d2d18d0d89064606e9170830b11fc2408031040505d631086cd01b203740ba81910c4606940d581b1030a28020d8c0d902ea064479380dd035605748b88a8883572eb45a990d910fa00620d2c1a523e22eb20d2d1f1036106463118191088605d406c8621034a06ac0d8cbc30b5637d45e041ab8f06467c4ff41a5975a1e0c4f741918d9a0364311909707b606445db90e11769064636681858a9a425a0bac0d9004a04240ba857d146505d601281639b5e042206ec6cd0d6e1a44092836502c6036406e8a3302c61b3435b8691024a0d9406c818501ba291c2bc86212172296206ec175030a058c06c81ff032203744c1419182ea07fc0b180d90c46064409889950dc643e20c8c0d902c606143118ba302ba2d220bac18502c605d436686b70d2204941b280d90d361fcc0c88ceb034a244c53388d6834b04b400c8a6715bd06460c2816301b206445b8812d11fd06460c2816301b206440d58909124a244c98485770b5606920d5c12d1746006428985ab0afe06967428da51d15064630e846108ca06440968b990bae39c20c8c90922aa23c20b1c6cd0c46058c09286b70d1e15740bec0190cea234c5d3416382fa058c098812d0322188c31081ff0772261c3ad898e8323151409586230c42245c18c85d882c705d436686b70d2204941b28f27021215dc2d581630152059c7e48e8a82c716ac2bb853502ea04942b88163034a1b1c1b7827f1c2505f636686b70d2204941b2817d0cea04220bec131025a05f40ff86210256436433a891082fb102433a895e82eb3c9c311817d032205d40d5813112a219d44a641ab832206143118f27035505d60c881850c463c9c0ba81ab954219d400c41758c4607fc0c8817d1e4e04b40ba88c8832306140be80d91e4e2a74098812d129e07fc46641858d9a1adc34781250ab905f636686b7024a1a3c2ae8f270d9a1adc348812506ca283479386cd0d6e1a441b28a0b21b218845074175825a3c9c33a81ff119d05ce0128a6a82d701742a7414b825a36aa00dc5ab233a05d40b9865b037e0eec2d58ed125021b1c3618a6707b60f7c3218c1702fa186c29d869f01aa2af4599814b0736262c00d816b24c905f62d586c30c8605f477e8ba882fb186c0bac7a702ea19d410f865b0b561b0c5338643156e305c59587a3124505d632d85ab0d863bf4141417382e6186c2d5865b16861d247c5417382ba19d459e415d8b563e8a09fc8db0c36236c46b813f0cea030a0a4c3a10c42002a09fc62311b104e61d08025001504de31183b8826b102c7bf830304564b4c168412b91e623dc31088f702561b341d98623255e0ee2095c09911ba04ac1dc91a7118a190c36291d707b60f7c14b90f311a904ae31188f680f3376c03c41238866100a090c1210471047694a82568237084c12e411980763da208bc0990223188430f83b916d6043e32190f916b104365ac8ad30f4e2c1a04ccb610c4602645a38efd16a102665b0810f150e04345818003105e1e8c04c410f821e16ac5a8410f821a2c0c0018a310666043c4b4811122e62d1a088c10f021a2c0c0018a3112d22d841dc885b11de162466f8b5b0cea2d42087cb51021e43c4566410f821a2c0c5b086cd0d360ee467581390b6a15dc5a388810afe23ba086c10f150e0ee408691ef16b5043e08b83b902220d141e8829716ba44240878b60822f2b343d38b5082230f6c1dc83c7021a2d6a087c20f16b5043630d8b608213295c3108a2f021a294452781090ba22952086c61b14ad042e2a480188213188c52b40f98d8602f62d480bc81cf0c7c20484151442494c6b283f1073216fc70f81cd01ee078c103825902f211dc1588c6d1be2392473482df259609fc65a40dd8262006206bcd5d0d6a35ba061caef0c422bbc30d80c2818b15d485c40c395ce2b2c3118aed0ba22ba205fc3df166902f6852849b0c5102a645980a9117a22e428b90af133d02ce23b8e7e8153188c45f40a3825611d43f94093916e4014463407d804a28e2034c6491469018e4df83df1389014e03180250126014c00e834512ea01a42cd805e80d301a405486330ce61352029c06900c6008c05492810c66024c05180530ce63f02029c0690126018c02980250046187c02f859b0d961b3c00e8975066216a424d86c707b60f5414b8263212201f2051c0cf019a028c42a4093804a024a029c02500d202a4862809300a619cc90740938152018c0118633012606c2054c0632502) (ReplayFast.packedGroup 6 0xbc06a862c805f009405489291162008c12f846f005d022e0128f6101160c3430f86150675023624d84431fed022e012835b0151022639d8042810f186410f4085866219fc041ca5b0b8901be1ef8134809704940254021804224ac037892123ea22c449480830c7629da041c06f124224a42e1802101aa020c45180250152240c7b980f9121d020e93588db004224ac49480d5234e23448ed86c480df49ac46d8021125624a48d388d1068a3cd402140218c3e49ac46d8053004a008405440438c2a087a017c61f1241008648c8903124200848fb890e80430d442c9853b219221f4856925b024a04540ab81b502e9004612280e6800b424c002802f002200143ca80210f16010c01080050f16021c045861f08de1e7a021d0c30f5100be012878e80430014017802100861f5c4314043a12a424c3cc40218042010c9bb888880870014010808d21261ea469d861710dd00be0108005044a00bc3eb90930f4900be002930e8043001484987ac800b0014447802f000b0044010802300860014046808700de0e840e68d2280df022404683a11b8d010e0028021011a021c04583ff008601bc3d887e307c238d4697808310160c1c72682ef2055020e046808b0d96339c4019091100d01be0de804381121fe47c387e4800b00142d48021004a020c037804281071fe441a87c280df188c0de91f5101500160458005010601bc04381cd1a2d010e3da92450f61001603780210d36021c6c08ecb1d620e4c06f81b30b3a453c35286a302ee436c437800502a2010c3608d0b0bde34b2002c02107260ab411380cf069e02340458d7d039e00143e680f50bd2029c84881ea80df00840378ecb004201bc6c0808907260ab40718031044e322c43790db010637546db85ef1ba1020e2d581e280df02240458dbf014a022c0448dc100de218c324808280df02240458ced004201bc6dd869b010a16cc6de80f703a205bc35f87bd099602dc0a0801f029e12b40d191bc82df022404586b31b710296044808b1b7e33b405286cb21a236ec044808b03c616cc3578dbc814b008434d850119da03dc35f84cb016e007c25640439a8215b467d4021814a02140448087011600840da90bb1a0233f415182a102de13c40d791bd02da02140da8d010112022c0438cfd05460a840b78025010a42ec0da8d010112022c0438cfd05460a8427881af0f7a392c8cd8042835f37f40a184ab1de105be0da90bb04d2129c2548dfd18f605b47f78043836a42ec91485a1223a1a5c16b8d8d07a50086012816f014a18ec9bb81d9035e2404042808d010e00840f580431a5e076c6a14043a6ee05bc0f58043014a07642cd81c883d7022404588071f2a28d20e4c08526ee008431d823f03b206bc480808d010e022c0e48d350c86424443941c9810a4ddc01080870392190c2d58d4683b30224043808b1a0233f43c6928d1a0633fc36081d903b7190c0e4c1c9103907664039245103505be9bb80a50112021c04581eb03b605bc67e928d19fe072484a81f282df07ac0b781da83930f7c405416fa6ee05ba0b6c89303d21e22052d377039a02c40ec816d103a21041dc850f014a0f6c1f083df0fea46e440540a5816207c405280ab011202340458dd31b76373c17c81c908c613fc0fa916082db02c40b641f387be1ffa0f8d0d10a5a4a0a0f5c08901161fe47ca80250f8505b6046808b212a05b20f1c81703b7022404581da837b022404583c482df05bc044808b036a06f20edc3c501850766046808b10c642d443341c98112022c0ded095103a0f14405416f811a022c41e416da16a20fa021c043018505466878d470bde34fa07ad27b055a0d041b440a7810e022c3dd8819057621ca017d09910f2187c3eb88948023004401740838c3621ba021c835021100be01287df0086223c012802f0f5a02240468023036a013c10087d7112a3adc75f868b1842345427f9160805f00bc01287de805f022404380830f7e427c42c81c7005e4afa041c97910b202340458eb5112a42d44474043906a2042017c443011a021c045846f10f2072422e8844802300943de8780801b0e6419e400182f2188c2c986190c4605e4000861f07b20fd46b2832b0d9e0044995800d1e2a21f48169307125e05bc02e8157098d004631180a70c3e1b3c1d58ceb08ca0a6c0b6400d82b63d8400640018656102432d81790c46187c000804301060db41ec8011224616542638e4719620dec1bf838300120a546d18e2f04321aa2008c1790786164c01780d30022131a041c1790c46000402186190c3e0cac3678ffd098e16540de8f151d6a40b42f2892e8087020c053861f064e0f6430c832b0d9e1df481b86330c6a010c4978031205a16b2021c0430bca16b2041c32b0d9e029c04185bf0d7d029e34f9123254d020e30f80830efa18d436a80290785020e0f3838d06560a541bc83810c32187c204877d05fe40dc319808302b606fc89185951a4e37bc72384bd1d19020e1328083014e155c1e186ed0751029e34c83a50ab5020e13285590aaa1a647e880f51cda208c5a1400183b609fc004817923620a2c311832b01fa067c041801f1aea00049078a230cd2164c6938def1cf6391c0c48e8c80030a2c0bc91b119de03f4041801d055a007c0cf8ef903b6188c30f81d9064e09fc19584ad014e054400089a913be))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7434f81bd17c22f945f482df00ce121c5f384650982133c2578beb17aa13a402080eb05721dc40f0900317e106f603e80e70d3a1a6c34f86bd092a123c62d8c4908ca133c25782d718060ae40fd817903d906be5ed8c2b091e30ba0a2c13709ee01f40a28bdb032330bc24a902f185105160a7869d00fa18042fd84f70bd61a7c0c881450a56119407d81af0353039c5f08495188d051603e814f0bd6039c34e869f03522f846278c35092a46dc6238763099e10bc0ac86e517fa051460641a9895e053c35e81a9080106be0d7849517ba25cc5ea41af987225cc60041a980fa43444bd81a9187212545ee41a98bd6084c9aa872f0ec61d7c37281a517ce2fcc5f5842909da127c34d869f0af2172a0d2c69b0d3e12549968c610b0e068e2e58ba88323039c0a785fb0c0217ac6268c6b187e46dc4b9872f180e1d7c07d90d112f644bc6338c5f095e10a4276849c82a3292410f414f8d3a411209bc289029e314434f8f8304f604da0a7cbe30d361a7c03e84950283162c62b41378d3a1a1c342869b080d0446244807c81cf0a1407381110cee34a2088c6770cd64db2073c0e7051e3152073c291026e05e403e869d0d360a3c13c811101ce189209bc69b0d3e0a6c2c8828f18ad045e57e864315f504462f58be30012309c078848d1f6a314c37285fb0ec646dc62c410d8c920432087cbc10c862f0a086c645178d039e147869d0d3e1af45f1867718aa01f4249848d18a2314c23290db12f6136205bcc55091a314a04cc025078501f60c883b9021e01f463e90f880fb01f40878b5280fb02dc04c85eb00fa188c94989591e9d02662f581910772256404c82971fb2043454591ef1609026605b85eb12b20ee4073807d0c4202648758b7d0cc104360c883b9021a2c149158acf068a17ac4ac86c507b617ac4ac807d0d4a0e8408b835d070d04362f5819112b20ee41b685c70c561b0c36282e503c2045c1849165149219840328c1d1e9a050205bc111013205443db813700fa464431183b9021a191433083c7060a0c2c0a783e51e9a02da0a8c09913ba04dc012899d00fa188c12083b8826f01f409b86cd0766188c96a83b8826f27040888099004a42fa086c5c10c8a17c427791de81cf01f409b8025021a039c0a88a1f0c7647d44ce410d82a228ac0d18639146a043404c41a38cb64b5c03e4151822e068c07381a500fa04dc0d191f513a205448d389ae82a3068c8fa89d10c8601f435283a10c36273c9158151137506968f189c0834701f49bb863b0772068c59f8b550c3631f478e41a380fa4ddc1dc863b034627e459c41a380fa4ddc1dc810d8c8617e2073c07d01ce04349bb863b167e0ee403e80d90aea276c5aa410d81ce000c51a8111013204340738a8b20da2742087c61b00f9039e08780e68323188c03e410f8d7601f41d992ae821b01f4073861b18fa0e7435d81a481cf04dc03e40db85be03cc073407d96d601f408783b880fb01f406d810d0046036c4ea861f013208bc91d410d8c3e25bc06d89d50132438c91e8b4e81b701f406d8b6b15a618d47bf822b06461864168821f05520daa06dc35116d6187c0c88b0701b606d40868ebe82cb42b44c6410d8b52472c547834502c9036e1a88b6b0c3e064404c810d168625bc7b98b4f026616a40b2834501b5064604c810d16863ad480a8b4e821b187c04c8b6b22ca08ac191860312de014c569802514720cd408691731d6a2d3a0bad21f009e08042f641658b522d640b283d3240a069c4b7802514722f5c0e185b712822d3a0b2c3db02c905be579822f14390236688808d1a0a34620b2cf8f16b100061d9800082af0e8c92c4135963604d430d8b1482a33d3c3ed414181e6139405b4135963604d40a08b00829f19142e090eb075e17ca0a0c1410ba22c620a0c623163504d63108b1281bb09ac67a838e800b001406e412b800a3d7a08cc005023101ce0028072822b00147b440f9800a1b6207ac0051919039e0028766818f001406340d5800a1c0205bc0050e0900560028014815700147a140a7836a080411f85cd0c72286c5708245054602ac10e85e8814b0ec4010408d9a2229c415b8de0811721b41b09028805f009410a4021804a00bc29d8021093642942d28593219206a4092916b02e9008648c808b12060084495802f0ee6110c2c9887c8043187c490802f12520094010830d0b264b9a010c02f00423ad4473408b805e0084473897112520094054892b01aa022c4908f990cbe467c7a588b10a120232045c92b12522464017802501524d44092812b06b63e7c1158ce3043d00be012802f1ec2243c8778918805f009405489290116008c09f825f12323e54017849b034e168c14d91d281170084473808b19ba1b3c06a90f91231022e045802f093605942848919053616f2045c9211206243c8fb8918805f00bc14b8929011624ac30f80a6811700bc14b8929212244240218920805f0084473802f121e022c1158dad014a248418f8f63059e240c47e8097097d029601088e7143600ba045c02f0116008450d88e681170084473802f12420c7c494890f004a02a4642890306b6464c7b0402f9252009405488b1005e029412f82b7011502964948025014a0c3431785c70085029601280a9014a0642053d0911241029601280a90117008c7b0835a805f24a4045802304be) (ReplayFast.packedGroup 6 0x360068eb517a6086c5de40a5842e003444880a7042e04744cc800d004a0c7c0088ae1048a286c30a8a35157a306c75e885b014a0a5208ec00d000628d408e821d162d047611f8125023a20e210ec00d0022085e10b821d004a088c51a421d83fe085c5d48afb00423d5c21e4217842e00344028bbd1d6a2f4c0ff8a231e7201f210bc00d1d6a2f4c57d821d133100360128a35140e085c063822f001a304210bc2171779088e41c8f9b15f5087600d8bbc801b2ef410e83f1001a0e6c3ed88050d4e4bac1b3400d801a087610e8003146908764028abd004626640c180210d8e0f6c9758bd30437057403e42178c3e05145e942159412190c503418d831a29aa087c3cd1d610436086810e84230d140d441c383861032107c53b0519041e26d84dd09ea041c7dc41c387b6056a07ac3e501e906960f38d8d11e9031e0e1820f15e62ecc0d2899100362f2c063820b1651083e5e481c31766014c2d5920c83872e140458bb2818f083c1dd81a5132221d45d9840d07ca0f8c0128a5f0b5636bc2dc86c30aea2d94273841121920ce40798125018e4df40e1420fa4d62bca0d2c1a51652083c579821107b60f848e08ab484231b1c2d48d0d093633dc14b81b5004a2f2475f8792841f0694107420b8c66080e36781ac834b069401281ff14be0084101853b0f5e2e7a101c02114be080c5cf812d041606d40bac1752165080e5d98eb5040506960d2802315e506965d981a5041f49ac59441a5834a299c55a41a590f602644fe83bb1b06297c19a8f7f03fe2ca44b081a50815082e7cd8af284072f2c4fc8bc882b3155c0ac41f788fa01f2026d171009905ae8cb88ac80973dfc7cd822b00950106020816a83e7010495441f1808247ca0a6c041029907b602083a683d7010481e41e380821bb20f0c0411981076e020865283b3010467541d58082413a0e8c041245d073e020898a8393010411141bd808240c20d7c041206d06b602086be8353010434c41a5856639020cac0411262153a0c8c82300f906363218a3482bf0f7c160415b84d61a9c1a28396829f112403e41458c2a01f4383821e82833c3403e4137888e01f208dc51100f903ee2bc807c81df112c03e40eb9fba01f2073c0411d8903162c680d8816f369c03e408b90c201f203fc07d018a0362020d34700820a4c03f407b892201f2036c48b00f9019e0e7815e80834d1c033806d00f6010407386b90d7a0df433d407b811601b6036807d0d3a1a7c232878501d501b6036807d028a03aa036c06d028a3192036c69f00fa12343c2806d0d1231a427c84c124c501b634e869f0d1201b403d807d028a02dc07584650982167a075d34b075902de036808b854e010203fc69b0d3e050203dcbf100f62f640a2856717dd01ee34d869f00f601fc2c88bee80ff1a6c34f829a80f706345f1406da68e010407386b90d7a19ec34d869f00fa0df403680b71dd64d8a036d34700cf1a6c34f8bef1dd62f8a020c07d00f6019c34e869b0d3e01b45ee804117ce1194257807f17b6189410985eb26aa25cc3978bd50ebe25ec8678be9105a2faa03fc06d26a501060369353008201b45f6849117de019c073869f1dda0a52036c07b00ce0104073869d0d361a7c350936100da30f403f8c5d18d218942f58c55051203ac6168c1f26ae25cc3b18c050dca3ed40bc817b01de305203fc04100da01fc631848f18d2022c1448c5481171a7434d80410c4a17ac0338c3d01ce4d8403d869f185a4d5c3b186e51f6a05e42c8407f8d3a1a7c232804100ce30f403d86bd085e25ec4279017180a30b42f5897280db01ec033869d0d3e124c246806d187230ec232897b1f0606b42578bfb18463104170865d1ec901b6246849300da0a24628869f1f06314a036c07b05ba125c24980670082039c34e869b0d3e0a54312807f00da30a4617842f12f606b482180eb02b22fe46198c311832302427381df088901fe2f5848d092e124c07393610d361a7c9ab87630dca3ed40bc807f0b22317a03fc1790d361a7c03f859118c901fe34f869d08ca1af407d407b80ce0104073869d0d361a7c6258be1186a4d8403d86e50ec601f4249848d188e31247c181ad0c4a30949ac92fe80f7039c34e869f0d42104c623811b20f635b403d807f184a2ff401c8179181a31140458e4b02b602c4236411b81ce104c623869d0d3e1af42468465189203ee4bd840081df07440ad4067829e0654020860104fa019a036d3651859019e05b807c8083010409b80e70d3a1a6c03e81450c4a17ac0338be117de2f6c0778be7090e2fa427b85fb0c022fcc5ee935712e61cbc5ea875f01f643442958beb095e01b48808bde81df2f6c5f780e70d3a1a7c35e8465099e0b5c9a240678d3a1a6c09b81450c4a17ac03e806709ee064434e869b026e051431285eb00ce13dc817807d0082051434e869b026e18942f580670bf618040778495035230e49ab87630dca0692077c4f700c2039c6268c6b187e03bc170811b12e61cbc3988c070ebe03ec868897b0a56319c62f84af00da13b462180d503aa4392033c07d01ce1a7434f81af037a019a020c1450081065613e8be2828b1a6c34f858a81d71a6c34f81950b2101060a2814f0bd604dc073869d0d3e01f40d7804117de019e6268c650912317c23284cf180e315c4b9827d187d010603e813701ce)) (q (ReplayFast.packedGroup 6 0x18ec1a6869720460274057832505aa129c099c3cf0b49004e34a83bd06960d3434b8a1b15c20f3c00985a48157005c0d98025015607145df40ab802e02c40d9800d0086190c0558133237e031a099cf910266197a0add0f9131104ce221823b0e92262422e9007003102ae00680170366102415880ab018e18e400686430cc20c0c15482d08157087c2e3864321c2272c8b28d7b0cc247ec03282dd26ba03cc271874501561cc41f78c1c823b18ec26c4017804a014c0378083001a04cc34b8f35043e005c0ad811c82670a64063800d0086020c0588053002e41cc037811d131200641a291b904963dcc80383d1037606e410f8b7f08860a8447d81ec80df16ac89185b680a7020c006865b008614ec01280b100a604cc0b2806f12ca0574092855d0aea05844cf4083801a070c3218299018e170c7a586c3093616a404186970b3d070e00682870496087c0e18b348533187c14c4175801a087c1528175056e4b8a156d12500190aae504823b13e907066928dc903823572154c297054905fe6ca8e8502fe3be465741c983920a52151c9a1021a3a74751806d1d4909b67378caf022239e2034c00d135229a403491d683eb1fdc06341eb92ba04c457241b5912e3c74435418783fe00820bac6491fb212e436241438086008a027c0e50bda079c51285a08087010c31d81d900a61b44210826d009d010e02180c7001a170c0da8143002e0f4c34b85a509361eaa0a1c17507b6481c0ba81b502860804021809520ae13fc449866682eb050c0da83d30d2e05d20a1c1b50da206b40a183d30d2e16940c385a0828706d40fa82a3058e0f240e9914b03ce07ac68685a50b6215042a1814283d7003424d8d3b043e1a9c0f5919b095a48a40a1d1bd02863bc20fac00d036a0f5c34b86910d2a0d142d285a109362ffc0fa8d871a760bf4307821e83f30094058404f83f206d4027820107d203942538d0c854f3de42d242a5801a087c6368fd883eb0f5c1ea81f520b5010e30f804305331b4466e40438086187c2f58c6d001a171c1948a1a823b0474590428f81f63cc2146c5a9031a1b0a144c1a506ad07be0f785ce850303bc785427d94d6046c520427ba33e031a13bc399142509ce0d385a484c32eb47148b2283fb29048f189de838b16ac0754097831a07f202fc94924d628741398277038a025c13d81730c66042402f859f09b20984853427b816247d44d44277929202c44d487dd148109ce0d3889304c704244288dae84c314ec428407d893201f212fc47300f90976242807c84b3146403e42578a1601f2129c48d00f90946247807c8493124c03e4245892a01f2120c58700f908ee28b807c8473121c03e4235892e01f2114c58100f9089e23a807c844b15f403e42238b0601f205dc01d0175056621981588003009400041578d4a055a0f7c5d503dd083e95c80c68163083c53580b1143a083c53581b30439083e03e865b031a083c063800d1e96126c8bf919f14c2290422185091fed08769358a28841f187c101c109043629aa0fed26f001a07f4006926f0c2a073a0fec18d1fb2087a058c1b303fa187c063800d1452014c0588133202a29320fec0172076003424d8d3b010d057600b835706621f541e940b1816207f206ec9f9001902c606e80b1036605745c640b192ee02c454b80dd040614ec4ef815d171a1b3c6738b41018d057603e815d16fd080e50b8b7681bb02c454b9191161d02c605880c7001a2dfc30f89f9171902c64bb80b121ea0a5c00680dd036628fc5c640dd801a170c4ef822f06b619e42ed812526de2dda058c97701ba2ddc5eb81a723720f6c05840dd961e0d144bb853b001a02c41aa83db082246e41e882df034e037414b81c5043e44247b241fd804a29020f0c07d036e0d0c8f089a0839f475c06341a5866a0ccc53a41618a1e01f2058c40d161d005e19180170c6a3e5c0b080250c3e02c40068045018e0f748cf4161a2ce06cc31a8160802f187c06381b303ce005c85892ed045645940064017836618d48b3801702c33b6414f81a4802f005c17c816125d9005e8b381b30c6a005c8de81a5834a0586115800d0c3e45940634017835e459c3e481fd0c3e37f40298161001a011400b8d0d0a060c4403e40178bda005a0b0c05303ce06cc97b87c90c3e068402283dd08ca05820d9c635040505b67ea807c82cb04cc75a8b208267036c0998f450d8e472c1ed815b155904ce07580db8b5204ca037c84316fe2c3c87c8f8f1b5e16ac208864b07ca15f406d85b8808b011402980450c3e4d0c75a806f02da059491a8f8f018505b60588165018643e492186a70a7642240b681cf03c21e5c4c681b322f20bd20b2c04b0f4e0422037ceb514522b247bf83171f35011675a804500de059453f8251164105968c88a750f4e2ab208ed191155901be29d81b502c9011608e861f001a031c75a8045041e087431a806f0185087631a90f900de1864921420f82121e9c50e40458b86207c5878a2916422b242d590f91f360cd47bf86c70c9a192c0228683045a0fb42dc85390a6e145407c411d868a083a07ac63b1eda0c8404e400d801a2ccc08e82b111162ef4402840d21f216e407a8410842f0c1c331807c823b281c0068b33023a281c01280a5146904768fa8bd2814f185406340a58c3e478c063400d801a2ea405287fb018d) (ReplayFast.packedGroup 6 0x3f3c44940118a76072c100889300861692007c013001e01240108025002a007c00d8011001a025c0d2804b0886117413d404b802a003429d90c50ab604942c98359027608ac9b98ce30936031c7a5822f0429004600f804900421d2430a801080870b8c2f6401b801e005429d8013004a006c14481ff0fcd007e01080a70026003c00f8051005f053c8cf800c803f005466b80250162004c024800f034a005429d800d0b860cb4115831f25e20a5c8eb862f022e126c1398f948027012400a802f003e18ec89a8043002642941158fe91db614c47fb80c708860ab2021c01f09520124017801f094e005431d91350086408c66b824d112606e40dd80f4808718ec22f80af020e24e416b401f801a009401780b1001e012400f8abf0666225c01280430161007e00a8643010a007c36185a9214a224c0dd8013093608ac7a58359018e049493a823c802f0054025805f0c86056c36185a9002e429404d91b280bf05b45df402f804200940e280a7002a042491e89f48023003c0b68025018e4444084400f80421a9c00780111365003e007802f001a18ec01080490c2a031c3a4919f029e012a017c021009218540638025005e29ac9098f7f15f900be01280210c2a031c017821b021100be10d80c30fee27d2007c049001e1d241cc800f00421a9c02480150a76149c01790a505c6498c283800d03b6266a017c01500420e643538095013209ac95e92590f3643ec449400f804218540249135005e0084024826b0732017c0068025063e02c4063800f04563d8c3208297048e475c1ed9035022d017e063804900be27d4155816c80bf012401291e3040501465bf8a9714ce2b62025c16d16fd012630c8021802a087c00680211d6a012446989f48093012430f802080930094010821f001a031c00a86490d8621dc06d9260804331b4006821f06ce171c05e8014803704245098a671439005e2d589f4802b00941318021002a006c06181eb21de2b9200ac015002e0044010806f0032262450b8aac80873e840094017802e010c4fa40178042005c006804913f22622024c049009608bc063801700a2196c098861502e9014600b81450031012e00b804b01ba0062025c0210cf20292024c01b01862b9401081eb21dd006e19a801b06ae00849a4401b80423bf400b801b1301010e010835113d60efc8774021802e0124021804b0186051400a8187018e0124021804b15ca008456c844d018616146d840218092010c0258ae5002a0c7c301822b03fe35cc010404b8092012c00a81ff002e196c0108f570032068c78e8b768093012402f800d00a2005c32d804901120aaa02fc61502a2005a028c01702862b940618223047649842da40498092031c11789eb1dfa27d200bc01510a606cc028814300be005c4f580df15c9017e02f8015004a09dc0288143004a287400a8853036626a48c0800c80a3014400a820b10a5014600a8853036602e4012805f04c60ec4012801510a606cc7b0805105363774220405f90a61864031821f041e017a031c61f10a5017e00a88530c3e031c0128017149a06cc4f5822f2246162c6f74017a246214c30f8281018d005600b8063002a2eac0b985e1051d01268ee80c6802b02ec00a802500c622941474015802e018c05d8083002a0124012818c8093033403183df0d9216a4012805e802b003405f864302620d6c36283df07c6203c8b9900706720cdc313867f009218a421492a1002a1c8c39f910d213e367436140bf801a0c744ae4083802e018c04180bf23ea24f205fc0250176018c00b80bf051a017a05fc131051d02ee00680170b9602ec041813513ce27aa05dcae524d604d2031c063028602fc0728ae50216087c08d813701f602ea085c0a701f63b1a072d26b01c9018e072814300c649ac56c40e580c602fc587800d23122c82031c02501ca018c02580b080c7003407280bf00c6042c08e85c3014d047607280bf0c8642da085c00d0e76087a031c143002e018c10a86c481cb050c00b80bf01ca26fc0a1811713ce2b22072c23f018e02fc02d800c817f005c59a814315fa02fc20640cd804a2872052cefd1311005e066802501ca293405289eb002e057c57240a581ca0094526861f018e02943c140e5814a0502066c1351dfa2c82052c0a5019a04d206fc61f03e9029606680df004a27ac0528a4c81bf005c066926b15c9033630f80ef018d02ee113807c816b325c6bb817b1aa102ae12984c31ab502763bc81cd0b4901e605d81d480bb16f4085404f8bce017430d804e80bb017401286bb0c76291466a404f8bce1a9402786930d2a0532027c04f0bce09d40ab834722f21a9434b8041068a0b4c15780cf01c614bc08e404f8bce017435281a903aa056409190c88023494c20a81b321ea31b400682970022073a00fc1b5108d004e00b801303720334070830f0d2e037c02785a4802702740678017062a0a847b18043059e02d400f83f31b0a038c0098078813b009400b80ab01ca0c7c009c345002e02741a586970086059435d8013026604840ae41658d2e0b441e7813282bb485410341338b4a466c2d040e582ca007c05586970086057400980e5016a12ac09982ce8027005c0068013018e070c07b82ce83871a5c14b83cf054d059618f801682bb02ac34b80170c76027425485a5079e0c7c168409d81ce))) (q (q (ReplayFast.packedGroup 6 0x1340044027804a05e403480270ad605fc03e8eef04da01fe20b88a7001a1ab42ef81d080fb000401380690ad605fc0bc858d0412155414e4027800200340f28069195e05e43ba81711ffa3574013811f06921a940c081a91d0a47641048377027101be13f800880d30004006817925ee079c0f48e870c46186c097924080c7485c96f405f80020822023c001026a464454e80b7152100461d0800c800300341d9800d0002011c00c80d90aea016c00680490002003c0238019002600443668ba3173a3e3c4ee83db212e27a2023c00d01b215d429a8daf001a03642ba80470a95014e6f48443192e014c12485731bd9011e02380110002102400c813112bd01566ae8d61208e000a029cdeb1bd2044464b40518aea0a02025c0ef232d010e021903a808f00340ff800101890106113856e8023003c006801101b215d401281090092016c52e4011801e0094084821b001a0094000807f1495000e63b82531ab5000600683b3008e00440008003231e107c2648fe92149000e0068001008e00443668cd70e6d000600680d9008e156400885890d9a000466b8efb19ca359c8524001801a03642c480010022003c48a4001801a004406c80030b12010402580010c4601a445789a7025224ea000c00d01b216240008623115d00060068011000600044da89f3134e060c49d404b801a010430d804b0c420034023844301b216242ba8051115a22ac113823b00f9014600680d9008e156400880030b1201444f689a31362060c49a4051888601448cb89ee80a308ec7fe81b080970034020861b002203642c4840900d2012c02a812912be19d449b404b915a19d44554041801a186c02384430022036400185890aea010435284150c421954311931900d2012c02f80a9027e1fdc028404b80c6014c02580a880d3003406c80470c36485c2ac85891aba356c04c8253049e31da031c98f128e1fdc4ad405f801a188406c80470c36485c2ac8011000615d4204805500be018c11d895e80c7003431080d9008e156400885890aea035c6f68099025208bc3d04055801a036402385590022000c2c48109047606c404c927d03821e42020c00d0c420034020800101b2000c023861b242e00442c4806300d201bc02a8a63044e059c7fe8d9280df01bc5598183131d01be83691f102522542034c109155641b45d84063801a036402086ad0006011c30d92170ab2154c00885750812017c4af823b1cf206546f682270e59017e02f81291aba356c8f8823b1175017e084805b847616f2029c12902c501060068623001a011c020845d01b2162400180a90c36110c025800d01b216240238443000602a422e878300a3016c488404b8f06247a020c00d01b21624008861b008e15642a98d9f1dc2003c21f804b0d5a1884020902d04de0a5499b81c08097227c450867511390126310800c808f003406c858900920a4435a80110d9a011c2114049801a036400885890c462454006861b01b21ad400880030b1204040c840459db6411c0c84011808a00448624045801a1e040068623001a178c30d80d90d5a1ad42ac916f0aa6110c0018589040202640cf8ffd008a02a40248051063e09e420c804b00a6244448f805b8cea246a029c22f02d5012e53d88cb21d62332024c00d01b216242ac916f0132178c30d86ad0d6a154c00186cd032a090c1668cd7212e07c40e983cb0299011600680d90b121ad4366855922de02647fe8201033e178c30d92170d5a154c0018049008a012c63b8cab00a602d40ca8237212e04840a64053801a036435686b50456014420c82790fd2002412f807280a3003436681c9125d012e00680d90ab2154c36681d323d60272024c00d190e01246c881110492364c6ca861b0ae501266438045801a03642ac861b242e02ac2b581af035500862d58aa6803f007c0108cb9048a3a6a010c239022232f200fce95196e09447484017994e399412882451cc2485c72f401583960822009c61b0019003e311800d8026187c00786d1001a3374009400d804a003c00b8021161e007c59a89c50026005422e8a290a7643141a9800d024a17143218a1506b50086009861f001a005c00789c50042259459a8015145237d42d48143112649dc5644021801e2cd404d8015023643f425d8443093614ec00a8561024a09cc0e34017803e00843a48021001a005c00980210286187c02580490089012e4df8ad9042e2bf2024c7d1002a069c44985a92489008600f8013002a25b400786d0803f187c009c00f0026031c00a853b0042014c01281fd0116007c0844045935209f47608a6a8043011400980c724d60082022c00f00262c3c0458b208027009400780150026014c00d853b018e071400fc015168227d200dc1c50211004e00f8013018649840754013801e006c063801307be0fb41f5881f12ca2c8400683350b8605b47bf8f9b0d06096412b822d0462049c29b80f880273e14009401b808a006c0fc40458286006c063802500d2021c04b401f804a007a00dc00f00920d440a18015018e003400d804500b62e0200dc0c702860d4400a801b137e05bc29d88211319006e1ef80150a762634221883b003501260a1800f1592031c02487f71389012600a800f06a2039c02286d0805f224c84190c8804300bc56c401f943a003c10e401b801e10344e24013802a) (ReplayFast.packedGroup 6 0x65c148828b04fe00047238d5f01e612046cb80270026003c0038e7b204a24142718e650e4a33e47174001804e004c00e800d032e000435d80570d1e1574014400180da004c00e827f001200340cb818b02f2003c0009025120a007c0178e2b1b261c646ad401f80261202000c06d00f6004c00e827f00120a2c148800d032e062c04080fd003e05e402480010042018c7e284831ab2397c6c88de9084a01ca010c02f05d200bc6c98e7f1ab6390c1b781dd09ce00c2000c08b220200041688022803f00340248013001e009405186bb146e009c00e80fd0e06065c148828b04fe0e144dc83db220240942ae82d1081a025400f807b04461774043401f9a9e495c026401d803a32c412482531ce23b5473d401d80f608d40368ca91daa32aa00bc38b070a0d1405e400d8026003c01284810132005c06c80eb1fde118400680d303ce0794072801d04de1c94745895300410036075805f0092004c0128085018e02c4064800d03ee039413780cb1ffa0a5400f91791a19005e02f8025002e02d40724017814e03747f780eb0132004c24080491ffa02dc006810301fa09bc14a81f7002e01642ab859f019214f49838d1c816f3fbc07589e2814f017c7f78cca8067029c0194099801e28da00fc08b0092004c012801714e6007a00bc4c70172005a018c0f3025500be730806d1cc9007600e81f7051601240fb8293004e09fc0078477005a001c0368e6a805b11dc12e807b00fe3aca014c0fb044a006200ec0492715003608280fd0062034405b847b03ee0074009804908d2003c08180f70052026c04c8fef005a099432a800d052900b607e8103014e00b475e8630805b00c400e913d005d00a608280fd0062034423d81f7003a004c0248469020603dc0168029014602ec4768107004a03f40828049001e028c053857b03ee110c067805f0076015c34880c30201041e07b8103005a00a401880d108f603f4082801303ee00740248469001e028c05d88ed014e15ec22181d9004a003c00980490203028c2ee81068177004c07e8103019e3af410c82950076017c0738392816f041407e80d1006201249c5847b03ed007e080801e809f02dc07780ba8003000468d400d809e0032084c00104c1041e00082a2820300040f040ff800206da07cc001072903d6000810e81d700043e340e58292003206fc00102a903760008e2681b7000427d40d9800204ba06bc0010279033600088e0818f00043f640c5800203fa061c00110290306000829e817f000476b40bd80023e2205dc001134102e600080c0816f00041a140b58002419a058c00125ed02be0008eae814f000490d40a5800246f2051d1a3001902760008f2881371ac400640998d56003204bc6a5001902560008134811f0004586408b80020ffa044c001164d021e0008b1c810b0004106407580022392035c00111bd01a60008a2680c3000447140578d6e0032026c001138500fe357800c807b1624006403b876e0032015c0010055005600080148067000483f4027801a009402680690b1200cc03a80270c460214030826d0d5e188422c938b25c206f40274027806601ac00680851c8a00fc01d800905ba00cc02680690b12009c30d8f830902411c73784df1d0e00f408a8069009a077c02b407580660a2c006808500ea00cc02680690b120094357861b0c4212040c884592716039c9704085850a00ca03ac00109be391403a80ff1cc501d601f803b00120b740328069009a009c03a80d505ee015a03ac069009a077402bc18f1b2900fe034804d0342181201dc27500670034311800d009a01a42c4861b0c4200cc1be921700ea3a22019c00d000200cc12a806100d237b4657803b052a015c740804d0b1239e40c8842d031e066c081803f1b2a357468d80731cc501d603f8e6e80c301a40d0804c80af01340348ded0066084c12a801300ae068414a4057801a000402680691dde39e42c480270c420a4465781910ef2119469284af03f6418c15886e5065e1d8c03a8e888067002413f800d1bda01340348589004e32bc03086ad04f2186c3108e450c0a4cb437286e70eba1bcc0428e790322032c232938b095e352c692808f00ae1de401981231d02109421a84e9093e021c23b8ebd1335021e1338211055e11dc4cd4085a2623bbc0c281e31d123a04133822106f20b848478d9503ba398a034c00d0c36003403480630c4602140438e89242e39bc310807e810f141432b408581c6120203fc10d01de0a0a034ce791d0a0944657804d031615a46ca404d801a0134742801300d239e41288239195e39bc8d8819f05223494311827f051615ec72280091bda06247444069802601a40898cae80d3004c0268e85048a485c737404d800200940268d5d00d201fc10280130902028c73c407f801a1884006802700d2021473781ef0c3601fc0c8828b010d01fe86d904700fe135a043cded037e46c413f82911a4a002472282dd04663f2c8c891fc810b01a40268d5d1dc232bc01c803f801a3b8465781bf004e1abc3108465095e020c01f8d248107134c0d6407f839a168a034c01300d239e42ba8027044e16f4489407d81ce07ba034ceef208e4292026c00d004a01fc73786ad009a009c310861b208e436c85281ef09ae07cc51d404d824a009401380a900fe06448d8828b0522349413f8ded1c8a)) (q (ReplayFast.packedGroup 6 0x243d780608003002c024800500360054007800100062acc55085c101de45ec8328a9501ce26d2001c001001e0054024801b0006001c044906d01ce0132001c00b0036000c000800f009200343d78b9c801b002c000800f0b82001c04a917b011d001e00391ec8007000400780108003000c000801e8007002c000801500920014004801b0126241c117919700fa22a2000c0010006002c04a8049000a17ac0238016800700646d9801a80030034000801d0036001c02480150042279c00291ed0005008600587af0129006600780190482004400c8241003f01240028009009603341e34011800a002400888ce8033002c007817c802f47bc54d4011a32201d2005c00b007a0044864400b814a3fbc006800a800f001400386490c8a003c55d4007804a005c0038645001e01a200bc007004a002405483e102ce08a41138370800f464400b8a9f001a14cc00380170c8a03bc00f82410031007e2a8812d003300240078074802f191400b8049001e022200bc3330c8a003c024800907c23c6c48f40018526000200ac09b000100460cc8000801b20dc000400ba1920054449400980760002002c0110001000e07389b08003004c005800f0012003400b802704a6006490b80b30002002c0048071009200f400680170032032c9c59217004e094c01280030b52001401a8039006e11ac0918d1d00aa348403385a4800b002c00480050002012400680170032485c001802709ce00f423284af04a6364c0788249001e05e41b6807720161b946e2875d0b3639dc250919f0219000e01384e7000a00041298d9301e200f40bc836d1cfa077c00f8003201604546e282e701ea38aa001c0cb2716009c12980710002009401a8039006e11ac0918d1d0006348403385a6803f009c27380f104a605e400292bb1cc209d417681191bd5006601380f1049200140388179012e06446c8848106fa078c82384df1cea0d1473980f903be4aec72f827505da046402940178002002c004803f001e05e42b98527002e007c0148018803f149c257803701d2418c37386f3013e06fc06f40199a3e04446904017800200fc0d581ac801b00040c7800a8013003c000800b007a00241718fe9208e3fbc27f800d19560114656804908ca12bc41687650df6063c0008005009200f423284af007e025c00b808304ea09e46388c971a96328a006c0090016000400280970326003400c809c801b00040058193001a0012004c0010016002400f8cb3031e44c429f401f800a025c007800b0002064c13f92b313720e1410880f920490026004828b001632cc65a80490042063c0004009800a0004005817906da007c1488c97196a09e4004821305d6096c3998ef7031e008a014c4d10359008e002809706da321c95989b9070a3d6c10882f3015e324a00fc0050002002c0bc836d003e32d47248e8f1be2064c0ce8d9b1ac605a438d8f4d075e01ba00fc049000a007c659829500420dfc3608ca68043003c000800b007a321c010807f1951008690b856d1955007e00581a1000100661a2827f0715003613f92ba8017012400680010b1a001401288930122002a006c005004a4a3c0054005800200140c78ffd000b01240078005002600042ba8019003e0034140802323de2ec200fc019000215d42d58041005238a45574019800215d400c805b0502022200cc029010d00160078005012a006400085750b56016c8e58aa0800b004c0008025007a0014054800f004200fc015801f0212478c016401f8056007c71491ef122d00ae46788cd0cea232200fc06100ea19d40354005800200f40098025014a00cc240802f000a229c77c8190800b009c000803d014a120402f81bf005602ac00780d9006246c4770801f000a377a018d1cd094a1b0465a402f800200f400780da805b039c456402980a20002011c28115490086000803d0a4e10fc013400584ba364c6908e7d03ba03b46cc84e504fe1bc40028008803f397c12e8e60803b170452491970a12110c8fd847103ed00361408bac800f0254050855c8003004c007800101c6007405186bb004200a40118007001a007c11a88851cf5001e0248007001e000400e80a30d76038c01080290046030404b8027200613d4016859f1a1a1a5c03c402d8052003c000801d0092004c05186bb01c600840118027099e13d480180072716110c0608097004a02fc970859f1a1a14cc34b86a9011a177402e8b7513d9008e06080d10046075c013900309ea054c05691a90b4500a600080e3003a00840038049001e149c23280270047008c03d82351951008e73882491961008604b827f0e06005a00ec013001e11dc00e84430002030406280070092004c007802109ea13dc29392ad00fe008c014804f04723a72014c07f0046013c7524021803a000406080c5000e0124009800f004e01ec014802121b600b2014c007003a00bc03d8001018a0124009802901ae3992017c13702c20062014c0ef008d008622184d504d2013c03f8ea4803b001c014801c803f485c655401d9ce200040628e6501c6004c0248007271609bc00482e900ca032c05281790182137c07080d1001e485c0bb8e7b1b2e1c9407f81dd05ee09c406a804304b249a423c8026800f000400390c8801b01b41298cb0800f02940a380c08003003c51b800d02f2004c013801d0316) (q (ReplayFast.packedGroup 1 0x148c8800680130014004801b0002002c48d91cf155d002e004801b000203bc005814b1199002e8c88002800f002c54e400380160254000801b0026) (ReplayFast.packedGroup 0 0x250092004c00480010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31222 : (runProg 6 (evenMask 217) (s31222,get4 s31222 0) p31222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h109 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s31222 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4396 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z798 80),Z5304,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1602 u127 127),Z6070,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u116 Z2649 116),Z7557,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u84 Z181 84),Z4699,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1007 84),(R Z5443 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6750,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2947 57),(R Z7754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4856,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5588 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z6926,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨Z561,(R Z5019 u60 60),Z561,Z561⟩,⟨Z1385,Z5738,Z1385,Z1385⟩,⟨(R u43 Z2251 43),Z7220,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4462 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z5342,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1652 80),Z6270,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7614,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z270,Z4748,Z270,Z270⟩,⟨Z1051,Z5470,Z1051,Z1051⟩,⟨(R Z1895 u45 45),Z6825,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7787,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4892 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R (R Z5636 u60 60) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,(R Z6994 u28 28),Z2055,Z2055⟩,Z3445⟩,⟨⟨(R u80 Z590 80),Z5198,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u84 Z1429 84),(R Z5779 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7267,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4543,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R Z5371 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,Z6446,Z1706,Z1706⟩,⟨Z2826,(R Z7689 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),Z4799,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R Z5509 u100 100),Z1105,Z1105⟩,⟨Z1951,Z6856,Z1951,Z1951⟩,(R u63 Z3231 63)⟩,⟨⟨Z476,Z4946,Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5660 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7021,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3545⟩,⟨⟨Z657,(R Z5235 u100 100),Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5853 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),Z7342,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4658 u112 112) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z5408 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,Z6626,Z1757,Z1757⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7734 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),Z4832,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5547 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z6891 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3325⟩,⟨⟨Z492,Z4985,Z492,Z492⟩,⟨Z1328,(R (R Z5696 u60 60) u100 100),Z1328,Z1328⟩,⟨(R Z2187 u110 110),(R Z7134 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R Z5270 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1560 63),Z5986,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2596,(R Z7512 u28 28),Z2596,Z2596⟩,(R Z4308 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4408 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u80 Z807 80) u112 112),(R Z5310 u60 60),(R (R u80 Z807 80) u112 112),(R (R u80 Z807 80) u112 112)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨Z2656,(R Z7588 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5449 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1822,Z6756,Z1822,Z1822⟩,⟨(R u121 Z2952 121),(R Z7762 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,Z4863,Z387,Z387⟩,⟨Z1198,Z5598,Z1198,Z1198⟩,⟨Z2030,(R Z6961 u28 28),Z2030,Z2030⟩,Z3412⟩,⟨⟨Z576,(R (R Z5040 u60 60) u112 112),Z576,Z576⟩,⟨Z1390,(R Z5745 u60 60),Z1390,Z1390⟩,⟨Z2284,Z7241,Z2284,Z2284⟩,(R Z4044 u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4486 u100 100) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R Z5350 u60 60),Z859,Z859⟩,⟨(R u1 Z1666 1),Z6370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7644 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,Z4774,Z289,Z289⟩,⟨(R Z1072 u117 117),(R (R Z5490 u112 112) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u109 Z1902 109),(R Z6840 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7799,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z452,(R (R Z4899 u60 60) u117 117),Z452,Z452⟩,⟨Z1224,(R Z5641 u60 60),Z1224,Z1224⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7000 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3491⟩,⟨⟨Z620,(R Z5206 u60 60),Z620,Z620⟩,⟨Z1433,(R (R Z5784 u60 60) u117 117),Z1433,Z1433⟩,⟨Z2401,Z7274,Z2401,Z2401⟩,Z4111⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4561 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z5378 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1724,Z6506,Z1724,Z1724⟩,⟨(R u63 Z2836 63),(R Z7696 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4806 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R Z5519 u60 60),Z1114,Z1114⟩,⟨Z1957,Z6865,Z1957,Z1957⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z480,(R Z4950 u60 60),Z480,Z480⟩,⟨(R u121 Z1277 121),(R Z5667 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7043 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3613⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5248 u100 100),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1484,(R (R Z5858 u60 60) u117 117),Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z7357 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4666 u60 60) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5413 u60 60) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1761 u100 100),Z6674,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2910 116),(R Z7740 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4838 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5567 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z6895,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3353⟩,⟨⟨Z514,(R Z4996 u100 100),Z514,Z514⟩,⟨(R Z1339 u94 94),(R (R Z5702 u100 100) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2198 43),Z7154,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3690⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5274,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u63 Z1566 63),Z6002,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2611,(R Z7523 u28 28),Z2611,Z2611⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4415 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z5324,Z811,Z811⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6138,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2693 116),(R Z7592 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4716 u60 60) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5454,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1829,Z6761,Z1829,Z1829⟩,⟨(R u121 Z2957 121),Z7769,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4883 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z5610 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,(R Z6972 u28 28),Z2042,Z2042⟩,Z3418⟩,⟨⟨Z580,(R Z5045 u60 60),Z580,Z580⟩,⟨Z1421,(R Z5769 u112 112),Z1421,Z1421⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z7249 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4494 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z5357 u100 100),Z884,Z884⟩,⟨(R u65 Z1692 65),Z6390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),(R Z7651 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,(R Z4782 u60 60),Z293,Z293⟩,⟨Z1076,(R Z5495 u117 117),Z1076,Z1076⟩,⟨Z1925,(R Z6844 u28 28),Z1925,Z1925⟩,⟨(R u116 Z3115 116),Z7827,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨Z1235,(R Z5647 u117 117),Z1235,Z1235⟩,⟨(R (R Z2082 u100 100) u112 112),Z7004,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3501⟩,⟨⟨Z631,Z5216,Z631,Z631⟩,⟨(R u84 Z1437 84),(R Z5840 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7291,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R Z5398 u112 112),Z910,Z910⟩,⟨Z1735,(R Z6538 u28 28),Z1735,Z1735⟩,⟨(R (R Z2872 u117 117) u127 127),Z7701,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4811 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),(R Z5529 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1966,Z6878,Z1966,Z1966⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z484,Z4963,Z484,Z484⟩,⟨Z1288,(R (R Z5687 u100 100) u112 112),Z1288,Z1288⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7085 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3639⟩,⟨⟨(R u80 Z689 80),(R (R Z5254 u100 100) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5866 u60 60),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),Z7380,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4290⟩⟩,⟨⟨⟨Z141,(R Z4679 u117 117),Z141,Z141⟩,⟨(R u84 Z997 84),Z5425,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,(R Z6721 u28 28),Z1765,Z1765⟩,⟨Z2920,(R Z7744 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z341 7),(R Z4844 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5574,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z6900,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3372⟩,⟨⟨(R Z541 u107 107),Z5006,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z5712,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z7169,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3823⟩,⟨⟨(R u71 Z748 71),(R (R Z5294 u112 112) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,Z6018,Z1580,Z1580⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z7530 u28 28),(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4447,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z5334,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1640 80),Z6178,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7597,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z265,Z4734,Z265,Z265⟩,⟨Z1032,(R Z5466 u112 112),Z1032,Z1032⟩,⟨(R (R Z1839 u52 52) u164 164),Z6802,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7777,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4887 u60 60) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5614,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2048,(R Z6982 u28 28),Z2048,Z2048⟩,Z3427⟩,⟨⟨(R u80 Z584 80),(R (R Z5052 u60 60) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u84 Z1425 84),Z5774,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u109 Z2334 109),(R Z7254 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4506 u60 60) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z5361 u60 60) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),Z6418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),Z7656,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z297,(R Z4792 u112 112),Z297,Z297⟩,⟨Z1088,(R Z5501 u60 60),Z1088,Z1088⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6849,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3200 126),Z7850,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z469,(R Z4933 u117 117),Z469,Z469⟩,⟨(R u57 Z1245 57),(R (R Z5656 u100 100) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7016,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3517⟩,⟨⟨(R u109 Z641 109),Z5222,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1443,(R (R Z5845 u60 60) u112 112),Z1443,Z1443⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7333 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4583 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z5403,Z935,Z935⟩,⟨Z1744,(R Z6566 u28 28),Z1744,Z1744⟩,⟨(R (R Z2877 u117 117) u127 127),Z7714,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4823,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5540 u60 60),Z1129,Z1129⟩,⟨(R Z1974 u110 110),Z6887,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3320⟩,⟨⟨Z488,(R Z4975 u117 117),Z488,Z488⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z5691 u60 60) u100 100) u112 112),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2177,(R Z7129 u28 28),Z2177,Z2177⟩,Z3649⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5962,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7494,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4302⟩⟩,⟨⟨⟨Z163,(R Z4687 u60 60),Z163,Z163⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5433,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1788,Z6740,Z1788,Z1788⟩,⟨Z2924,(R Z7749 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z363 71),Z4849,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z5581 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),Z6913,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3378⟩,⟨⟨Z546,Z5015,Z546,Z546⟩,⟨Z1378,(R Z5732 u112 112),Z1378,Z1378⟩,⟨(R u43 Z2244 43),Z7208,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3866⟩,⟨⟨(R u80 Z787 80),(R Z5299 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1585,Z6046,Z1585,Z1585⟩,⟨(R u116 Z2644 116),Z7535,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z801 80),(R Z5305 u60 60),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1603 u127 127),Z6074,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2651,(R Z7568 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z189 u100 100),(R Z4701 u60 60),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1008 84),(R Z5444 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1817 u107 107),Z6751,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7755 u28 28),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4857 u60 60),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1182,(R Z5592 u100 100),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z6931,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R Z5037 u112 112),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1386,(R Z5739 u117 117),Z1386,Z1386⟩,⟨Z2253,Z7222,Z2253,Z2253⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4470 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z5346,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1654 u94 94),Z6350,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7633 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z286,(R Z4749 u60 60),Z286,Z286⟩,⟨Z1054,(R Z5471 u60 60),Z1054,Z1054⟩,⟨(R Z1897 u45 45),(R Z6829 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z3046 121),Z7790,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4894 u117 117),Z436,Z436⟩,⟨(R u84 Z1221 84),Z5638,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2059,(R Z6995 u28 28),Z2059,Z2059⟩,Z3446⟩,⟨⟨(R u80 Z591 80),Z5202,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1430,Z5780,Z1430,Z1430⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7268,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4545 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z5375 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z6478,Z1712,Z1712⟩,⟨(R u63 Z2827 63),(R Z7690 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4800,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1106,Z5511,Z1106,Z1106⟩,⟨Z1953,Z6858,Z1953,Z1953⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z477,Z4947,Z477,Z477⟩,⟨(R u121 Z1271 121),(R (R Z5661 u60 60) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7026,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3546⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5244,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5854,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z7346,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4659 u112 112) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5409,Z943,Z943⟩,⟨Z1758,Z6634,Z1758,Z1758⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7736 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z332 71),Z4833,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5548,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z6892,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326⟩,⟨⟨Z493,(R Z4987 u117 117),Z493,Z493⟩,⟨(R Z1336 u94 94),(R (R Z5698 u100 100) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2188 u110 110),(R Z7136 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3666⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5271,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u63 Z1562 63),(R Z5990 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2598 116),Z7515,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4411,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u80 Z808 80) u112 112),(R Z5315 u100 100),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6118,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,(R Z7589 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4713 u60 60) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5450 u100 100) u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1823,Z6757,Z1823,Z1823⟩,⟨(R u121 Z2953 121),(R Z7763 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4864 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,Z5602,Z1202,Z1202⟩,⟨Z2035,Z6962,Z2035,Z2035⟩,Z3413⟩,⟨⟨(R u80 Z577 80),Z5042,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1391,(R (R Z5748 u60 60) u117 117),Z1391,Z1391⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7243,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4488 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5352 u100 100),Z864,Z864⟩,⟨(R u1 Z1668 1),Z6374,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7645 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z290,(R Z4777 u112 112),Z290,Z290⟩,⟨(R Z1073 u117 117),(R Z5491 u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u109 Z1908 109),(R Z6841 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 Z3102 116),Z7808,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z453,(R Z4901 u60 60),Z453,Z453⟩,⟨(R u84 Z1226 84),(R Z5643 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2079 u100 100),Z7001,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3495⟩,⟨⟨(R Z621 u45 45),Z5208,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1434 84),(R Z5786 u60 60),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7275,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4562 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z5379,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1726,Z6514,Z1726,Z1726⟩,⟨(R u63 Z2839 63),Z7698,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4807,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,(R (R Z5525 u100 100) u112 112),Z1118,Z1118⟩,⟨Z1960,Z6866,Z1960,Z1960⟩,(R u126 Z3301 126)⟩,⟨⟨Z481,(R Z4954 u100 100),Z481,Z481⟩,⟨(R u121 Z1279 121),(R (R Z5668 u100 100) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7045,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3633⟩,⟨⟨(R u80 Z679 80),(R (R Z5251 u100 100) u112 112),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1485,(R Z5860 u60 60),Z1485,Z1485⟩,⟨(R u121 Z2541 121),(R Z7358 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4668 u60 60) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R Z5415 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1762 u100 100),Z6698,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2914,(R Z7741 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z337 7),(R Z4839 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R Z5568 u112 112) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z6896,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3355⟩,⟨⟨Z522,(R (R Z4998 u100 100) u117 117),Z522,Z522⟩,⟨(R Z1340 u94 94),(R (R (R Z5703 u60 60) u100 100) u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u43 Z2200 43),Z7157,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3691⟩,⟨⟨(R u71 Z742 71),(R Z5275 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1568 63),Z6006,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2613,(R Z7524 u28 28),Z2613,Z2613⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4416 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5325 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z6142,Z1637,Z1637⟩,⟨(R u116 Z2694 116),(R Z7593 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4722 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5458,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1831,(R Z6769 u28 28),Z1831,Z1831⟩,⟨(R u121 Z2961 121),Z7771,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4884 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),Z5611,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2044,Z6975,Z2044,Z2044⟩,Z3420⟩,⟨⟨Z581,(R Z5047 u117 117),Z581,Z581⟩,⟨(R u84 Z1422 84),(R (R Z5770 u112 112) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),(R Z7250 u28 28),(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4498 u100 100) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),(R Z5358 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),Z6398,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2812 126),Z7652,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z294,(R Z4787 u100 100),Z294,Z294⟩,⟨Z1077,Z5496,Z1077,Z1077⟩,⟨Z1928,(R Z6845 u28 28),Z1928,Z1928⟩,⟨Z3116,Z7829,Z3116,Z3116⟩⟩,⟨⟨Z461,Z4927,Z461,Z461⟩,⟨(R u57 Z1239 57),(R (R Z5648 u60 60) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z7005,Z2083,Z2083⟩,Z3503⟩,⟨⟨(R u109 Z632 109),Z5217,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u84 Z1438 84),(R (R Z5841 u60 60) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2459,Z7313,Z2459,Z2459⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4574 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,(R (R Z5399 u112 112) u117 117),Z915,Z915⟩,⟨Z1737,(R Z6542 u28 28),Z1737,Z1737⟩,⟨(R (R Z2873 u117 117) u127 127),Z7705,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4813,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1126 u94 94),(R (R Z5530 u60 60) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1969,Z6880,Z1969,Z1969⟩,Z3317⟩,⟨⟨Z485,(R Z4964 u60 60),Z485,Z485⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z5688 u100 100) u112 112),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2164,(R Z7097 u28 28),Z2164,Z2164⟩,Z3641⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5255 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5869 u60 60) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2556 u117 117),Z7383,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4291⟩⟩,⟨⟨⟨Z156,Z4683,Z156,Z156⟩,⟨(R u84 Z998 84),Z5426,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u43 Z1767 43),Z6724,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u116 Z2921 116),(R Z7745 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4845 u100 100) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5575 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z6907 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3373⟩,⟨⟨(R Z543 u107 107),Z5007,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1372,(R Z5713 u117 117),Z1372,Z1372⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z7171,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3824⟩,⟨⟨(R u71 Z749 71),(R Z5295 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1581,Z6026,Z1581,Z1581⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z7531,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4455 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5336 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1642 80),(R Z6194 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7601,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z267,(R Z4739 u100 100),Z267,Z267⟩,⟨Z1044,Z5467,Z1044,Z1044⟩,⟨Z1871,(R Z6808 u28 28),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7778,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4889,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R Z5615 u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2052,Z6985,Z2052,Z2052⟩,Z3428⟩,⟨⟨(R u80 Z585 80),(R Z5054 u60 60),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1426,(R Z5775 u117 117),Z1426,Z1426⟩,⟨(R u109 Z2336 109),(R Z7256 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5363,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),Z6422,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2818 126),Z7659,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,Z4794,Z298,Z298⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5503 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6851,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126)⟩,⟨⟨Z470,Z4934,Z470,Z470⟩,⟨(R u57 Z1248 57),(R Z5657 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7017,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3519⟩,⟨⟨(R u109 Z644 109),(R Z5223 u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1447,(R (R Z5847 u112 112) u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2479 u16 16) u64 64) u176 176),Z7338,(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R (R Z2479 u16 16) u64 64) u176 176)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4584 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5404 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1746,Z6602,Z1746,Z1746⟩,⟨Z2878,Z7723,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R Z4824 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5544 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u110 110),Z6888,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3321⟩,⟨⟨Z489,Z4976,Z489,Z489⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5693 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2183 u110 110),(R Z7130 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),Z5263,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7502 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4303⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4688 u60 60),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),Z5437,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6741,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2928,(R Z7750 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z364 71),(R Z4852 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R (R Z5582 u60 60) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z6916,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3380⟩,⟨⟨Z548,Z5016,Z548,Z548⟩,⟨Z1379,(R Z5733 u112 112),Z1379,Z1379⟩,⟨(R u43 Z2246 43),Z7210,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3868⟩,⟨⟨(R u80 Z790 80),Z5300,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1591,Z6050,Z1591,Z1591⟩,⟨(R u116 Z2645 116),Z7538,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4400,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z805 80),(R Z5307 u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1604 u127 127),Z6082,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2652,(R Z7578 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z194,(R Z4703 u60 60),Z194,Z194⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5447 u100 100) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1819,Z6753,Z1819,Z1819⟩,⟨(R u121 Z2949 121),(R Z7759 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4861 u112 112),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1191,(R (R Z5594 u100 100) u117 117),Z1191,Z1191⟩,⟨(R u71 Z2022 71),(R Z6949 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨(R u80 Z573 80),(R (R Z5038 u112 112) u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1388,(R Z5741 u60 60),Z1388,Z1388⟩,⟨Z2255,Z7223,Z2255,Z2255⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4472 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5348 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6358,Z1659,Z1659⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7636,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z287,Z4768,Z287,Z287⟩,⟨Z1060,(R Z5488 u112 112),Z1060,Z1060⟩,⟨Z1898,Z6835,Z1898,Z1898⟩,⟨(R u121 Z3048 121),Z7793,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4895,Z440,Z440⟩,⟨Z1222,(R Z5639 u117 117),Z1222,Z1222⟩,⟨Z2072,(R Z6996 u28 28),Z2072,Z2072⟩,Z3447⟩,⟨⟨Z596,(R Z5204 u117 117),Z596,Z596⟩,⟨(R u84 Z1431 84),(R Z5781 u60 60),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7272,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4547 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z5376,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1718,(R Z6494 u28 28),Z1718,Z1718⟩,⟨(R u63 Z2830 63),(R Z7692 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4801 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,Z5515,Z1108,Z1108⟩,⟨Z1954,Z6859,Z1954,Z1954⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z478,(R Z4948 u117 117),Z478,Z478⟩,⟨(R u121 Z1274 121),(R (R Z5665 u100 100) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,Z7027,Z2136,Z2136⟩,Z3547⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5245 u60 60),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5855 u60 60),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),(R Z7355 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4662 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R Z5410 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1759 u100 100),Z6638,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2905 116),(R Z7737 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4835,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5549 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z6893,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3351⟩,⟨⟨Z499,(R Z4989 u60 60),Z499,Z499⟩,⟨(R Z1337 u94 94),(R Z5699 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u43 Z2194 43),Z7145,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3670⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5272,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u63 Z1563 63),Z5994,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2599 116),Z7518,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4412,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u80 Z809 80) u112 112),Z5317,(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6126,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,(R Z7590 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4714 u60 60) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5451 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,⟨(R u121 Z2955 121),(R Z7765 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4865,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z5605,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2036,Z6964,Z2036,Z2036⟩,Z3415⟩,⟨⟨(R u80 Z578 80),(R Z5043 u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1392,(R Z5750 u60 60),Z1392,Z1392⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),Z7244,(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4490 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z5353 u100 100),Z873,Z873⟩,⟨(R u1 Z1672 1),Z6382,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7647 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z291,Z4779,Z291,Z291⟩,⟨(R Z1074 u117 117),(R (R Z5492 u60 60) u112 112),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1920 u117 117),(R Z6842 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z3105 116),Z7823,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z456,Z4921,Z456,Z456⟩,⟨(R u84 Z1227 84),Z5644,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2080 u112 112),Z7002,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3498⟩,⟨⟨(R Z625 u45 45),Z5209,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u84 Z1435 84),(R Z5838 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2408 43),Z7283,(R u43 Z2408 43),(R u43 Z2408 43)⟩,(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4563 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5380 u60 60),Z908,Z908⟩,⟨Z1729,Z6518,Z1729,Z1729⟩,⟨(R u63 Z2840 63),Z7699,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4808,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5526 u100 100),Z1121,Z1121⟩,⟨Z1962,Z6870,Z1962,Z1962⟩,(R u126 Z3303 126)⟩,⟨⟨Z482,(R Z4959 u112 112),Z482,Z482⟩,⟨(R u121 Z1280 121),(R Z5669 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2160 u58 58) u170 170),Z7083,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3635⟩,⟨⟨(R u80 Z680 80),(R Z5252 u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1487,(R Z5863 u117 117),Z1487,Z1487⟩,⟨(R u121 Z2542 121),(R Z7361 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4674,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z5419 u100 100),Z958,Z958⟩,⟨Z1763,Z6713,Z1763,Z1763⟩,⟨(R u116 Z2916 116),(R Z7742 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4842 u100 100) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5569 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z6897,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357⟩,⟨⟨Z525,(R Z4999 u100 100),Z525,Z525⟩,⟨Z1341,(R (R Z5705 u60 60) u100 100),Z1341,Z1341⟩,⟨(R u43 Z2207 43),Z7158,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3696⟩,⟨⟨(R u71 Z745 71),(R Z5292 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1569 63),Z6010,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2629,(R Z7526 u28 28),Z2629,Z2629⟩,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4442 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5330,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1638 80),Z6150,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7594 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4723 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1017 84),Z5461,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z6772,Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z7772,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4885 u112 112) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z5612,Z1210,Z1210⟩,⟨Z2045,Z6978,Z2045,Z2045⟩,Z3422⟩,⟨⟨Z582,Z5048,Z582,Z582⟩,⟨Z1423,(R Z5771 u112 112),Z1423,Z1423⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z7252 u28 28),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z4071⟩⟩,⟨⟨⟨Z35,(R (R Z4499 u100 100) u117 117),Z35,Z35⟩,⟨(R Z887 u20 20),(R (R Z5359 u100 100) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),Z6406,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),Z7654,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z295,Z4788,Z295,Z295⟩,⟨Z1079,(R Z5497 u60 60),Z1079,Z1079⟩,⟨Z1931,(R Z6847 u28 28),Z1931,Z1931⟩,⟨(R u116 Z3117 116),Z7831,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z462,Z4931,Z462,Z462⟩,⟨(R u57 Z1242 57),(R Z5650 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7008,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3505⟩,⟨⟨(R u109 Z635 109),Z5219,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1439,(R (R Z5843 u112 112) u117 117),Z1439,Z1439⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7322 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5400 u112 112),Z917,Z917⟩,⟨Z1738,(R Z6550 u28 28),Z1738,Z1738⟩,⟨(R (R Z2875 u117 117) u127 127),Z7708,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4814 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1127 u94 94),Z5532,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1971 u110 110),Z6884,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3318⟩,⟨⟨Z486,(R Z4972 u112 112),Z486,Z486⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2166,Z7107,Z2166,Z2166⟩,Z3642⟩,⟨⟨Z705,(R (R Z5256 u60 60) u100 100),Z705,Z705⟩,⟨(R (R Z1497 u94 94) u125 125),Z5954,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,Z7396,Z2560,Z2560⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨Z159,(R Z4685 u60 60),Z159,Z159⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5429 u60 60),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u43 Z1773 43),Z6727,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 Z2922 116),(R Z7747 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4846 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5577 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),Z6910,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3375⟩,⟨⟨(R Z544 u107 107),(R Z5008 u117 117),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1373,Z5714,Z1373,Z1373⟩,⟨Z2242,Z7181,Z2242,Z2242⟩,Z3825⟩,⟨⟨(R u71 Z751 71),(R (R Z5296 u60 60) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1582,Z6030,Z1582,Z1582⟩,⟨(R u116 Z2640 116),Z7532,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4459,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R Z5338 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1649 80),Z6202,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2703 116),Z7608,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z268,(R Z4744 u112 112),Z268,Z268⟩,⟨Z1046,Z5468,Z1046,Z1046⟩,⟨(R Z1893 u45 45),Z6811,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7781,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4890 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R Z5632 u112 112),Z1217,Z1217⟩,⟨Z2053,Z6988,Z2053,Z2053⟩,Z3441⟩,⟨⟨Z587,(R Z5196 u100 100),Z587,Z587⟩,⟨Z1427,Z5776,Z1427,Z1427⟩,⟨(R u109 Z2339 109),Z7258,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z5367,Z897,Z897⟩,⟨(R u65 Z1703 65),Z6430,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2821 u117 117),Z7663,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4796,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5504 u60 60) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6852,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3204 126)⟩,⟨⟨Z472,(R Z4935 u60 60),Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5658 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z7018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3521⟩,⟨⟨Z646,Z5229,Z646,Z646⟩,⟨Z1461,(R (R (R Z5848 u60 60) u112 112) u117 117),Z1461,Z1461⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z7339,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4650 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),Z5405,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,Z6610,Z1755,Z1755⟩,⟨Z2888,Z7729,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),(R Z4826 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5545,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),Z6889,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3323⟩,⟨⟨Z490,(R Z4977 u60 60),Z490,Z490⟩,⟨Z1317,(R (R Z5694 u100 100) u117 117),Z1317,Z1317⟩,⟨(R Z2185 u110 110),(R Z7132 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R Z5264 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,Z5978,Z1554,Z1554⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7505,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4306 u60 60)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4695 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5438,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1814 u100 100),Z6743,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4853,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1172 71),(R Z5584 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z6920,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382⟩,⟨⟨Z550,(R Z5017 u117 117),Z550,Z550⟩,⟨Z1381,(R (R Z5734 u112 112) u117 117),Z1381,Z1381⟩,⟨(R u43 Z2247 43),Z7211,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3915⟩,⟨⟨(R u80 Z795 80),(R Z5301 u60 60),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1600,Z6058,Z1600,Z1600⟩,⟨(R u116 Z2646 116),Z7547,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4376 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4407 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u80 Z806 80) u112 112),(R (R Z5308 u60 60) u117 117),(R (R u80 Z806 80) u112 112),(R (R u80 Z806 80) u112 112)⟩,⟨(R Z1605 u127 127),Z6086,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2655,Z7581,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4704 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5448 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1820,(R Z6754 u28 28),Z1820,Z1820⟩,⟨(R u121 Z2951 121),(R Z7760 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4862,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,(R (R Z5596 u60 60) u100 100),Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6955,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨Z574,(R Z5039 u112 112),Z574,Z574⟩,⟨Z1389,(R Z5743 u117 117),Z1389,Z1389⟩,⟨Z2257,(R Z7228 u28 28),Z2257,Z2257⟩,(R Z4042 u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4474 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z5349,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R Z6362 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z7639,Z2735,Z2735⟩⟩,⟨⟨Z288,(R Z4772 u100 100),Z288,Z288⟩,⟨Z1070,(R Z5489 u112 112),Z1070,Z1070⟩,⟨(R u109 Z1899 109),(R Z6839 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u121 Z3059 121),Z7798,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,(R Z4896 u60 60),Z446,Z446⟩,⟨Z1223,Z5640,Z1223,Z1223⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z6997 u28 28),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3489⟩,⟨⟨Z599,Z5205,Z599,Z599⟩,⟨Z1432,(R Z5783 u117 117),Z1432,Z1432⟩,⟨(R (R u109 Z2347 109) u125 125),Z7273,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z4110⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4548 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),Z5377,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1723,Z6502,Z1723,Z1723⟩,⟨Z2832,(R Z7693 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z317 7),Z4803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,Z5516,Z1112,Z1112⟩,⟨Z1956,Z6864,Z1956,Z1956⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z479,Z4949,Z479,Z479⟩,⟨(R u121 Z1276 121),(R Z5666 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z7035,Z2151,Z2151⟩,Z3550⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5247 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5857 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R Z7356 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4663 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R Z5412 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1760 u100 100),Z6658,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2909 116),(R Z7738 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z334,(R Z4836 u60 60),Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5566 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z6894,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3352⟩,⟨⟨(R u43 Z503 43),(R Z4992 u100 100),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1338,(R (R Z5700 u60 60) u100 100),Z1338,Z1338⟩,⟨(R u43 Z2196 43),Z7153,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3689⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5273 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1564,Z5998,Z1564,Z1564⟩,⟨(R u116 Z2602 116),(R Z7522 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4413 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u80 Z810 80) u112 112),Z5321,(R (R u80 Z810 80) u112 112),(R (R u80 Z810 80) u112 112)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6134,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2665,(R Z7591 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4715 u60 60) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5452 u60 60) u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1827,Z6760,Z1827,Z1827⟩,⟨(R u121 Z2956 121),(R Z7767 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4866 u60 60),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1205 u20 20),(R Z5606 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2041,Z6968,Z2041,Z2041⟩,Z3417⟩,⟨⟨(R u80 Z579 80),Z5044,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1393,(R Z5768 u112 112),Z1393,Z1393⟩,⟨(R (R Z2291 u107 107) u112 112),(R Z7248 u28 28),(R (R Z2291 u107 107) u112 112),(R (R Z2291 u107 107) u112 112)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4492 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R Z5356 u100 100) u112 112),Z882,Z882⟩,⟨(R u65 Z1689 65),Z6386,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7648 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z292,Z4781,Z292,Z292⟩,⟨(R Z1075 u117 117),Z5494,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1924,(R Z6843 u28 28),Z1924,Z1924⟩,⟨(R u116 Z3114 116),Z7826,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z457,(R Z4925 u100 100),Z457,Z457⟩,⟨Z1232,(R Z5645 u60 60),Z1232,Z1232⟩,⟨(R (R Z2081 u100 100) u112 112),Z7003,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3500⟩,⟨⟨(R u109 Z629 109),(R Z5210 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1436,(R (R Z5839 u112 112) u117 117),Z1436,Z1436⟩,⟨(R u63 Z2411 63),Z7289,(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R Z5397 u112 112),Z909,Z909⟩,⟨Z1734,Z6530,Z1734,Z1734⟩,⟨Z2848,Z7700,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z4810,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),(R (R Z5528 u100 100) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1963,Z6874,Z1963,Z1963⟩,(R u126 Z3305 126)⟩,⟨⟨Z483,Z4961,Z483,Z483⟩,⟨Z1282,(R (R Z5670 u60 60) u100 100),Z1282,Z1282⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7084,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3637⟩,⟨⟨Z683,(R Z5253 u100 100),Z683,Z683⟩,⟨Z1490,(R (R Z5864 u60 60) u117 117),Z1490,Z1490⟩,⟨(R u121 Z2547 121),Z7365,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4675,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z5421,Z969,Z969⟩,⟨(R Z1764 u100 100),Z6714,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2917 116),(R Z7743 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4843 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R (R Z5570 u60 60) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z6898,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3359⟩,⟨⟨Z540,(R (R Z5000 u60 60) u100 100),Z540,Z540⟩,⟨Z1358,(R Z5710 u112 112),Z1358,Z1358⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z7163,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R Z5293 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1572 63),Z6014,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2632,(R Z7527 u28 28),Z2632,Z2632⟩,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4443 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5333 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,Z6158,Z1639,Z1639⟩,⟨(R u116 Z2697 116),(R Z7596 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,(R Z4724 u60 60),Z247,Z247⟩,⟨Z1023,(R Z5462 u60 60),Z1023,Z1023⟩,⟨Z1836,(R Z6796 u28 28),Z1836,Z1836⟩,⟨(R u121 Z2963 121),Z7775,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4886 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R Z5613 u117 117),Z1212,Z1212⟩,⟨Z2047,Z6979,Z2047,Z2047⟩,Z3425⟩,⟨⟨(R u80 Z583 80),(R Z5049 u60 60),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1424,(R (R Z5772 u60 60) u112 112),Z1424,Z1424⟩,⟨(R u109 Z2332 109),(R Z7253 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4502 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R Z5360 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z6410 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),Z7655,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z296,Z4789,Z296,Z296⟩,⟨Z1082,(R Z5499 u117 117),Z1082,Z1082⟩,⟨Z1937,Z6848,Z1937,Z1937⟩,⟨Z3120,Z7836,Z3120,Z3120⟩⟩,⟨⟨Z464,Z4932,Z464,Z464⟩,⟨(R u57 Z1244 57),(R Z5653 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7012,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3506⟩,⟨⟨(R u109 Z638 109),(R Z5220 u60 60),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u84 Z1440 84),(R Z5844 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z7329,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4582 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,(R (R Z5401 u60 60) u112 112),Z932,Z932⟩,⟨Z1743,(R Z6554 u28 28),Z1743,Z1743⟩,⟨(R Z2876 u127 127),Z7713,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4821,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1128 u94 94),Z5536,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1972 u110 110),Z6885,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3319⟩,⟨⟨Z487,Z4973,Z487,Z487⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5690 u100 100) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2171,(R Z7128 u28 28),Z2171,Z2171⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z5258,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5958,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7491 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4686 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5431 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u43 Z1779 43),(R Z6738 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u116 Z2923 116),(R Z7748 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4847 u60 60) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1167 71),(R Z5579 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z6912,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3376⟩,⟨⟨(R Z545 u107 107),(R Z5010 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1375,(R Z5715 u60 60),Z1375,Z1375⟩,⟨(R u43 Z2243 43),(R Z7205 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3854⟩,⟨⟨(R u80 Z785 80),Z5298,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1584,Z6034,Z1584,Z1584⟩,⟨(R u116 Z2642 116),Z7534,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4364 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4461 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5340 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1651 80),Z6214,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7613,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z269,Z4746,Z269,Z269⟩,⟨Z1050,(R Z5469 u117 117),Z1050,Z1050⟩,⟨Z1894,Z6814,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7783,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4891,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R (R Z5634 u112 112) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2054,(R Z6993 u28 28),Z2054,Z2054⟩,Z3443⟩,⟨⟨Z588,Z5197,Z588,Z588⟩,⟨(R u84 Z1428 84),(R Z5777 u60 60),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7265,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4539 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,(R Z5369 u117 117),Z899,Z899⟩,⟨(R u65 Z1704 65),Z6434,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,Z7678,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R Z4797 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5506 u60 60),Z1103,Z1103⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6855,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z473,(R Z4940 u100 100),Z473,Z473⟩,⟨(R u121 Z1268 121),(R (R Z5659 u100 100) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z7019,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3524⟩,⟨⟨Z652,(R Z5233 u60 60),Z652,Z652⟩,⟨Z1464,(R (R Z5850 u60 60) u112 112),Z1464,Z1464⟩,⟨Z2507,Z7340,Z2507,Z2507⟩,(R Z4247 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z4654 u112 112),Z88,Z88⟩,⟨(R Z941 u20 20),(R Z5406 u60 60),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1756,Z6614,Z1756,Z1756⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7733 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4831 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z5546,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z6890,Z1977,Z1977⟩,Z3324⟩,⟨⟨Z491,(R Z4984 u112 112),Z491,Z491⟩,⟨Z1322,(R Z5695 u100 100),Z1322,Z1322⟩,⟨Z2186,(R Z7133 u28 28),Z2186,Z2186⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5266 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1557 63),Z5982,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u116 Z2589 116),Z7508,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4307 u60 60)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4698,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5441 u60 60),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6744,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2946 57),(R Z7753 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4854,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5587 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),Z6923,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨Z555,Z5018,Z555,Z555⟩,⟨Z1384,(R (R Z5736 u60 60) u112 112),Z1384,Z1384⟩,⟨(R u43 Z2249 43),(R Z7217 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u80 Z796 80),(R Z5303 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1601 u127 127),Z6066,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u116 Z2647 116),Z7548,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4379⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31222 ok31222)
