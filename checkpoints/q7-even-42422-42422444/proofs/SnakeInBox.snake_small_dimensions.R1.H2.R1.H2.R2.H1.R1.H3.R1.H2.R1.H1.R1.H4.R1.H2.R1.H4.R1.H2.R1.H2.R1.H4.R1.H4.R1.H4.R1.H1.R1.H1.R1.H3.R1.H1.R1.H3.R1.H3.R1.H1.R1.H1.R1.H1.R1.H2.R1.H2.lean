import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 7822257255745224917044) (lf 11611185285) (lf 11611185285)) (node (lf 13893181639) (lf 1130485978969063432) (lf 13893181639) (lf 13893181639)) (node (lf 16175177963) (lf 855758701360300040) (lf 16175177963) (lf 16175177963))) (node (node (lf 614411) (lf 1008916274136809479) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8486421108292781178934) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1103503964563554326) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 792716003695263766) (lf 1859763) (lf 1859763))) (node (node (lf 14295441555) (lf 102264782405656) (lf 14295441555) (lf 14295441555)) (node (lf 34638307581975) (lf 9150611986836148224064) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1103490771497566246) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 882795692824231972) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 138002265997386) (lf 15772442787) (lf 15772442787)) (node (lf 3506491) (lf 891820484265033796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 109963242962996) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1103490769484300296) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897071) (lf 6124994649384040972300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828891648401540) (lf 14630838362) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1130525562596212762) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 855768595756744730) (lf 2040055) (lf 2040055))) (node (node (lf 954862087519273106) (lf 9150503878454858579992) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9076653868811560468630) (lf 8634031099575349706824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1130512369932877872) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 882796792335859750) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 9150638988642703196188) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 8634085152666482901082) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 675614713043927048) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1105931) (lf 13221568645) (lf 13221568645)) (node (lf 12416589961) (lf 8486484157588052852788) (lf 12416589961) (lf 12416589961)) (node (lf 120410416455883) (lf 1103472078054785036) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 828753600296828940) (lf 1974385) (lf 1974385))) (node (node (lf 1433759) (lf 1117024658043895920) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 112162668904506) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 16442392608) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 1071947978161569824) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 9150639012831959007304) (lf 16711688377) (lf 16711688377)) (node (lf 15101321423) (lf 16443179088) (lf 15101321423) (lf 15101321423)) (node (lf 3326241) (lf 96762929479728) (lf 3326241) (lf 3326241))) (node (node (lf 87046200935750735069642768) (lf 105564659515436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 126458870415456) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175128805) (lf 738665108095631368) (lf 16175128805) (lf 16175128805)) (lf 3391829))) (node (node (node (lf 1122313) (lf 900818890580885556) (lf 1122313) (lf 1122313)) (node (lf 128655344124076) (lf 9150666023434607001652) (lf 128655344124076) (lf 128655344124076)) (node (lf 44535388872717) (lf 1130488178931875862) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 909804096448970764) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 9150359763266782461976) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 9150485886046581620800) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 1130514568150859812) (lf 14967005383) (lf 14967005383)) (node (lf 3187075) (lf 891820483057057824) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 98966515908636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 125358016593996) (lf 35738356244527) (lf 35738356244527)) (node (lf 17181712606) (lf 1130525565012131902) (lf 17181712606) (lf 17181712606)) (node (lf 3211569) (lf 130854232637520) (lf 3211569) (lf 3211569))) (node (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 128658296356966) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040049) (lf 747672310840082440) (lf 2040049) (lf 2040049)) (lf 3277151)))) (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 8412580087702768582708) (lf 15369281669) (lf 15369281669)) (node (lf 15503777987) (lf 137997836353544) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 7305793433487435923464) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000833945388945089052676) (lf 1117002667811340360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 137999044313114) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 101165136740374) (lf 991349) (lf 991349))) (node (node (lf 10537345157) (lf 8633941001194523066392) (lf 10537345157) (lf 10537345157)) (node (lf 101717107957911) (lf 126456722931776) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 134701315129382) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 855785095410728998) (lf 3293453) (lf 3293453))) (node (node (lf 156132798865420) (lf 116558702215196) (lf 156132798865420) (lf 156132798865420)) (node (lf 175926222913568) (lf 8855464092651374805076) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245797105700) (lf 138003608223824) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3375425) (lf 108857557385286) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 8855355988668131672116) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 137997836746760) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143398363182) (lf 8781325796003048243212) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 385035) (lf 15033491552) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 9150666024534118629430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843418185) (lf 137999849668640) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023607) (lf 828753601236353050) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 8486457120597125791768) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 9150566955237920948296) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868874) (lf 134701986283568) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195163) (lf 1071947978161913894) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 7822230229749414133804) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 7305586267904576503816) (lf 15504007335) (lf 15504007335)) (lf 3195211))) (node (node (node (lf 1351813) (lf 10201653272) (lf 1351813) (lf 1351813)) (node (lf 828759099600830600) (lf 8486511179185817124916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129207314784459) (lf 1103478675124649996) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723467824) (lf 855785093665898508) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187857) (lf 16644104312) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 116560715481146) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728707) (lf 134706147213344) (lf 1728707) (lf 1728707)) (node (lf 2105589) (lf 107764488110112) (lf 2105589) (lf 2105589))) (node (node (lf 1261056276323049494) (lf 126454038577176) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 134705074077790) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 104465953325118) (lf 3309861) (lf 3309861))) (node (node (lf 87046201075363972785569808) (lf 9150485875051465343020) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 112713432342723) (lf 131956428636256) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175128777) (lf 882780298318970888) (lf 16175128777) (lf 16175128777)) (lf 3539285))) (node (node (node (lf 9740205143286557491204) (lf 864791188308672523) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 8043618185729653817398) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920055308) (lf 1130493676490096662) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023669) (lf 828747003898052630) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 8043591147639215128600) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 8633995066380284166208) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966907031) (lf 1103503965503078436) (lf 14966907031) (lf 14966907031)) (node (lf 3350935) (lf 111056043720736) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405495) (lf 8855491109851092566092) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 138001863344196) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 882809986475393086) (lf 3326257) (lf 3326257))) (node (node (lf 10773132750418740527108) (lf 9150638997438796218412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 131957099724906) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1130494775062216712) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 891787498916200456) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 13691314252) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 1130500273828397082) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 855766397941694486) (lf 2040053) (lf 2040053))) (node (node (lf 14295441541) (lf 7822320290746845429784) (lf 14295441541) (lf 14295441541)) (node (lf 105015642841239) (lf 131954281152576) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987383320) (lf 1103503965637296166) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244303) (lf 101166210482214) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 9150593952646429409308) (lf 2214846491) (lf 2214846491)) (node (lf 141300197695665) (lf 9150621005030519259220) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 138003608223832) (lf 125909316706469) (lf 125909316706469)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1130525561388253192) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 747674506507845644) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 15301640203) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 8633941019886220738618) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 16845832224) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583256) (lf 891797393983979546) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632915856606773254) (lf 8412697165899917639704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 123158724870216) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 134702926594110) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 101166881636400) (lf 3375389) (lf 3375389))) (node (node (lf 999903581552459926) (lf 98967589650476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235342531) (lf 136354072559706) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 693629111553441800) (lf 16577781959) (lf 16577781959)) (lf 3490125))) (node (node (node (lf 73735) (lf 10469212171) (lf 73735) (lf 73735)) (node (lf 12550774947) (lf 8486529193584326639668) (lf 12550774947) (lf 12550774947)) (node (lf 981897982156300482) (lf 1130512367516958732) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17248952497) (lf 7231979437793722482700) (lf 17248952497) (lf 17248952497))) (node (node (lf 5435957261) (lf 8412417942723020161048) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 123157785346106) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (node (lf 17249018097) (lf 12348751904) (lf 17249018097) (lf 17249018097))) (node (node (lf 101165338640520) (lf 9150666008041444212760) (lf 101165338640520) (lf 101165338640520)) (node (lf 172627285393434) (lf 116561923440716) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332689952801) (lf 1130511271360757822) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 107764488208452) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 8634031084182186917932) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 9150621013826612281444) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892553) (lf 6125057697579801018376) (lf 1892553) (lf 1892553)) (lf 3342681))) (node (node (node (lf 13490004101) (lf 12214255627) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510409228) (lf 9150449851752004452406) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 1130500273559961622) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 891795194289324054) (lf 2056439) (lf 2056439))) (node (node (lf 1728659) (lf 7084369463003828371480) (lf 1728659) (lf 1728659)) (node (lf 169332575739940) (lf 116561118134336) (lf 169332575739940) (lf 169332575739940)) (node (lf 122059885166742) (lf 1103478676869480486) (lf 122059885166742) (lf 122059885166742)) (node (lf 3514795) (lf 130849266401312) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 102265050841116) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372703) (lf 131955086458956) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504023779) (lf 134703462613062) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 8781541996272953114686) (lf 3473717) (lf 3473717))) (node (node (lf 10773348927599370608644) (lf 136350985551916) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 56630151028807) (lf 137999850315814) (lf 56630151028807) (lf 56630151028807)) (node (lf 199018987479114) (lf 882806691161735176) (lf 199018987479114) (lf 199018987479114)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 8265042163909842763828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 138001058430984) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929895) (lf 1071931485487497224) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 1053958870097805396) (lf 112711552835717) (lf 112711552835717)) (node (lf 1958063) (lf 123157516910646) (lf 1958063) (lf 1958063)) (node (lf 14966972615) (lf 1130512368456482842) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 82469278318614) (lf 2023543) (lf 2023543))) (node (node (lf 14295670941) (lf 9150485864056349065240) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361651925158) (lf 8855355999663247949896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 134702523875376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7231979452087373643814) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 140750441922736) (lf 128657088397396) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 7453115184498247565320) (lf 1892455) (lf 1892455)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 9150539922645040398388) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 1130488178260787212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 909804095509102604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695889) (lf 1080992560946429963) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 8633977048683239768122) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 134703730999328) (lf 1728595) (lf 1728595)) (node (lf 17249018041) (lf 90165859352608) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 8486511163792654336024) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184565) (lf 8634112164368642523208) (lf 136902151184565) (lf 136902151184565)) (node (lf 1576312102422429726) (lf 138001998348358) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178785) (lf 882802289357127728) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 100067101294636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 9150612004428334268512) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7305604282303086018568) (lf 135805726941383) (lf 135805726941383)) (lf 3260753))) (node (node (node (lf 1122439) (lf 1080958476085461003) (lf 1122439) (lf 1122439)) (node (lf 15772115119) (lf 125356405981236) (lf 15772115119) (lf 15772115119)) (node (lf 1053962173398212802) (lf 137998105182220) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 958547) (lf 882782498684698636) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 7379472332187444281368) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 128655343566906) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650685304900) (lf 1103486373316771876) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248952513) (lf 104458973855776) (lf 17248952513) (lf 17248952513))) (node (node (lf 50029859659795) (lf 94568469331996) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550824091) (lf 9150593979034708475980) (lf 12550824091) (lf 12550824091)) (node (lf 1585320401054597152) (lf 104461457031230) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457325) (lf 111063023091786) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 119858310889516) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 9150666049822886068324) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711983305) (lf 828753600028393480) (lf 16711983305) (lf 16711983305)) (lf 3490139))) (node (node (node (lf 13490135177) (lf 981890277923356679) (lf 13490135177) (lf 13490135177)) (node (lf 11611185293) (lf 8265042165009354391606) (lf 11611185293) (lf 11611185293)) (node (lf 1062962225558880396) (lf 1130514567211335702) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 738672808166719510) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 8412535036313332006936) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 8634085138372831739968) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568218308758) (lf 1103486373450989606) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 7231979450987862016036) (lf 3227913) (lf 3227913))) (node (node (lf 981886983952629915) (lf 105563585773596) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864796144299327646) (lf 8412724220483030745172) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772475619) (lf 1130525565549002822) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 1071961172301447230) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499043) (lf 8043600170231632674868) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736546106338197510) (lf 138003608412254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 101164197281800) (lf 16040943843) (lf 16040943843)) (lf 3424615))))) (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 8412553066105004310580) (lf 15369347237) (lf 15369347237)) (node (lf 127007486189767) (lf 1103466580228128776) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726117) (lf 855758701897170952) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155085) (lf 1008916274136809483) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 9150503894947532996662) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1130525562327777302) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 855785094336987158) (lf 1728691) (lf 1728691))) (node (node (lf 12147990675) (lf 7822284261949826400280) (lf 12147990675) (lf 12147990675)) (node (lf 65425170161703) (lf 125357211287616) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972287513) (lf 1130512369261789222) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 891802892078989348) (lf 3195149) (lf 3195149))) (node (node (lf 156132798865434) (lf 8265096193911231774748) (lf 156132798865434) (lf 156132798865434)) (node (lf 35738356162593) (lf 123159530176596) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 1130525565817438282) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522875) (lf 909834882774548548) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 8043699249423435006004) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 1103492968507588616) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833871) (lf 7010438364923710062604) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918828892453707908) (lf 14630469643) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622125) (lf 126456051843126) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 1130534358689366042) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 909811792090497050) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087250788484) (lf 112160387203096) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106115288719541) (lf 8855392028460266979400) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066907) (lf 1130514568956166192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 891803991053746214) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 128653330300956) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 9150593986731289870426) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 6051207670890045292552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342663))) (node (node (node (lf 1155205) (lf 864774695634010119) (lf 1155205) (lf 1155205)) (node (lf 1515697) (lf 8634058110177997701172) (lf 1515697) (lf 1515697)) (node (lf 129206509478091) (lf 1130493675819008012) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856716849) (lf 7453232280287582666764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 8265096210403906191418) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 16845045792) (lf 14295916739) (lf 14295916739)) (node (lf 3113076) (lf 96762392346656) (lf 3113076) (lf 3113076))) (node (node (lf 48930482233367) (lf 9150611964845915668504) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184537) (lf 128656283091016) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321375) (lf 16845832272) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 1071953475720118320) (lf 3178789) (lf 3178789))) (node (node (lf 87046201075363972919820312) (lf 7822320301741961707564) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55531042054213) (lf 9150639026026098540640) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999717) (lf 747672307484590088) (lf 16711999717) (lf 16711999717)) (lf 3424597))) (node (node (node (lf 9739988966106397196292) (lf 954862086109429812) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128655344107682) (lf 131953475846196) (lf 128655344107682) (lf 128655344107682)) (node (lf 1495239061920104516) (lf 134700240994326) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811059) (lf 8781559983183671934988) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 94568200896536) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 134701180911652) (lf 14967005335) (lf 14967005335)) (node (lf 3195139) (lf 107757508788256) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 8043600157037493141532) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211759) (lf 8634112166567665778764) (lf 35738356211759) (lf 35738356211759)) (node (lf 2097377) (lf 1130534361105285182) (lf 2097377) (lf 2097377)) (node (lf 3244337) (lf 130854232637528) (lf 3244337) (lf 3244337))) (node (node (lf 1859747) (lf 125355869110316) (lf 1859747) (lf 1859747)) (node (lf 8412670172896167502018) (lf 9150666050922397696102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974473) (lf 8191102041038283653128) (lf 1974473) (lf 1974473)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3342703) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 8486367063997741006900) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 1103472077786349576) (lf 15503843527) (lf 15503843527)) (node (lf 16175177933) (lf 882780299124572168) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000834017446539126980612) (lf 13422878792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1130493676758532122) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 101165136805910) (lf 958565) (lf 958565))) (node (node (lf 12147990681) (lf 8855301930079440338968) (lf 12147990681) (lf 12147990681)) (node (lf 105015777091751) (lf 9150639008433912496192) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 137999850012710) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 882806693175001126) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 119857237147676) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604253569890156580) (lf 130849736343632) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408193) (lf 1071965570347958342) (lf 3408193) (lf 3408193)))) (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532105) (lf 9150503893848021368884) (lf 11208532105) (lf 11208532105)) (node (lf 13490512009) (lf 134699301928968) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090855) (lf 828747003226963980) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647179) (lf 15033171979) (lf 647179) (lf 647179)) (node (lf 11216124826914795126800) (lf 131953610063926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192781) (lf 134701985955872) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 101165405175834) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 8855392002071987912728) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 119860189937736) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868826) (lf 138000521166896) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244315) (lf 1071947978161979430) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 8043591158634331406380) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 9150639022727563657306) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 675614716265152520) (lf 16577847527) (lf 16577847527)) (lf 3244363))) (node (node (node (lf 1613957) (lf 1008892087498440732) (lf 1613957) (lf 1613957)) (node (lf 11745468579) (lf 8634085131775761973300) (lf 11745468579) (lf 11745468579)) (node (lf 129206509461699) (lf 1130500272888872972) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194349) (lf 909828289194442764) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957193) (lf 16643981323) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8634058113476532584506) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 138004682096672) (lf 1728659) (lf 1728659)) (node (lf 2105581) (lf 108863999754272) (lf 2105581) (lf 2105581))) (node (node (lf 10268893321) (lf 8855491081263790243864) (lf 10268893321) (lf 10268893321)) (node (lf 34638576115739) (lf 8634031101774372962380) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843297) (lf 138003608961118) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 104465953390654) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 109962706092076) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 136354475212896) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974503) (lf 891787497707929608) (lf 1974503) (lf 1974503)) (lf 3178841))) (node (node (node (lf 9740205143287027277830) (lf 900819990092513334) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 164929965760548) (lf 8633913996089433210934) (lf 164929965760548) (lf 164929965760548)) (node (lf 130305886871749) (lf 1103473178237517846) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007267) (lf 7010456384819777716246) (lf 2007267) (lf 2007267))) (node (node (lf 1237139) (lf 8412526029114077249560) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 9150503900445091135552) (lf 1482805) (lf 1482805)) (node (lf 16577716375) (lf 1130525563267301412) (lf 16577716375) (lf 16577716375)) (node (lf 3416479) (lf 1071967769371164704) (lf 3416479) (lf 3416479))) (node (node (lf 120409073885339) (lf 8264979100320919928860) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 9150639015030982262860) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806339) (lf 1130525565414785092) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 8781532989073698357310) (lf 3375413) (lf 3375413))) (node (node (lf 10773348927599370608674) (lf 128654404042796) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 136355146301546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801099) (lf 792708306576998408) (lf 61030076801099) (lf 61030076801099)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1103478674856214536) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 909801897425715208) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 13690830859) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 138001058578458) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 855766398478565398) (lf 2007269) (lf 2007269))) (node (node (lf 14295670937) (lf 8265042148516679974936) (lf 14295670937) (lf 14295670937)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 101166210547750) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 123155772080156) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 126458065109076) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 138004682096728) (lf 15906676933) (lf 15906676933)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 1450151) (lf 8412670159695316156468) (lf 1450151) (lf 1450151)) (node (lf 50032947060803) (lf 1103512759717183496) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994799) (lf 101164465258508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 1117019160485757030) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 9150449853951027707962) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901283135817486237712) (lf 138001460477984) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307144792) (lf 891797394520850458) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10268893331) (lf 8634058094784834912280) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 8634103157169387765832) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 138001461477438) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 7231979457584931782704) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293663) (lf 7822239236948668891180) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 8486529217773582450784) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 6051225685288554807304) (lf 15503777959) (lf 15503777959)) (lf 3178833))) (node (node (node (lf 188423) (lf 918828887084204043) (lf 188423) (lf 188423)) (node (lf 15772000419) (lf 8634103146174271488052) (lf 15772000419) (lf 15772000419)) (node (lf 1053955576194228418) (lf 909804098395127820) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1153054011731837104) (lf 7453340366678639755276) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731785) (lf 8633778871607937433624) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 9150611983537613340730) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369477) (lf 1130500274499485732) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249018081) (lf 130854232637472) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (node (lf 12819325107) (lf 119860458373196) (lf 12819325107) (lf 12819325107)) (node (lf 53332287299617) (lf 891817187676307518) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 107764488273988) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 9150539918246993887276) (lf 6644097059) (lf 6644097059)) (node (lf 117111747322053) (lf 126459138850916) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081637) (lf 7010501413119470108680) (lf 16712081637) (lf 16712081637)) (lf 3359067))) (node (node (node (lf 10268844169) (lf 864793387331960843) (lf 10268844169) (lf 10268844169)) (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (node (lf 129756131049668) (lf 138001058545686) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023651) (lf 909809593067241494) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 7379517368183718068248) (lf 10403111059) (lf 10403111059)) (node (lf 12416622771) (lf 8265123235300205346880) (lf 12416622771) (lf 12416622771)) (node (lf 135254830104726) (lf 1130500274633703462) (lf 135254830104726) (lf 135254830104726)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 8412580074508629049372) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 136353133035596) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 138001997496390) (lf 15772459235) (lf 15772459235)) (node (lf 3522869) (lf 909831584239665214) (lf 3522869) (lf 3522869))) (node (node (lf 11611185315) (lf 7379517383576880857140) (lf 11611185315) (lf 11611185315)) (node (lf 12027628456416746422278) (lf 138000521404464) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 199018786078794) (lf 891813890416492552) (lf 199018786078794) (lf 199018786078794)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 8633977045384704884788) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166964745) (lf 1103486371437723656) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929871) (lf 1071931485487562760) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552966797) (lf 1053958868151468043) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8486529194683838267446) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1130514567479771162) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 1071939182068891670) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295670917) (lf 109961363914776) (lf 14295670917) (lf 14295670917)) (node (lf 9076653869361651925142) (lf 9150503904843137646664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 138001058758704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 855775194571587622) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 8634112140179386712092) (lf 4228112411) (lf 4228112411)) (node (lf 140750441873584) (lf 9150666041026793046100) (lf 140750441873584) (lf 140750441873584)) (node (lf 61029808365607) (lf 630578719991365640) (lf 61029808365607) (lf 61029808365607)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1450149) (lf 116560312827956) (lf 1450149) (lf 1450149)) (node (lf 99740291179273090748661770) (lf 76973665943564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913600174) (lf 76971182915596) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1302663) (lf 1117021359509012586) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 8855337977568157040698) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 138002265882656) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284664) (lf 101166210138144) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282224791) (lf 8634085116382599184408) (lf 12282224791) (lf 12282224791)) (node (lf 12416622745) (lf 9150620998433449492552) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 134703731900490) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 882802289893998640) (lf 3211553) (lf 3211553))) (node (node (lf 35736342700049) (lf 9150422824656682041388) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505150531) (lf 125359358771296) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 693629114774667272) (lf 131407143297191) (lf 131407143297191)) (lf 3293521))) (node (node (node (lf 1237127) (lf 11543085067) (lf 1237127) (lf 1237127)) (node (lf 15772115107) (lf 126455917625396) (lf 15772115107) (lf 15772115107)) (node (lf 1679437) (lf 134699570364428) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 7453376395475658784780) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 7822194189957278826520) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 9150666026733141884986) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650886656068) (lf 1130507971080994852) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 17248821441) (lf 104459510726688) (lf 17248821441) (lf 17248821441))) (node (node (lf 50031738740763) (lf 7822230220953321111580) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 123158993305676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17181712606) (lf 138001460625470) (lf 17181712606) (lf 17181712606)) (node (lf 3506477) (lf 111063023157322) (lf 3506477) (lf 3506477))) (node (node (lf 1368227) (lf 8634085127377715462188) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 131956697071716) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040037) (lf 7231871349203642138632) (lf 2040037) (lf 2040037)) (lf 3539291))) (node (node (node (lf 7379382255801213173892) (lf 1080969472745799744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218125) (lf 8633977046484216512566) (lf 15906218125) (lf 15906218125)) (node (lf 129756131000460) (lf 134700241387542) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056403) (lf 828753600967917590) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 9150404799263056248856) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1130507971215212582) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 855774094523088932) (lf 3260681) (lf 3260681))) (node (node (lf 981886983818403986) (lf 8633977032190565351452) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144299262110) (lf 8486511196778003169364) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 999903577189843006) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 8264961099116549947444) (lf 125905692565667) (lf 125905692565667)) (node (lf 113812943986883) (lf 1103458883646619656) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040943819) (lf 1071957875511640072) (lf 16040943819) (lf 16040943819)) (lf 3359083))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 8633913994989921583156) (lf 12148056197) (lf 12148056197)) (node (lf 15503794375) (lf 1130488177992351752) (lf 15503794375) (lf 15503794375)) (node (lf 15906726093) (lf 8191210127429340741640) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217805837) (lf 1026930675263766600) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1103512760656707606) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 891813891356016662) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295474323) (lf 8265006119719660945432) (lf 14295474323) (lf 14295474323)) (node (lf 65425170161687) (lf 8855473088855513284672) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865689) (lf 1103492970520854566) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 828759099599880230) (lf 3244301) (lf 3244301))) (node (node (lf 1279039888305635340) (lf 8412670146501176623132) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 8486529211176512684116) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 107758045757508) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 8265060178308352278580) (lf 15503646887) (lf 15503646887)) (node (lf 12101460473106039078920) (lf 1130514566271811592) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076833839) (lf 7305586270103599759372) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253969) (lf 1026943867054456843) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 8855491097756464660534) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 134701180551200) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023655) (lf 84667764310042) (lf 2023655) (lf 2023655))) (node (node (lf 954862087519223940) (lf 8265096191712208519192) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416639157) (lf 9150539933640156676168) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 134701986218032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 891803991590617126) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 9150666010240467468316) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 123159932829786) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 6493929528659879837704) (lf 16040911075) (lf 16040911075)) (lf 3424585))) (node (node (node (lf 11074117765) (lf 1053925884748972056) (lf 11074117765) (lf 11074117765)) (node (lf 1450121) (lf 9150566944242804670516) (lf 1450121) (lf 1450121)) (node (lf 120410282221763) (lf 1103473177566429196) (lf 120410282221763) (lf 120410282221763)) (node (lf 202317723713616) (lf 7453277316283856453644) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695919) (lf 16107044875) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 8634031091878768312378) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 134705073340448) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 96762929217568) (lf 2105595) (lf 2105595))) (node (node (lf 48929945346057) (lf 125354526933016) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622809) (lf 9150666034429723279432) (lf 16711622809) (lf 16711622809)) (node (lf 14967070927) (lf 12348989528) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 891817192172601406) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972919820304) (lf 8265042159511796252716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 128657893703776) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023753) (lf 101164196823048) (lf 15504023753) (lf 15504023753)) (lf 3473749))) (node (node (node (lf 79791760533807327459983364) (lf 1116991672695062580) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128655344124066) (lf 136351522422836) (lf 128655344124066) (lf 128655344124066)) (node (lf 1495239061920104460) (lf 137998775877654) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 679987) (lf 76971720179724) (lf 679987) (lf 679987))) (node (node (lf 96766755176584) (lf 7379508360984463310872) (lf 96766755176584) (lf 96766755176584)) (node (lf 12550824099) (lf 8412634137495366893632) (lf 12550824099) (lf 12550824099)) (node (lf 14161600663) (lf 137999715794980) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 108857020432416) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 8633895967397272535068) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 9150621000632472748108) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 134703328395332) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 7305793463174249873470) (lf 3260721) (lf 3260721))) (node (node (lf 1351717) (lf 8634112148975479734316) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 136354877866086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040009) (lf 7010555456314998652936) (lf 2040009) (lf 2040009)) (lf 3342687)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 8633941016587685855284) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 1130493675550572552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 882780299661443080) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017453136398098442) (lf 13422362635) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 9150539923744552026166) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1103473178505953306) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 1071957876451164182) (lf 958549) (lf 958549))) (node (node (lf 14295474329) (lf 9150449835259330035736) (lf 14295474329) (lf 14295474329)) (node (lf 105015777091735) (lf 128655746220096) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 134701315194918) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383))) (node (node (lf 10537353356) (lf 8412724189696705167388) (lf 10537353356) (lf 10537353356)) (node (lf 141300197744825) (lf 125358553464916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603345245796859940) (lf 138004682096720) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3440961) (lf 1071967769371213898) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 1368229) (lf 112162266251316) (lf 1368229) (lf 1368229)) (node (lf 13490495625) (lf 137997836812296) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090831) (lf 7010456379322219577356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385055) (lf 1053967664244621323) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 136351656640566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192777) (lf 138000520839200) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264583256) (lf 101165405241370) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256524826167014998022) (lf 9150539907251877609496) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288719513) (lf 8634085142770878251080) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331803290) (lf 1130525564072607792) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277083) (lf 855785096081817648) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 8633886968994110799916) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 128657491050586) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 675614716802023432) (lf 16040911047) (lf 16040911047)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 1026906486007955484) (lf 13221798021) (lf 13221798021)) (node (lf 12550791341) (lf 9150593965840568942644) (lf 12550791341) (lf 12550791341)) (node (lf 129207314800843) (lf 138001058463756) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952559) (lf 101164465651724) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214731789) (lf 7822122132363240767512) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1103473179177041956) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 111063023042592) (lf 2007277) (lf 2007277))) (node (node (lf 12416393367) (lf 9150638986443679940632) (lf 12416393367) (lf 12416393367)) (node (lf 172627486793778) (lf 8855392030659290234956) (lf 172627486793778) (lf 172627486793778)) (node (lf 53332690018385) (lf 134706147819630) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 1071961177267748926) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 8634112179761805312100) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999689) (lf 74772159660040) (lf 16711999689) (lf 16711999689)) (lf 3227993))) (node (node (node (lf 9731907717) (lf 1035927978913873974) (lf 9731907717) (lf 9731907717)) (node (lf 164929965760524) (lf 102266795671606) (lf 164929965760524) (lf 164929965760524)) (node (lf 112713566560397) (lf 1130494776001740822) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 101165136347158) (lf 2007251) (lf 2007251))) (node (node (lf 1269907) (lf 9150395792063801491480) (lf 1269907) (lf 1269907)) (node (lf 1387172460461703204) (lf 112163071557696) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577519767) (lf 1103512761596231716) (lf 16577519767) (lf 16577519767)) (node (lf 3449251) (lf 5906235424) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 8412553052910864777244) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405471) (lf 128656551526476) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806307) (lf 1130534361507938372) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 891817185193279550) (lf 3391797) (lf 3391797))) (node (node (lf 10773348923200854310916) (lf 9150666019036560490540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167501956) (lf 136355548954736) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 792708307113869320) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 7822320306140008218676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 1130500272620437512) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855504637150434525356) (lf 8191264170624869285896) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 1008922873824018516) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433767) (lf 8486511180285328752694) (lf 1433767) (lf 1433767)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 891795194960723990) (lf 2007253) (lf 2007253))) (node (node (lf 12147990661) (lf 8412616101106624823320) (lf 12147990661) (lf 12147990661)) (node (lf 105015642742935) (lf 8265060189303468556360) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1103512761730449446) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 999900283486847014) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 8634103132980131954716) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 8855491114249139077204) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 1130534363252768862) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 1515687) (lf 8486457135990288580660) (lf 1515687) (lf 1515687)) (node (lf 58829979623499) (lf 1130534357481406472) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796814) (lf 855760899175350284) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 105565599039546) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 134703328296992) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018103) (lf 84668301574170) (lf 17249018103) (lf 17249018103))) (node (node (lf 10671562903) (lf 119856968712216) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 9150611991234194735176) (lf 12953526453) (lf 12953526453)) (node (lf 12913153249393756454942) (lf 134703329247300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 7305766433879904206896) (lf 3490077) (lf 3490077))) (node (node (lf 35736342732825) (lf 8043600165833586163756) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 8634103170363527299168) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 6125012661583527231496) (lf 131407143526599) (lf 131407143526599)) (lf 3211601))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 15772115117) (lf 8855464075059188760628) (lf 15772115117) (lf 15772115117)) (node (lf 1053962173398221003) (lf 1130514566540247052) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 974965) (lf 855760900383555596) (lf 974965) (lf 974965))) (node (node (lf 3288473609) (lf 9150287705672744402968) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 125356808634426) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 134702523777060) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018049) (lf 891817184522125344) (lf 17249018049) (lf 17249018049))) (node (node (lf 50029725442067) (lf 136349643374616) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276699) (lf 8412724216084984234060) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315920) (lf 1130512370872401982) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 108863999836230) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 116559775957036) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 9150639028225121796196) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175112393) (lf 7305649318299359805448) (lf 16175112393) (lf 16175112393)) (lf 3440987))) (node (node (node (lf 110511187435657) (lf 12482723851) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 7822320307239519846454) (lf 11879686285) (lf 11879686285)) (node (lf 112713499443340) (lf 1130507970141470742) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 82468741054486) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 7822239225953552613400) (lf 12013723795) (lf 12013723795)) (node (lf 12148170917) (lf 119859653066816) (lf 12148170917) (lf 12148170917)) (node (lf 135254024700054) (lf 134702523793446) (lf 135254024700054) (lf 135254024700054)) (node (lf 3178761) (lf 101166076264484) (lf 3178761) (lf 3178761))) (node (node (lf 837756402579759250) (lf 8633941003393546321948) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7084410014100092207262) (lf 8412697198885266473044) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 134703462678598) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 104459510874174) (lf 3359031) (lf 3359031))) (node (node (lf 12148056227) (lf 7527091336166825705524) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 138001997799494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 909828288926007304) (lf 16040960235) (lf 16040960235)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8855337974269622157364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 1130507969201946632) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929839) (lf 8781650052977196253192) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 774704907479523460) (lf 1117009264881107028) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 137999044706330) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1071939182068957206) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733705035399300) (lf 7822338305145354944536) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275482) (lf 1130507971886301232) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 8781505954281794551846) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 131955623329876) (lf 1597507) (lf 1597507)) (node (lf 65428391780391) (lf 630578720528236552) (lf 65428391780391) (lf 65428391780391)) (lf 3227975))) (node (node (node (lf 1122437) (lf 100064618266635) (lf 1122437) (lf 1122437)) (node (lf 1515685) (lf 8265123228703135580212) (lf 1515685) (lf 1515685)) (node (lf 99740291233317385788735498) (lf 134699569905676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 76971719786508) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433735) (lf 15704580202) (lf 1433735) (lf 1433735)) (node (lf 16174686381) (lf 109963645616186) (lf 16174686381) (lf 16174686381)) (node (lf 5704933395) (lf 16442327072) (lf 5704933395) (lf 5704933395)) (node (lf 2056427) (lf 855775192826560544) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 8855446045267516456984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622837) (lf 126457259802696) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 138002266783818) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 891809488611885104) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293657) (lf 102266124582956) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021443) (lf 8634112177562782056544) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 693629115311538184) (lf 135805189808295) (lf 135805189808295)) (lf 3342673))) (node (node (node (lf 1368199) (lf 819754097288069172) (lf 1368199) (lf 1368199)) (node (lf 102266259734690) (lf 9150639001836842729524) (lf 102266259734690) (lf 102266259734690)) (node (lf 44535388921925) (lf 1130525561656688652) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 891789697402585100) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 8043555118842196099096) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 1103489671851704356) (lf 14295916741) (lf 14295916741)) (node (lf 1157561459784024256) (lf 999903577189629984) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8855464088253328293964) (lf 1564735) (lf 1564735)) (node (lf 1843422) (lf 104461457096766) (lf 1843422) (lf 1843422)) (node (lf 3522861) (lf 12348751952) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 9150593961442522431532) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 136354743648356) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876169) (lf 7305658325498614562824) (lf 1876169) (lf 1876169)) (lf 3162463))) (node (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 9150485880549023481910) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 137998776270870) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 8781397859094644441110) (lf 2056371) (lf 2056371))) (node (node (lf 10537345171) (lf 100065759117336) (lf 10537345171) (lf 10537345171)) (node (lf 34638307680295) (lf 123158187999296) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 1103489671985922086) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 855774095059959844) (lf 3293449) (lf 3293449))) (node (node (lf 981886983952621714) (lf 9150485866255372320796) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144030826654) (lf 8634085149367948017748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 134703731048522) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 1071961172301512766) (lf 3440955) (lf 3440955))) (node (node (lf 125906229436579) (lf 8633895980591412068404) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512067) (lf 1130480481410842632) (lf 13490512067) (lf 13490512067)) (node (lf 15772442827) (lf 7231979435594699227144) (lf 15772442827) (lf 15772442827)) (lf 3391851))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 7527136372163099492404) (lf 15369412773) (lf 15369412773)) (node (lf 13893165251) (lf 134699301470216) (lf 13893165251) (lf 13893165251)) (node (lf 15906726061) (lf 8781505937789120135176) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 1053952273028038728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 8265096208204882935862) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1130534358420930582) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 909828289865531414) (lf 2007157) (lf 2007157))) (node (node (lf 14295670931) (lf 8412580072309605793816) (lf 14295670931) (lf 14295670931)) (node (lf 11437512784544503578646) (lf 9150620994035402981440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 1130514568285077542) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 7010555472807673069606) (lf 3260685) (lf 3260685))) (node (node (lf 156132597514252) (lf 8634031075386093895708) (lf 156132597514252) (lf 156132597514252)) (node (lf 175926223028256) (lf 8634103163766457532500) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603345245797105732) (lf 16442392656) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3350935) (lf 1071964470836396100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8633995059783214399540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 134699301863432) (lf 13490512069) (lf 13490512069)) (node (lf 110620845065368920025317422) (lf 675616915825278988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647185) (lf 1053965465221333003) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 128655075131446) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 134701314785312) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 999883785980084250) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087519273092) (lf 8412670144302153367576) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 101717107974297) (lf 116561655005256) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 138000521101360) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 91265371340838) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 136349911810076) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 828744803935240200) (lf 15504007367) (lf 15504007367)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 1116976279532273688) (lf 13221601413) (lf 13221601413)) (node (lf 1515657) (lf 119858847760436) (lf 1515657) (lf 1515657)) (node (lf 129206375243971) (lf 1130494775330652172) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723713584) (lf 792710505600253964) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 927837191354318982) (lf 16643981319) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174817457) (lf 9150539925943575281722) (lf 16174817457) (lf 16174817457)) (node (lf 1794259) (lf 138003608223776) (lf 1794259) (lf 1794259)) (node (lf 2056429) (lf 104465953177632) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233353) (lf 9150620972045170425880) (lf 48930482233353) (lf 48930482233353)) (node (lf 9150449853405433594008) (lf 131954818023496) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14967070879) (lf 16443179096) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 909831590682116158) (lf 3227941) (lf 3227941))) (node (node (lf 87046201075363972919787536) (lf 8633977040986658373676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 9150666047623862812768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 855758700152094728) (lf 1892581) (lf 1892581)) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 12080021515) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 7527109351664846848054) (lf 1417261) (lf 1417261)) (node (lf 1495237412451287052) (lf 1103472078725873686) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13651122103079349665842) (lf 693636808134836246) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 7527082313574408159256) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 8486421113790339317824) (lf 12550824083) (lf 12550824083)) (node (lf 16577716423) (lf 134701180977188) (lf 16577716423) (lf 16577716423)) (node (lf 3318163) (lf 108857557303328) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 9150404801462079504412) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 126457528238156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 134703328460868) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 882809985938522174) (lf 3309873) (lf 3309873))) (node (node (lf 55528894341157) (lf 8855491092258906521644) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 9150666053121420951658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664420122824) (lf 7231916385199915925512) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 9150449850652492824628) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1103473177297993736) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 891787498379329544) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 1053954470104891403) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450159) (lf 116560447045686) (lf 1450159) (lf 1450159)) (node (lf 7449731143) (lf 1130494776270176282) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 7453340372176197894166) (lf 958517) (lf 958517))) (node (node (lf 12147957893) (lf 105563317338136) (lf 12147957893) (lf 12147957893)) (node (lf 135802505339063) (lf 9150666030031676768320) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210304249880) (lf 137999850078246) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 8634085118581622439964) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 8634112170965712289876) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789637) (lf 134705073340504) (lf 15369789637) (lf 15369789637)) (node (lf 3473729) (lf 130849266401360) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 8043735278220454035508) (lf 12416589991) (lf 12416589991)) (node (lf 110514207752328) (lf 1103503963624030216) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192090799) (lf 7453178237092054122508) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647199) (lf 1080989262411497483) (lf 647199) (lf 647199)) (node (lf 11216124835161333661712) (lf 7379562422871689527354) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750363153) (lf 16443179040) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161204) (lf 1071957876719599642) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856673923078) (lf 116558433779736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416639129) (lf 9150593976835685220424) (lf 12416639129) (lf 12416639129)) (node (lf 1126020317460381850) (lf 1130534360165761072) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326235) (lf 101166881570864) (lf 3326235) (lf 3326235))) (node (node (lf 14966841503) (lf 9150395803058917769260) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 131956025983066) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 8191029983444245594120) (lf 16040911015) (lf 16040911015)) (lf 3457357))) (node (node (node (lf 1105927) (lf 1053928083772227612) (lf 1105927) (lf 1105927)) (node (lf 15772016813) (lf 123157382692916) (lf 15772016813) (lf 15772016813)) (node (lf 129207314768067) (lf 1130507969470382092) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 101164465717260) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473613) (lf 8264843990133075312664) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9150593969139103825978) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1130494776941264932) (lf 14698569875) (lf 14698569875)) (node (lf 140754267570412) (lf 12348686368) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 101715094462601) (lf 128653061865496) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371814629402) (lf 9150539935839179931724) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 138004682702958) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 891820490707484740) (lf 3227943) (lf 3227943))) (node (node (lf 3422855203) (lf 8265096202707324796972) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311491) (lf 8855473108646722584676) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040039) (lf 74772696530952) (lf 2040039) (lf 2040039)) (lf 3277145))) (node (node (node (lf 10268778629) (lf 1116992772206690358) (lf 10268778629) (lf 10268778629)) (node (lf 164929764360204) (lf 7379562420672666271798) (lf 164929764360204) (lf 164929764360204)) (node (lf 130305886871693) (lf 1103478675795738646) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 855766396733489174) (lf 2007219) (lf 2007219))) (node (node (lf 1466515) (lf 98966247473176) (lf 1466515) (lf 1466515)) (node (lf 169332575739954) (lf 8265096213702441074752) (lf 169332575739954) (lf 169332575739954)) (node (lf 135254830104774) (lf 1130534359360454692) (lf 135254830104774) (lf 135254830104774)) (node (lf 3482023) (lf 130849266335776) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 8633913981795782049820) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 9150666036628746534988) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 891817185730150462) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927598900822020) (lf 131952938975276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 137998776573974) (lf 1630279) (lf 1630279)) (node (lf 199018987479138) (lf 855785093397463048) (lf 199018987479138) (lf 199018987479138)) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 8043681235024925491252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 134702523547656) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 74772696924168) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 1026937272333533268) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564847) (lf 9150593966940080570422) (lf 1564847) (lf 1564847)) (node (lf 16040714443) (lf 1130511268944838682) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 891795195497594902) (lf 2007221) (lf 2007221))) (node (node (lf 14295474309) (lf 8633977029991542095896) (lf 14295474309) (lf 14295474309)) (node (lf 7010591510958326464662) (lf 8633995070778330677320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1130534359494672422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 9150611967044938924060) (lf 6375612447) (lf 6375612447)) (node (lf 140750441922744) (lf 9150639019429028773972) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074083391570215076) (lf 7305541231908302716936) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 1368201) (lf 8634031088580233429044) (lf 1368201) (lf 1368201)) (node (lf 58829979639883) (lf 1130485979237498892) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796782) (lf 891789696731185164) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 7527172404258653405242) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461298454544) (lf 138001997414432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303956299961) (lf 1071941381092147226) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12282175639) (lf 8412724187497681911832) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703129) (lf 125357748158536) (lf 106115288703129) (lf 106115288703129)) (node (lf 1576312652513787934) (lf 134703463465030) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522845) (lf 855780692129726512) (lf 3522845) (lf 3522845))) (node (node (lf 53328528777241) (lf 9150404810258172526636) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 8855464099248444571744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 7010456377123196321800) (lf 127008828350631) (lf 127008828350631)) (lf 3244369))) (node (node (node (lf 581639) (lf 1053936877918584843) (lf 581639) (lf 581639)) (node (lf 12550791331) (lf 9150611980239078457396) (lf 12550791331) (lf 12550791331)) (node (lf 1053962173263995074) (lf 134699570298892) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 958563) (lf 855760900920426508) (lf 958563) (lf 958563))) (node (node (lf 5435957257) (lf 85772107743256) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 126456320278586) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650886656082) (lf 138001058660388) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 17248952545) (lf 909831583300042784) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738724379) (lf 8633850931400998748188) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325083) (lf 8634085144969901506636) (lf 12819325083) (lf 12819325083)) (node (lf 1585320401457250336) (lf 1130514569895690302) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375405) (lf 108863999901766) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 8412697176895033917484) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 128658162139236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1974501) (lf 738665111585325064) (lf 1974501) (lf 1974501)) (lf 3473755))) (node (node (node (lf 13490069641) (lf 900825483422728199) (lf 13490069641) (lf 13490069641)) (node (lf 15906250925) (lf 8043681236124437119030) (lf 15906250925) (lf 15906250925)) (node (lf 129756131049612) (lf 1130512368188047382) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023603) (lf 999881586956828694) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 8264961083723387158552) (lf 14161207443) (lf 14161207443)) (node (lf 12416622757) (lf 8412724209487914467392) (lf 12416622757) (lf 12416622757)) (node (lf 135254830006422) (lf 138001058676774) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211529) (lf 101166076330020) (lf 3211529) (lf 3211529))) (node (node (lf 981871590655615122) (lf 9150449837458353291292) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864796144299327662) (lf 119860995244116) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789603) (lf 138001997561926) (lf 15369789603) (lf 15369789603)) (node (lf 3424567) (lf 999903577189777470) (lf 3424567) (lf 3424567))) (node (node (lf 15369281699) (lf 7822239241346715402292) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106405347334) (lf 138002266234954) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411962059) (lf 101164197216264) (lf 131407411962059) (lf 131407411962059)) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 9150485879449511854132) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 1103489669972656136) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 675616912067182604) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 918820095555379332) (lf 14227767307) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 1071978770998051014) (lf 137999044771866) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798647) (lf 747682203089240090) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848893111255172) (lf 8265060162915189489688) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 9076653869361651826838) (lf 8265096218100487585864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 1103489672657010736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 882796791798988838) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 8855491083462813499420) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 136353669906516) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 5682272789415183171592) (lf 61029808136231) (lf 61029808136231)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 105562176487435) (lf 11074084997) (lf 11074084997)) (node (lf 1351817) (lf 8412697181293080428596) (lf 1351817) (lf 1351817)) (node (lf 113813212455107) (lf 137998104789004) (lf 113813212455107) (lf 113813212455107)) (node (lf 1076488969238724782) (lf 1071933684510359564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1695879) (lf 15704342539) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 8855355991966666555450) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 16844980256) (lf 1745107) (lf 1745107)) (node (lf 2056411) (lf 91264834125856) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 9150593950447406153752) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 8855491107652069310536) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195679) (lf 12348989520) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 891809489148756016) (lf 3277089) (lf 3277089))) (node (node (lf 87045020344130017658339344) (lf 8633941012189639344172) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 9150621011627589025888) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 8191047997842755108872) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375445))) (node (node (node (lf 1630343) (lf 864790088797028363) (lf 1630343) (lf 1630343)) (node (lf 128654538801314) (lf 128654940913716) (lf 128654538801314) (lf 128654538801314)) (node (lf 44535388921869) (lf 1130534357749841932) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 891789697939456012) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 8264916047727113371672) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 136351925076026) (lf 12550856883) (lf 12550856883)) (node (lf 134154714497220) (lf 1130512369127571492) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162371) (lf 1071961172301299744) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 8633886960198017777692) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 9150611993433217990732) (lf 35738356244535) (lf 35738356244535)) (node (lf 17181712606) (lf 138001460691006) (lf 17181712606) (lf 17181712606)) (node (lf 3178801) (lf 122058139484240) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 123156845821996) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 9150639029324633423974) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081609) (lf 747672310303211528) (lf 16712081609) (lf 16712081609)) (lf 3244383))) (node (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 109963377180726) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 137998776336406) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 828759098526138390) (lf 1859795) (lf 1859795))) (node (node (lf 12147957907) (lf 9150422813661565763608) (lf 12147957907) (lf 12147957907)) (node (lf 34638307680279) (lf 8486529200181396406336) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332377) (lf 1130511269750145062) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 8781505953182282924068) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 8633995046589074866204) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 8855446078252865290324) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 138002265931850) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 891820483728162884) (lf 3473723) (lf 3473723))) (node (node (lf 12148121765) (lf 100067638165556) (lf 12148121765) (lf 12148121765)) (node (lf 127007083520195) (lf 1103464381204840456) (lf 127007083520195) (lf 127007083520195)) (node (lf 9224444023324234498250) (lf 7305766411889671651336) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p35736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420e84c9082a1cf341c2cf8d6ea1cb20ac3815051a0a20aaa871c6bf0d7a323c64d859f1fee32627d9c6670d863ecc40b50e19ae613a46c450df9fb2162286ec6191759436e022809ca107420c0d586c50d82091c14b903ca14342843a750d983220604059808921af1c344148700a197011c05050838d821af414b82612196420a86ac0cf04d20aaa869c03b013943463608ad68dc300bc3738067042e1bd400986e10f320fd2867c48b091e35ba84fc7a30dd302cc37487168dcf1d2c3a986e10dce1bd43d0909ea19b1c4405950cb83561b0435e829704c20dfc13c830d04914326059870d0e221b8437286f50f3a427e84f8066a18f20643ce50c58a9213ba861c7530fc61e82860c05500ae340a85fc217217b072c13250bb8cf619c427750b981b632b285bc6c50d8219f4338831d210b0e6c1bb4d1ba12242c484c8cf3051642140c781ab034e324403f8d1aa10b1b143608297210942be01282649a37346c11e8247215d42d602a86c10d7a08540e590b3852e0992858c6bf0d7a122c2478d231fee3482857ccad19a6305484b8c70a15b3fdc6bc50ab99323fdc64d50a980c6001409550a7810e0aa43b0c70310561d82851d0a30165429640c871ca1471c74850c8190e211d9e3738766a13f00241fa509d81ba0354614509b90521c6284cc29b20f941ce0299072a12f014c01880d302824256031904d8166413437a472d900e1cb283ec6c10d7a41f2848c6c10d7a353c14d907d83b6099282cd07b0e71353e82c8d4f20ca41f413a8d2ea0fb42446778d17039a419413386c10d7a0a5c132802520da328c03f907d21260364665507d8d820a5c35e8265004241f423e9045018e06bc6ca50938506015436080b320a61c441c086e506ee1d3c17d8214a123353c13c9064a0cf419c3a5508f833204aa846c29b0639422e1548fef04294226414874aa10f1b14360908586fe0dec195839aa0af20ac3944d4f98be41948418ccb019a415c148807d04ce1b0435f86bd04e609946778025005200d48368ca30302021c38086e10e4e353c1bd80c3035e06ac22c8d95190e3614074851702bd353e8328d4f21071b1c36086bd04fe0a5c83f507da0ca1b1c36086bd016a02dc1bd82bf20fa420613f907f83aa099283ed0650d8202d405b837b057e34bc1c090410172099c36286bf0d7a024c06f84551b1a332c1cd8c351b0a415c18580510102345c141904aa0f720a43cc507982be02cc394882b0e1d41de39c81c0a0eb413439c507381d241c6059871120df1b9438e812ca0db069c81c506b8e3e201c3a850698256018c38c906790521bd26a7c38b1a9d419636086bd20b5418e37387528de71bcc3fd47fd90621ff2830c0db037d417e3a980b30dce1c5282ec6c10d7e415282dc29704c141666659057831e1b0435f81910326328c643905581e605f2829c2a920a302cc827c75f209b20a4386504b8d7e1af406e82a90ebe1b8438680b308fe1204821504984760e6a823c0430139411635f86bd091a1224821cd7b1fee3612820c6c1207f02d405b837e9023191c377c6ef102140f61cd837aa077081c7fa50398d821afc0be50378cf619c4206849909e50de633d867109e90dde1bc80c106ed40d636086bd053e18fc061837aa0671a541e984dea03f407c3bc50318d2a1aea0eec1dd03be1a12358c4d70f8e1ac4378c6f1104940be09b831ca05b024423d502b8d361ab2814c15703053ee640e86eb8dd620bc7dc5011a0221de2810c81d0edb20c43b646ed903e1bb43c683848aaf1b0c2ab9021105d1bce379882d905a1b0a3f3d0190fcd409e0eb802a8f131bcc3c4502589761472811c6f30f120e1a3bac83b0ee91f0e3e186ed106720cc361502190621f9a80fc83b0ed51dbe17781d98d8607643b7501d83720e1c80dc78b20331bac41786c2a02f10241db50158d121aba809c8210f851f4e41d87d2a02320ec40d500f8d820d6c172825ea01b20843b7500b804a009c2c1500983c60a6412f500781220632802c29704b9400e14a825ea003183c1ed84728aab155440f88210fd13ffe00c802707c93ff672c82691e753fee1ad81d51ff30a5c12f4fc5875a3f127fbc493075a11627fac697066a0be27f9c0eb02393fc62d386849fdf1d2c414875e9fdb02d405c85489fd7017c352840c9fd31e7c7f3c8070e3d3f9602f84931fc710347f0c5a70b621a127efc2d905f13f7605f802a9fb71a2c2c68fd98d861fbc0ecc8211065075e0eb81d90d0913c635284f100be124c2064fd7892a11627eac49d018d3f4e339867f09e51f7641487dc9fa303ac08f4fcf8d7a1b0456c4fcd89623f2e3cc8fc990521eca7e3c2930c793f16249845089ef13dc33a84f09f871b142b14fc1984a145c6184fbf8db61b3a7dec4c909961a0c33681fd05f1083e3618385105e20c43c541fd841e07f4015461d90661bb43b7882f0dd6207430e4fbb8d3a142c3584fb98d121b0a7dbc4350a363ed636187d31f6720ec4164fb183b609727d7c6890d5e16247d6c81d0fdb20c43f64fab84d63ea63618759102620d27d3c67b0cda3e9630986ce9f4710d428f4fa181f605da7cfc6890d3a1ac27cec4c3098a00aa7cdc6890c3b1ac432f82ec8c37186c30e80b29f330a9c3244f9785aa0d7c1a64f9583b60a541134f93854e09aa356c6890d593e4625484ad16b1) (ReplayFast.packedGroup 6 0x331c0a087210fc61d4c854d0bd04291c8602886fd0e4242a28c1c0c101a6032c8b28c3ea2ff445414480a9031e030c06080510d7a45fc40387130ea2085410d800b0b3202cc31f9181892241128bfd115051202a482e81a70cfa19c4109832102a641f40c780c30182014435e917710e2449415e863b1556332c30c861b2143428410d51158152069c0c78051222a32cc069814100c61bd44148719025d45f63278ccaa2f71afc548517999763fdc65b51778e3e063c8bac051028204ba054c0a922e941d60599075038d45d60d3905d00a21b146328c7501a60a248ba839922da0e0c43f9127a0ba31940d38c75070606a4641916f031e449c8295175a0ba06a4641916f034e31d41448c6501a6063c06180c100a21afc35e86c122e602cc38688290e02442c61b802f01da05ec0bf808908b6115463c845f18f945ce03e9165186d45be35f86bd0912123463c8ff718ed02a60d380c100a21afc35e86c10602445465980d30282018c37a86f7105220ac386870322de02a41418d1d224a45941328267189e0094043817f02f545c624480b2a2df069c65980d3035235840c780512216313c03e912f016545b668e830118e141fe36082912251334e35e86c120fe334a8b5c30d2045456e0ea915aa2d303ac88151678f0e1e8a8b2c6bd0d8209d4130516385264586327863aa2bf435c0594fc9816612dc7e4870ca2bb034c654515b8d7a1b04139826298ff330c63f5159a1fa1c128abc0e90255455636081a722a70a441bd5151851e09928a7c6bd0d8245128a6c7150166120c244848d21da32ea3bdc8310ef5452e02880d3032606fc0959149a14a1cf28a3c7870e15436e070827d21b51e3640f878c8dd31ba43de514583b60a5413246af8d5e20be361881d106220ba89ec67b09dd44ae40387129987330c63281471801330e0a28143181131fe63f8cc3028230b2358c6890976141435846f18de21f1a811c6c107160dda3bcd0230ef1207e410881ea23b325482e8c74a227417464947c190621f02874c2cf05dd41f635f86bd0d824474874911320ba44ac68e8c751966064c8a180c1018606a46b0826520fa00a40ea8cfb08b2336c1418d570102122489e51438d7e1b048a0c0ed02f944fe24d84f8a27b425c6999139848e3072895d05d0d8a44e48958399156144ee11e827ea25719f4338912aa27319f4338912322570c84110907ca2470e0489c8fce95631af43608ab0a22743a488e86c50732444a558d1391561444e644911d192243a464a86bd07062c32874d11d21d240f464850e9a10a19f4338905d2256069c87491130639447688e9123210a19f433886bd0d8227ac15c837706f606ac121913784660c72891cfcf0cfa19c489b8c9522760ae489c8243224544ee35e89eaa2731af489c835f161944e635e8aa6a26f090c89b4789870a1e243bc5137a0ba1af489b82b913d544de35e8b0d0cfa19c418d8fcf0d7a34cc1af8aa6a23b44747e751358c8218da899c1ab063944c616782ed8d1e0bb288ec267224a4472897c489091a120c8768d56a24b1af4892512d83aa098a895c6c1210a44a60d3837ea23b447413390651929447613386c50d7a1b041ae911d05f60d7c45e8b0d224e098c130802503b603041478c8f072a0c0419f813d18c1449e35e8267224b1b041318261004a030481c511d86ba449482e911ca24b099c36286c70d7a1b04130828f053232446518c9d0ca6190c5f4512384660c62890c23d1925447e1218c928c3b1874361511d8cfa19c435e8aa7063608d4190511b8ace3eba82ec1a520b9442e35f86c12215445635f86c1005e313c885c0ed031605ea842c29f0522346a7e0cfc1180940f688582a10d8a1b04842910b222a0a8468d829f0cfa19c436286c1063a06ac81e51198b5a18fa883c6bd220d445e24e8548a22b0a84889cd1b0d8a0e6c3608377044a40d287ac48d091243d2888c6c103560c341bf50d381be434a887c0ed20d9443605a9046a217441414f86bd21d2442606191078c7e172c31d50e98d8243a2881c05b0356440a882c2a11a35440e186813ca1df43bc630819118c9424e14b86c10d7a098413282670396424a880c8190e9d43fe39e90fd90321be287dc141037d43e635f86bd0916123c87acd071fee340a372c0530dc943ce41d8778a1d30dec195837ea16f106c6c05083874e11ea68dd0991a3643a485b908321221b0435e90f31a0e0a5c130826506f6099c0e58cbb031e06bc0d380d91b06326c248807f212543ce14b86bd0d7e3fdc360867b0ce243d41bd50b7a1d2420c84c86c10d7e1af487990b718f143ce87490831a36426484886c10d7e1af487990b7852e099401490b708b20cac87bc0c306fd43d60d784f8a1e71b0435e8d07052e09841328267004a072c85b8cbb20da0cac06c819319360dfc03f81af212612446c150ed8d7e1af47fb8d72a1d71af458650e9a1d24192372c0b30e221b9438e8130a1d3099c87690eb21d2424424580811a361b0435e829704ca00940e5906d21de424c06c80d521e3091c60450ef8326066464450eda1d2424424580812106346c36086bd052e09841328267004a072c632906d01b231840c89092a1d7426484190b6a1d3424484c8d1b210631b42458081050e1b0435e829704c2099401281f320da333c6478199216e32a484b82471821)) (q (ReplayFast.packedGroup 6 0x3fdc63c848b01661c344148701186d188e8c680a918c201fc63280d318ea063c02886c505420e645588cd7190e188c7f7461b80a204c40d681af18ea02a46308c6d18ca034c63e807f051219f43388321031e030c06086c50d7a1d4c3a587e310521c543af870922da0e641568ab10c82186c31d8c868e1304c43a987e30e1230de05481ad18c201fc63280d301821af4360826122ca099c3908c3698fb01fc144818f0186030435f86bd0d8242a43a987e30e2a02cc132802908b231e423f8c7ca09b1afc35e848b091e45e21b0c3610435408e06186bd018245827f7c28b00a20354059870d0e2220a440c875f0e9e0ab410b861921d5335e14180c301821af431f863b0b32190410b83619fde0ab2098c3610262335c0d78cb28e071034207806682631c0c1b080a90262322238fc2431a9504c6180828901d2063c02881310e3e201c3a890a899af04a4566c6710cf613ca381c3611951187e35f86c122f60d7c56643658d7e2bd21b0c36106ca187c3818cd705f6408c67b4cd786c20d9430f81af1a2602a4647814101a6063c02891570e3220a439c81c70aa2342a381c365035e030c06086bd1a3618fc09486710cf616b427c461f8282034c028861f0e7a206437c871d00c605040c78051000a04b230fc703035e0504069818f00a2071c0df817f19ae1c6438f8829100e1bd43af87130ea2018c0168003000e00bc30f8d2d0aa2349a30fc18f018602d406086bd05060aa415680b3042e099c320861f013a18ec62f4cd7831e034c0a081c7035e02a40288cd71942153c64f4cd7831e03a409647038e060bec0a080d30152063c0289023192603a48ad8cd7231e312e028915c86cb0d840a080d30152063c0288365189646148268c951a3a03a48ab914b0e3205fc0c088292316313c37a806521b600c466d504d831e0d94625814101a60a248344c4b86ca02a41b0814101a603046478cfb01d241348a5906f188d0d961b0814101a603046258cfb209a311c1b2906f82fe4434133805122ca09e46798ccf050a00c415480630e5743f43b14365a09a311c0548c8f06c20504069818f0182014435e86c1037e1cac39f8365100e1d94130916504ce0aa4679504d8152323c03f83610282034c0c780c10d7a1b040c081bf0e7e201c383826104ce00bc043472b81d201fc3954c4b81520504069818f00a20c0464a80e9189605fc83781be989702a41808c9500fe034c094818f016a01448c58d5b232200b401780310066313c66d8d51013a027c86d826708da45b46ab828308fe414a1b0c14101a604a4054818f016a0144360838106c20bec1bb8c4b0602325403f91892316356c8c8802d005e00c40198c4f19b6354404f90db08da45b46ab828308fe4134035519181523254074814101a6063c0288065231f1bd441487190259463606086bd0d8242f28c5cd5b0846357a8c4c0a90d820bec1bb8301192a03a40a080d3031e01440bf9189038241be837873ca3131b0417d83770602357c2a98d5aa30f05048c1c0d322ef01440354c4b87021b041b082fb06ee0504054818f00a2323c67d807f01d20d7c625817f0e570574837872a98971b1436089710372158c56843618282034c054818f00a20d843818c8f22ae1c6441486f51896333c8aec03100c5312e06980b500a2018c016802f188e09e404e4721805e4572381c0a9031e46143818c910e42456c64547218282034c054818f0186030402886bd039a41a4390828b0fc6328c3a991768e07063c8c287030282034c02891570e3220a437a9183189600bc03151858282034c1419068a30701440a0818f22ae1c7c40387510e3220a437a80d30186030435e906900c60a2c0038031224e45de10c916f8b3218fa8aec181010d449e8ad8cee86c30d84054818d0e0701440a0818f0e06455c38c88290dea0504069818f018201448348063050600c48b28cd28e07050406980a9031e0304834828322ca32421b0c0a9031a05fc0a080d30252063c06180510d7e1af4647807f01d2455c38c871f0e3a20a440388190dea1c4c395815d02be0d846838ff708aa11b46818d0b19fe1064019806486c301fc0c7867d0ce2145c68981af064233ec8918361086e02ca054c18f0186030435f86bd0d82069c05491270e06453c8ae8cfb195245bc892826504ce0094014817b08b205fc683808123060e0c679917722ca201c6238707010d460e0a0916f22ba06fc39f88070e0e442c0438c46a2ff034c8b9c0d7197d1c0e05481a90e06453c6894703a24e02a40d3818f0186030402886bf0d7a1b048a7915d19f632a40a090f522de44941328267004a00a40bd845902fe341c040917310561c0c0438c4722ca33cc1c1828520a545ce387873b01660d8c0df516f805e442c62350f58d7e1af487a514d87060ab2893c0a920ba453c63651158aa212da434c5af0c7d02a60d481a720ba063c0608051015244546328c751906034c144916f10d245cc059871110321d3c8544869a0ba069c88a8c750512319406980a90cfa19c4109832100a21b141cc8c71070621a4893511580c245fc88a80d3213a32b288ac0a90352063c0289115051241a40a08cc7221630fc03e90a90ea61f8c8a650a981821af436090a8a0d3014439087e30ea60854007800720d145fe05481a9031e030402886bd0d824454144918322fe) (q (ReplayFast.packedGroup 6 0x2a436082910dbe0dea181c07f0152014435e86c1229e0a5c689826506fe0a2c0e582fb042a1d4c3f187150166064466342fda29e0a0468981591b2a122c03f819b00a20a340598713100e1e1428c8bf906960d9c7e7830305fa17ac7d9434b80fe066c146834b215a074a2cec59f07f1166e14680b30e2220643a78bf90d7a1b04828826704c6072c31182150b3a166c3a5443397ee021c219815582aa00527e4c03100cd35b66aa837b071634e26b1d0911ac50a0633886bd0d7e0a047fb913c9ad701446bd8fc91ad92fde017808a8a2b167c39041d381661c4440c874f0c46086c0e983031f650a060ac85170a2a35ac8c0807f033a35fc06b8051050202cc38a87e3101236145fb86c50d8e1b0414b914f051e355c68386531a46190c56e8629069642b62ce859b1f6535ae28b8d7f01ae05646c29181033a01fc6b5870380a21af4360914f04ca341c0108029039607541458ce1016600c438686231052166438190e69ad7145c6bf80d7017e056428b8d852302067403f80a900a21af4360914f04ca341c01281cb03aa0a2c67080b300621c34388882910321bd43a78063042a04fc17d813d06fe42b41808d5682b31afc35e911102b23fdc24b845508b235e422d839d074e35ac01984151b1201fc02880d70902441c140829f1ac2066c85451078902035c35e863b0c7e19042cc84b31f9645720acc29902b2441a675c47f00a20e8c675515d80a233ae20c83f482b344446c18d89093635e41d1841922f205646b046df8716352a0acc0a90d820dec6c480d700fe014435e914f04ca344c0e581d519d600c403386f510521b7c00a815922b945e6888849b1af2106423f80d700fe066c02886bd0d82453c1328d1303aa0a248278ceaa25f1ecc25951118532441c89785170ce219ec24d8497222213e28b9c05108320fda897c517033a01fc8a586bd0d8235fc241914f04ca433c0e5912ea2c3008405e8264a2bb362423f807f0d7a1b041309093057234b2888cd57053e444469e514b8d821af414c826500521afc24b8458a25f014435e8d6f1afe341c24d80d709060a2431f911d8b32188a87ac49708b243b601490eb85320992867c0510d7a1b0465d8d7f01a6453c14c82650832341c0ea828919c2413e0598031209d432624290ec8e2f1c5c05950ad9906145c63c50ab990e122c63c50438d7e1af482150a98166413e38688290dea019a7f7c051028204b27e4c033082a019a677c5511f91335e87e87b68e4301448644305a13e0fda17fc30505fe3eca384cff71b05186e0a0914a8153453c054448da19e35ec2438d8482631c3405940a98152063c06180c100a21af430d870903561c8431d864119de04c46478ca919f6344c87a807f01a602cc38688290ebe12348a68cf2891b408c390413181821af4390861b00a21b04098848d198e034c8118cd71a59123667780c301821af4390863f0b3202a40c780510d7e1b047f78c8901a6123413280290396116431180811935123635f86bd091212348554fef99de030c06086bd0e4218fc2cc818f00a21afc03f8fef231a45cc3118489091a45e27f7c0d300fe04c467780c30d7a0304390863b0c82063c028902321523fbc0598383209e0ab2854c0c301821af431f86c1091a411466bc383217a335a822c5ad1a413fbe0548721215201fc30b80c30d7a030431d904519de063c02886e91fdd42a68118c90a08b45f46564fef81861af406087210c76190431f90230b5a34846938551083212da098ccef0186030435e87210c7e166438481ab0c3604c40c78051223a32cc8c68d6100fe034c897862299df030c35e80c10e4218ec38481ab0d8233bc144828318fa3472677c0c30d7a0304390863b0e1206ac3608cfb050a33cc63ec2bd04c11c8638481ab0e4230de61b828b051a33ea61bcd170512358a390d17f0c3602a40c780c100a21af436087211946332c6ca904500fe02cc38688290dea09940ea8cef1896051c6c94721a2fe186c3908c371a2531ce8568d82986f02a4650807f031e030c06080bb00a21afc35e86c104ca00a40e581d508b233ac6c180310916188c05985990b3e1c346bc88290e051c868bf870903561afc3628721073231f461b8c73195233ec6838fef19e541be1c18af498e746346394fef8706145c57a4c738922063c028807f01661c4c40387e10e2220643a786c503560e6410a82fb18e641bc7f78cbb0a2e187a639c491031e31cc6ab506f9fde0e0c837861e9fdf01fc24886bf15ea3fbc837c5171a4531f6362870903560e6424880a9031e030435e86c1191e32546448c910706099443f81cb1fdd1c86248917f01521c8464780a9031e030c06080bb00a21af4360826522ca00a40e58c3900fa00bc05986230e1a16642cf882919321c0e37a87028e4312448bf818f00a201fc0598713100e1f8461b872118e632ea390c49122fe063c028807f016630dc38988070fc21c34414870101821af43608c7d0a2e09848b282670e42315263ec18f0a7131ce28b8538986f030c06086bf0d7a1b04566c459005209923a5c2fd1f651c2630d8acc8c47417c10b461b826206b40d78c7518ca186c6398383048631c230dc131035a31b48c680a918c201fc0d78c7505123194069867d0ce20c840c780c30182014435f86bd0c36085c2cc86230c7e31c4643859f18ee) (ReplayFast.packedGroup 6 0x42de623843900120d9c1308c5104ce022a623c45f06ce3142182c07f00a2120420c83050dbe30dc85b8d61033a311a85bc3050dbe30dc20c848100fe01440cd8c4781661c4440c879d093f0fbc1f983f7073a0e8c68790e71b090c1620c848100fe014424f8d6119f606746238d63186e167c1824c47818a12040aa807f0d7a125c6ab83a317ee33ac327c5990c9e18da5fbc79b10561ea43d1c43908be0d9c627449f89020fbc03f805103361e8c61b849f01661c4440c879d0e1e20ac394870d10521ecc37a819b083212040aa807f00a21afc35e83f307ee0e74004801108ae01940af845b096221a40db859f19511e8e24b819b018a1064240807f00a21af4360908701660a2486783a306ce09841f98c4704ce1e8c22f914717ed421e028871110321e741f99071833601fc1d190ce82ab45fc0aa41598e72071a0aac159015205547e55045853e02a48434fcb8d7e3f0c2a44d6d9aaa13a463a8d5f01d206640a2907086c302a402886bd0d820a7c1bd837f0c7618fc1c082fb0c8216642d6904506c2340a5fac0b30e1a1c4441488190dea1e745fa83f283a71064028829909021af431d863f0c8216640e94c3f891e0fbc0288c3f073a0e8c68790e7216e0fda687c6bf0d7a116261fc48f00a20fcc1fc841b0b3e343a0e9c3f71f9612da0aac1d302b2126424e81551aaa346c05480c50d82074c0ac84991ada05560e98159093a05546ad8d1b0152031436081d302aa356c560c37b0716350a0adc41900a2056a140c0b30e2220643ce841902b70e8c1f94155a29e056424e815503a6358c24a849908fa031433c86710d7a1b042df826104ce10cc0ad90d10b3e0a0467944338b3a01fc02884331a46190c828459d850e0a2c6794155a29e074c0ac849d1ac6125424c86790ce216fc2ce90c915820d9c0aa8191187d2b06363808308be11dc56050c9a1ce4342560c6c11581167623e807f02b6055c864859d06ce05560e98159093a358c24a847d02aa311a864c1d302b212746b1849508fa341c0aac28b02a9167601783a308be022438288190f3a16720e9d17f03a542b624c8d7298b30d9c62c474b8d7a12143a590429f93107c2584d69883610546b44d2b80d633fe87f81c6990f1af43a54c7780a231dc074812d028a364a63bcd7b09d2321a181c19b00fe0c0a634c05117eb0024033461b893a36322cec0510b39074e0cd815900fe074c218861b22962fd4864904297eb123c2408d8c8c371afc24a86bd08b20e9c1ce802300523fdc1ae80510d82453c8a58265186e0a3c059870d0e2220a440c86f50f3a35ac30d8c771a05186e02883f307f210542cf8cfe83a7056405486e503a6446424641d3a29e074a2cec41907e5074e30d828d00fe066c02880b30e22206438e815902aa16745f781d31ade13a41818c7883a705640cd828d00fe0144059871110321c745f7851903a52fbe0288d0309d231b4074812d028a343a0e9c28d00a202cc38888190e9e1c7438688290ebe0d7433e86710d7a1b045fa80bd18ee13a41908c7118d2098c13382a90556448c30c8623043607441808bef03a531a638888190e9e1c3441486f500a200a40e581d5042e08542cc8301206e31a42078fc898e301448b68d2b18e205140974c778e2220643a7870d10521d7c37a828d0152014435e86c11a4242b41338263004a072c0ea821519be0bec1808c4b18ee04fc09e50ad851a0aa41c18cb697eb02a435f86c50d7a1b04130826504ce072c0ea91110e2220643a7870d10521d0c146805117ea337c01881e9042e085416690ac8b3b0a3403f819b00a202cc38888190e9e1e741f784331a0e439c10b801307f110ce03f805101661c4440c879d074610cc1f9841b1a1d10ce1d1805101661c4440c879d0b39055603f80510166056405486bd0d820a3c8ad836704c2099413381cb02aa44642198d6ea2331afc36291118932310e2b1854888671c3c41586e30e1a20a4380807f00a2337c62880310865055603f805101661c3c41586e30e1a20a43808c43006233846838c4707460552670c05105f9310e387882b0dc61c34414870100fe01446708c43074600bc0aac155010d186e0ac86e506ba19f433886bd0d8236148a78d172222123421b84e90642321c89180e90602332c53581570c3544468a78d1706ba30dc0cd807f00a202cc38888190f3a42fc6bd84e90606321a85fc3a3217e441e20d8d92a17f01441f948698e2220643a7870d10521bd48a78d1706ba30dc05480510d7a1b04893828f039a312c1328215027e008401282fb060204f464346e58d7a1274372874b853a21a2372c49d0dca2fe43a58fcf95ba3f3a834c30120d13f3e7e78d6f08fe35ca7e7c487090235fa5fcc285051233ca3a5c49d033601fc02886bd01661c4440c879d0e9e1d2c5fc87210f092fe624e8add8d7a0a6488c478580a21af43608d03053242fa3a5c49d00a21af486783a307f21c862cc871f853218fa372c49d0dbf1af48b1430381d20c0437242fd8b3e188a140c6c50d8e1b04321865315b905660ac82811b2a1af435f82fd1fee35e4247807f229e344c145859f0dbe0c0c6b0819b0e3d1b7e14086de8e3f1c7c35e86bf1fee1c846bc471f8d7a1afc7fb8d790832362217ec28105fa1b7e06a871f1a590d9e147916485fb0a046c182fd1ac205641408d1b0697)))) (q (q (ReplayFast.packedGroup 6 0x2b020adc2af0832055435f86bd02b60a7c31d863f0b922caa0adc2af190e02a435f815b069615242a581d282b705642ce815b17f20a0c67d415b855e01fc02886bd0166452c14c916f02b516760ac8d1d22961e8a157d14f055d10ce3218bae855f10640ac81550d8a1b1c15786530b3a10cc0cd8d631582190c37c8d1c95831afc5d746f980a233cc61f859f0dcd10ce0ac82af0866167661b859d1a9d10ce36381590d7a031436082af04c209940ea827f04ce00a403f805101661c34388882910321bd43d9879d0df22b0421990bf1b092b0620c83ef0d7e1af422b845b08da12cc3218d6a8df333cc6698d2f039a3382157c0c502b202a402886c1093a0abc056819d0696344c696837b06fe0e0417d80c50d7a1b0413282610396099c84542af8d8203140548ac106f60e0424b841902b201fc02886bd04ca09840ea8267189a31641418d07199e00c403386f50df220a440c87990ec633ac157859922693166062815900a2348c66983a30062314603386f510521e641f94c4d8d7a031436080a906f60e04130826700a202cc38888190e9e414c61fc0a9018a1b041bf82fb216a33ca560c497018a10640ac807f00a21af4360826503aa1e8c67d8d1d19b60a0c82747a38832056403f805117f2421c0594159a29e056238cc67b07de13d2384c49b1a710d2e0cd819d1ac1056e38888190f3a33ac8ae90711aad0566054867d0ce21b040ac829106f60dfc1c5831d02b611f41a586df2122460424790e0869711f42408fcb18e5056e384815b02b202a47e5834a82b7056c384c1590d820a440548ac082b7056c0ac86c1052202a41bd838b0696446469c434b8e321b142b0870906951c6605482910d820dec1c58cb08e13055435f85398aa22e920adc15901520a44360837b0716056c0c88cb082b7056c0ac90910d820a44054837b071633dc054815905221b041bf82fb00fe0144145859f093d056e054815905221b041bd838b02b6350a24fd0a10165056e0ac849b0d820a44054837b071634e40ac84970d820a44054837b07160c1469e83a319d61b0414880a906f60e2c0aa807f0f3620ac3d4843908be0d9c626415982b6356c0ad815501521afc33e86710d7a066c24f847d0a72152436f854b0e1235cc7fb84e9064242ac30f815921f20c04548415980c231dc6c987191986332c41481588e13123c6c6453988fa1afc35e853923023654247848b0e12432229cc47d0dbd127e0cd815b00fe014429c87a30dbe30dc059871110321e7438e849f187e2fbc29c815b0f46066c03f80510152055436f8c3701661c4440c879d0e3a127c61f870d10521ce437a86bf0a92152c030867d0ce20c0c62884e90642319463f861f038d314665b8d77028e0704625817f0302337c86d8c50893f014463b9107093d1e8e0aa86bf0cf219c424c849d0c3642b462e8d0a8a73066c03f805102b61e8c36f8c3701661c4c40387e11b12066c0aa85388f47066c0ad807f00a21af436080c50f4630dc059870d10521c0437a874318b2456c1328261005e339400d80250396099c62581e9010e04fc175817f023931a66c68bf78b3e2ea23d1c0c50336056c03f8051092e126c6bf8d0b1ae60e8c14480b30e2220643ce83f9060b1af4327415b8f46056c67d830502aa01fc0288bf70dbe30dc6b18d6d0d7e19e433883ef18bb167c2df8ba897ef055403f8499093a12546aa8d631aae167c1d18bf719d5311e3cd886990561ea20adc15b0f4711f4240848508fe1b7c821415b860a02a435f86c502b6310a381c28f018d100e0288419093d056e0cd830500fe014424c849d092a30dc059871110321e742018d0302b6341a201c07f03360144059870f10561ea438688290e02125424c80c502aa1af43608403083242dc6b7440380fe066c02880b30e1e20ac3d4870d10521bd424e8499092a05542018d6f188e14566348438880701fc0cd805101661454434430582aa01fc02886bf0d7a0c142018c730e06358467d8d55033a017c7fb8d570dbe30dc059870d0e1e20a441586f50f521e8c1ce801318d2103c62e4c738d7e1af4241847f18e51c0e0cd8403060a055403f80a900a21b7c61b80b30e26201c3f090c90e06344c29a855119511c0e35e86bf1fee01fc0cd805101661c0c8678713100e1f84387882b0f52066c0aa807f18f9433e207805f00fe066c028839d0026317688e840c8e07433c35e86bf1fee017c38988070fc21c3c41587a90336055403f80a910d2317429a828f0e06313c21c84ab175d432635f86790ce21af46bd85bf17522eb44508619175e0a3c6274d9180a202cc38688290dea019c0038622989f1af4360826105870b0c0634403860a055403f80510d7e1af4062847d080635846aa819d1fee126c6ab8c3701661c34387882910561c043d487a300121af4360836704c2313c133845f011531f635f86c718ba14d42538b5306ce11da62ecd8308720d9c22f8c5c88070c140288155219211f403f819b186e02cc63e8713100e1f842018423033611f429c8d90a1cf14e468944038d7a1afc0aa8869175a2cac2018ba90c32178c5d750d1808e027a867c70d10521bd46344c7d818a055435f86790ce21af43608d7b0b7e2eb45d4861918fa2eba864c19b08fa031403f86bd0d82125c24d8d6f1a060a24059870d0e1e20a441587010f52) (ReplayFast.packedGroup 6 0x117c068848da2be022a201c2b7018d0d9612083188697127424d90ba8503002c60480db185105561228c1c80d70bec005815b1f82090469e85171a95002e8a7806b0016346c005806b208902a68aa907f07160c72035c00b02aa02a433e86710d820a441bd837f0716444c18e400b801605542468c948017453c35e86bf00d63fdc0aa805100160294057834b092a343c1bc839d074e417464b8c991ad200cc628400b8d7a1afc0358ff702aa02a4360800b22823262005c36500d61af435f8ff7015219c4360867b001641740be802708b2125427c400b97f2452c218815500a2328c6488c8f21c6123c06a82811a1e0e9c64b84151b221b9c00582168503055424a8629193901ae8a7836500d60a0461b8403091b1afc36080a92281100e0aa8ca31922326c64c8c8f0102122c201819f069613a4630440381aa055483e80510d7a1b04059870d0e221c4c4148819100e1bd43a787e1091a3184180849f042a18640e58402891b0354075805f02aa01442468c4b00c6322c016803303aa00ac1d28c96891b055405484e91942017c028813f027a0bec10a8537193e001c28480668503453c1b2806b186e0a04338905d0e310a061f7848d02aa328c64d8c8f0502065464442818b3e02040aa8c9101aa014431181cd2242322a035c28100d6145482e82990d7a18fc2d683788a2b055456e8c9880d70fbc035905d06f101ae0aa8c9b0746121c1b281551922035464f815500a2106c1f9879910521bd4035814719110a061b2849d05024174338867b227d0a060aa849d069645fc24d847d00a2324464d8c9d19320a14040828086cb0d9414785c886cb453c28a83650152450c0aa80a90d7a1b0464c805f051e098415d80c68a2b0d9435f86bd0d82145422c802922a114561f78515186e19c433d859d20ba13d22cec3ef091a05540288ca3191e326c2cf83a322b60fe464587a1039a1f8c3a9821686cb05542ce80c501521afc35e86c106ca32722cec23302aa193c2ce834b0a2a30dc36f459d818a02a488c859c8dbf031405486bf0d7a1b041b280d708fa03140aa80510d7e1af43608c991fee326c8ad836704c202046458c3904ce02cc018845f21ae022a327c5150c9e1b0406286bd0d7e02a41b2464fa29e0554651828d0832035c23e8c8f0b3e055402883670dc230e2314c1551946323c2cf83ef0ce219e42df828d01ae11f4028834b116e02cc38888190f3a45ca28ac15501521afc36085152282325228ac6df02aa19c433d849d0936193c28a86291939193e24d82930b3918a682e84f88a2b453c24b82930a2a0a4c05486bf0d7a1b041b28155093a0d2c23e917f05261af464782890c9e0aba30fd07b0de917260aa80a90d7e1af43608365192916760aa80a90d7e1af43608365193114560aa80a90d7e1af43608c9b06cb42bc0be434b833e068c641905d19410abe0288081213e33aa0acc8150f261e441c44155a2fe05640aa834b1a35056e30f836482ab0abc0ad815902aa1afc36286bd06960d8428a848f091635cc1cc904d1fee10cc6ab45158d8a358c1cc8ccb08670e0c1b24361a16234ba1a5c2af061711f48a58fce855f05641578d1b055e056482242afa29e056c6ad8361069601fc028830b186e02cc38988070fc21c4440c871d02aa0abc5f790e6855f056c1a5807f00a20c2c61b82af02b2055435f86c50d8e1af43298d8d08664374560443381661c34414875f0d7a1b0424f862305f6072c30f826304ce0aa2201c26304ce41421b0c15502b60c2c338867907de16fc35f8c691a150d2e0cd819119650c2e157815b0d7a1b046858d5b05120a6413282610336072c1338514855f056c0ac8d2682b7056435f86bd02b611f40588481090a11fc63990430e960d841578ff70dca355a157c485090211fc821914b1add074e14c863a82b705641578d1b229e0c2c0ac86c50d8e0abc329815b02aa074c201819b033217241a54403855e0c2c0ac86c50d8e194c0aa8403055e0c2c0ac86c50d8e194c0aa86bf08660abc61b807f00a202cc38688290dea056c18590431a2e167403384231b25167603f805101661c3c41587a90e5205540168009000a001c017843902be145462f845b02fe099c051451580fe0144059871110321d3c0aa9053042a0bec30f41d383a635ea185c1590d8a1b1c157865302b6055403f80510d7e1af468e8d211a5e066c7fb828d229e348c0598cf30e22206438e859d1a5a0c2c28a459d89d231c228ac19b00fe014414680b30e2a1f8c4048713100e1f84387882b0f521c3441486f502aa14d431484ad09561452185cbad0c322eba157c15b01521b042ce829f06fe0abc643830b0e110abe0ac82af0df20d841418add1a051be603f849d0936340c6bc819d212516768a7815b0b3a066c0cc834b1aaa17262748c748b3b056c2ce85c90df22b746aa46f980fe01440ad859d050a02cc38888190e9e172435e829915ba18fc2cc87848b9301fc02886bd0d82031424e849b0696340c6aa828901661c4440c874f0f0a166431b864120a2099c130459d82b20abe690849b15b9056e0ac81550d7e19e433886c50d8e0fbc0ad8653055e42646a785bf03a62fdc67942afa29e0aba201c1d31ac50abe0ac86c50d8e056c32982af02aa01fc0288c37080602cc0cd8d6303a63472201c71110321e7420141d38c86)) (q (ReplayFast.packedGroup 6 0x161a2c4c68b0b111e9e41087f88f4b20843d2477790421dda392c8210e491e8e41087ee8e6720c4399479d90321f323a3c8190e8d04c641481308f2720a43d347918f261e423c1c7930f051dce3c987728ebb1e4c3ae47378f261cda3ccc7eb0fb11e5e3f587c68f0f1fac3d847358fd61cd23c2c81310011d6640987ae8ea7204c3f846679076199a3a7c83b0ff51d2e3c3880a8e931e1c3f247458f0e1f4239fc7870f791ca63c387968e4f1f8c3a4471d900e1f8238cc8070f9d1c56403873e802b20ac00a471390561d12361c8390d851c4641b86c28dc720d43614667902e199a00ac6e300291c3e0748053211d1c3634790e88e131a84818422780ba089a1adc6c106b514ae35f852a8a5b1afc296452f8d7e14ba294c6bf0a51103602f840c827b016c09e407b80b201ea2cbc6930b2d137e34a84de8bff1af42ff42f98d2e0be235dc6910d7502a621880a88e0305348b446f98d2e3f7a372c05d1f29002e0058c308dc3002c61646df80163052327c00b182118a60058c088c37002c60045eb801630122e4c00b1839166e30786ce8a33051c0e045158aa6108c695449f8afe00aa246c8130eb110de14280d907060aa2219c6db1f490d9e0cd8361229206fa1b2c61308e50d860cd80550602455a182c5c90906154438688290e721ecc0e382a709690a062a484c70a5d02ce78783011d0d02a6035867d0ce202cc82e80a8816709140aa806b05220204360838b22d60dec87781af0166456c1b3906504ce09040058c0518123f046068bfd01d200d40c080cd010e057c38081bb90521c9a059c06b22d6002c1208c0080d701ac05981ba845f01f40678269006a021a0ddd1430182442c0dd40b3801602cc11782311831087601383ea82ab002c60c40b380160554035905d0cfa19c4190824502a641f482e800b0d7e30446128c09180201541448081032a0c040598c35091644948ad836704ce30345fe80cd006a123421a8a908167020402a800b0d7a1b041498c29050211fc059871110321d3c18290bd04390c1614983048697052c27a406ba29e01aa17fc40509e901ae0358c930016091c602406b80d634cc17ec00b2271056e24c85be829f09a4067905280d70d2c0358bf90cfa19c4362839905fa053c6838d23197601541c180d906ca360c0d6832118f20c04539414f85fa0304362806b07320d2c00586bd0d82053c29881ad04c206ec0ad8c09048e32c20adc2670cfa19c4190815b0a322fe40cd807f06c20e0c06c8ab1086e127c2f5843317e231b417f8a72893f345c219c05520a50d8633e86710642056c28c86c119e62fcc8b68a7322463edc536815b02ae25a404d8a84829f1b1403583990696002c2198c1519e632b41b08d2d00aa053a17ec6c500d60e641a58bf9033601fc35f82fd1a0e348c65d8055070603641b28d83188611f428a43659976066c03f86bf0d8246040598af5156a1c340ab88290e7207142a78d8085fb1b14035839906960bf421983651962002c878436597f20e0c24f8d170d8a1b1c32983651a15127e06c8383033601fc35f86c5093e122c621851580aa1af436080c504c2099c829449f8706066c03f86bf0d8a310c02a86bd0d82031430d826104ce412a219c6c500d60e641a586bf093e14541c184331a2e43e4689851710f2053a28ac515198d10ce36283990c5210cc06c805509161b141cc814f0a32122c02a819b00fe3624321859a8c53365428b8432893f002c35f8c091f8241ba17ec6c507322fe40cd807f00161afc60a8cf3195a0d846978055029e34b417e8c42842f015410b42fd80aa32b435e86c1018a12641328d271a42072c06d82fc83771b1c35e86c1210209820a7cbf9033601fc35f867d0ce2145c24f815b15ea0c840a78935037a06ec29cc535016644ac3f043658c862c421a5c6c105321af4130826700d62fe40cd807f0696341c6918cbb00aa0e0c06c830b20a50d2e03586bd0532442436386bd05321b04130826503aa09fc0e5802104ce2fe40cd807f00160c2c1a5849d018e037c3148c1486971b141cc8bf9033601fc35f85390c52037c063849b0ac243041b28d0b19520d2c689436580fe066c5fc83650e2220643a7870d10521d7c35e82170b3218dc3208515198e03648a6462980163044604909d00aa0e0c82945398d7e1b146568d2d0a2e158429c8d268b93037424180b28b3b1c4c05945158a2e091c24fc67d0ce21b1418c839502b50d961b28d27197e362406c917086cb11fc05980dd21710d2e1c185170aa22bca035c6bd0d820d2c060818f00d6325464d8c8f0102015414490231946456c1b382610916322c61c8267006a0d9424680cd19110d9622f8c9c80d7127c035800b184a090469e406b8b3a30dc33e867100d60c848ad8367031a091403f800b0d7e1af46088c01186a30246068bfd00aa0c042458035030203344b290d9086a258a035c34b035a1b1436385c906ca0d9c23b818d04820e5c035851486cb19f433883648b931b142b0800b0d7e3f046188c290a7230222ced023069514560ad851502ae25a228ac6bf0d7a1b045358a69086a299a24fc00b02a90d2e88f800b02aa01fc1a586c10d7a0a3c130826706ce456c0cd8245001630940058c350916304402a849e86970d2c36086bd051e09940108c4f0c75127e0058c11185230345fe8289006a) (q (ReplayFast.packedGroup 6 0x449e40e86b2a2471ab4856d0ad1039448627e8c96a23f162488ec7530ee1446616682ee85ff1a9417f4d819b021b0a88ac68919bf13f438888330f2e337a889c4350bd9444621a851aa21713fc884c4bb09ad441e2b490f9886a17ca878c4bb09fe43be26b87c985de1dcc3e445a58b4a1a12874c3451aed439e37190e38ea6161a408c8110dc543862b88684a1bb1a7469050d98de617ba86bc2d521553ed62b485888a3b12ec7da851ca1631dcc85850cf904a3e7a864c2cf0edd430e263852ea1831a5c36750bf897642f66818832a1771f0c26a50b9a032203285bc689192d42d635086d50d7542c64139014a15f04dc25f84df09e613d424c8c1ca15b1a3c80c50ab905a43cc1a650a78d921b14851c1e12143078c342509f875212fc1f585c507c930761d28c1ca12f122c1d1859f07f1424e0408489026142460e681e8a11f0514097508b81c209d40505087834e0d5c0ba50839ea6107c7ae508183aa097283fc3c31fb541f67d69014a0ef132427383b10d0941c61fe802aa097016c825458b8ad2162a837c68920d720bc7cf5065854e083a827c78d1f3d413680987fe98e731cc1f947458a221d1437f504b80be13da822c02f2087117c04450378092048a2ddc5bb044d05760cc80e902b93f5601a8fd4a06345640435023852e031a7fdc35506ed3fbe07c817c9fcb005437b4fe3809a00aa7efc57b0d4e1a127eac45f04d2022c3b082aa9f9f190c1564d838926360a7e5c193214604ba1bac1a706ae0a5c1ba4fc986ae40127e0c6a306521aea7d0c29106fd3e5624e8fc69cc7159c2c44e4785720e6a6fac1ff05f1365636a86ce824f03b40ba4121824e00640904d93898240ca6c8c29706f9363626084de9b1318043674d85893a18f26c1c3ad0819360639b81869aff1e8c3ff4d7b8d7e1b3a6bcc6d10d9d35de35086ba9ae713ec6b7c7c309b50fb634786e287c70f8c00e83ec9adb1b8c37786489ad70b346b4c77305d9358e34085969ac31a347da4d5b9f6a321a6abc7f908cd355633185869a9f1f043f685870cc213522f8c82d0e9e17c26a5c6a909f10c6e354831a9a7313f43564d2f8dae1b3a696c6d70ac534ae37187850be5349e1ed85969a471aa409b831a9a431a243574d1d8ae617fa68bc3b909bd344e354813709e5342e0b5852a9a0f1e5c41286ac9a07404c26b4cfb8cca0d42679c6d9058e0e6a672c29706f5166e349859a99c31b643674cdf903e135c32e86ac99b706f42ac4cd38cb6161a667c5770aea00aa665c7f908c9331e2608528998705ac65fc4c70a550b0e15a82c2997719a4367478d8f1a0e1a398d0f30e6132de39b86c299671a3c658c82d059e43cc1a84cad8fa6321a654c6950d9d32861678350993f075412f4c95810201f464a4c9d8102322264bc82f0d5932562558464992706e40c24c9186a21df4645c81f0d5932262b485f2990f12ec28f4c83852e0d5c8944c7f8102122c0984c7da00e031a63cc4552106116263bc0d701960354723461f87ea187c0334c758af217fa639c61f00c931c6731859f1cb531b601d809e98d31514263852898cb0694079817498c3184c23c4c5f8a463e8262ec0f905b205d262cc14d027904ae0cf830102553146263853b0a51313e068803708c2022a626c49b076d310e04d818c987f00c4033449f8b02127a61cc5830d0930de14882c8986b0ec41d7868486c30c041b0906b042902ce0598f46986312fc26f4c2d848a37d2614c1cd1896419c10a4c2585ae0be260ec427081930662418130982b016c0d580c6982345640444c0d8e7e12da604c14d023930160d6813c98030db40634b11835e2c425fec11f024e03bc17c4bf9897e40ca5fbc55309612fce1cf83f28c5b18b40634bf190120fa25f7c49d12c52c4614f8fd495e745dc66b84b095bb108c2a9917721fe07022c8c5910d092b062308088956b1bd484d88209563154c0e04a85871a1b3a536c02907cd29ae00483f294d304c483b4a67826244ba4b4c0250421259608181f50055258e14f863c90f3076417647fb8ff645da41dd0fd00cd20e624d8837874a103241ac6970d220d1a418c39f07e920ae0d5882981d604f2410c19901d204b240cc3a5084e0fa240bc7b30961205630286ce90273f642c5480b874a0fa2404c3ab07521a12403c19d0261200614f837c8ff71bd484d812c8fd7033c01a82690fd51fe63c387108e1f0504387431f8d520c6218bc3170cee0c7a3f8c26708b602823f7d0c307e90c1606e83048a2b014428a47eb80fa429a0a7c07d029d188e02a86228fcb017c7f142af890e0aba373c0570dcd1f8e0c9909689e313c427947e1875a3f923ecc0d71f911f4624191148f9f0a148a6430385120c0a3e6c05f206d1f1e3608ffa8f7b064c7f747b1832646123d7c48122b9019e028806680c70144031406980a201a2032c05100c9162e345858a82bb01fc0ae421580aa0852045c07d0115057e03f815e82c301fc0b043f580ae0fd2043c07d010d10ee040843a87e7015c1f943f980ae0fe21fbc05707ed086602a82188437015410d412d80a604b2097c053025d04ae029812a8873020421c408980fa0222046c07d01191ea6255846285df1a3c17742f18d1e0bc226dc68d09b5136634684d889af1a3426b443d810210f2359c6890d65135634684d48b1b1a2c2c645878d16) (ReplayFast.packedGroup 6 0x36b635284f8811709a40454c2987221b3a461c6e9096922ce0e682148de31bc4359487d80be016c33f867309f121ee341867709f1210637884d48017002c298904a907f4084177464ba20a1b7a02ec4191eb9013e0f382f1223a1632005c00b009e01742b144a38d5242ba02ec05f00ba128c41f805f04863cf42118f3e8947106420d8e051eb9017602e84a30832106c79386db017a02ec02d8eed1d321ec417d830106fa3dd2251c05f107e128c325483f9eae1f8e2118f548947128c141883f01aa017c3f1823d1e051f8e0a284230fc6067c83447e38db602f405d805f1eda0df4197884889470a0c41f80d50db602f405d805f09461f8c7738145084630a417d830106fa3db23f1c28310821f8a41fc05f00b63a5c2118e9489470a0c06a86db015e128c43d883f10f921ee36d80bd0176017c43d8ee7028a41a46148f6d05f60df243dc05f00b639c241fc28301aa1b6c05e80bb00be016c1c18f6d06fa0bec3d88c29028e3a5a251c6d70946230a027c00b00be016c02c88b3009e38443258e0f1b5208f46ea81cd0ac61b6c36b82431b9637a40a180db109236b41c1883f094621ea6d6c05900be02f405d8dff065e0df2027c8b300b236bc70b8481047a375c2b1805d00b237840e6805b1b5a02f405d804f0db6090c6e78ded0326036c141883f1c060df417d821522022104866483f8506064c02783010706085441f905e9b5f22cc02c805b082e36ac2b186db048637346f58143109202f405d805910fa0e0c197837d1c0122ce02f80591be637e420b8df6915309a4828489d8c1a1b3a1bcc05f00b60de2437c69d2162446240dcee108323b8a333c65f05dd002e00588a88c97017c02e8f251bba3c8a257c6ad0cce206a005c54b095e002c02f80590c96383a423c67f0ce613d2325c4af001646cc05f80bd0176017402d8059184e377c6d58e170a0e13ec6d7889d116646d42cf86a91c3221bc31e864d2322192c8bd44af8016211c20d84af1b7d385614490689c0b090c7a04dbfa3662322423d1b31b7e141c27d8509113a211c08991b510ca1aa4347886f1bc7076488c4dbf8016017c7c44daf8a0e13ec44e86a52369230636c917a907b1db41784555805e4252257c5550d65128620a8f508017017c02c800b094237cc2118f568943230421191b91182107c211800b094212bc207884900be008c00b8f811dce36bc41e83e89b5f016c02f8e970326017479280210b0a165478180311896073437a86f721361c4c3de812f03da03a418082671d663f247b7483d80be0174792805b1d2e02f405d91b50d5220f419f837d1edd2306005805f00b223042a98dca9183002c02c805f1c2121b629285488e97184c313c09b08f5002e256800b082e46cc46086b3103a1bac460400b895e129c25084170832002c36c864d095a189c3a5886d00ba01646f0486d898e144c02c886d0a4a386c6d78e1290db02f405d805f00b6016470e84f90b3e1aa4352837d1c0a21b26d7c3a3212e311c21c474b895a12bc25084170832002c36c864d0c4e32fc05d80bd00ba016c02c8dad1bc23ae46de86a906060df47014627817e02ec02e805b00b2013c01185491bc636bc70e828b0b3e47146df807f03321c5c8b3874b0c4e17a422c90971c29471605f80bb0a92016402e8de31c3a167c02f805b238a38148e384f90d521a9443651c780be017402d86750cfe1a0c2df832110d9471600f80bb06ae05f2005c00b00b2104420c84171c1941ce1d184388b270664839400b8046005c207800b0bae0fa2005c40f0b261a5400586ce907b013c1808289107a3f2a005c0bf0176016435f8549001542b685686b28b27008c00b860b0b260f9a8e1cf4f1be5187e00980070c3d47061669140a37f159c2c34f4f8832107c7a751bd8dea41ec1f951bb8c221b3a8dcc05f00b6106474b81411dcd46de35091b49bbb017c02e8059082e108c6ee51b19ad2398a395c72b05553ae605f80bb00be016c8d885489cf339e46eb81411d7146d602f805b097e13d28d9d04b017e02ec02f805b0a921a848d8c4c709e946be6fc81431b4d381602d80591b5e0c0470251ad886a11928d5c1411d9546a6308820b1ac7358c17c51a78df61e7c20c83f300120192373c6e7042d46961cf841307e5468e0e691a18516085a8cfc4df024520ee258883b0f6d467601d80df00f5466e7ee840ca333126c206463f817202dc31f519788da46561d384508a47148c0be519389920ed4342519185f60c041bf8e00a31f1104634518d87c201242cb518b837a1e3435951898bee1a128c2c09b2303184c23b45f7892e17dc1da84528faf1e143eb517f811e06328bec81d0fda161a8bdc6c10d9d45e625f86a90d0945ce351917186621aea8b7c3c322db15a42c3516b8d5213ca877c65d0cbe43ba8b4c3c10b0d458e8b187530b12196c331901522cb408417651638ee2208c176865f2029457e0c68043014145762248478a2b71e1c3f95159810a455e371875908d1455635484ee9aab40343d18d5505dd4546365844308ed1ea63fc87a8a29b18642b785ec843b006410e480f8f46203a8a4c5690b1235a66b487f49cff39fc78283011e59451e3448507192d450e8158fad1cc5450634f856f1f6544fe2548644a27b159c3458fb2a27301e40a85135878a161a897c79709a944ae3449129a032))))) (q (q (q (ReplayFast.packedGroup 6 0x99405e802aa3a3178c1f451cfa3162f721ebc3d708f547365e28aa709fa20fe166883f1f3d46e61ef914b841a165a00bc55d002d421e80682eea097462c3478cb115a94026344868d14713f2e1ef847a9d33462c5dd4cc18d1e06164198d2b201a198c177416f80a63f2a00bc16f002e0612649c68d03b132463718785229a296a562ccb710c50d4636186e30f061e141a84861801621820ecc1d905e125b68c58b8c912f13ec27e8b34912b13ec27e8b408b230f0c2c542cf859e141c6484017802e25c4220896d112e11ec29384450d7e22542c88ac5215e1944614c59504fd2b1656282b907252b163648c291587080c13f45918d92429c13280bd051e00ac13f80f90b21241e0db8906912b25c41f48c651129005e128817308f6149c222801707aa0f7c015805b09e1005e23d8441088a005c128817308f611141eb904b0055005e1f48017009a212c0b84a33837212b42ac48638372060a0c2c1850a4e1afc43149718036006413280c102e925b605b80b504ca00940ba496b81da04924b0c1b9161d225621384f6830b05bc2938441088a1afc0b982510d9e06140b8802b08f60134425c2bb04fd06163348c9282df054c2208445010611b404c809302de06140b88a4f0d1e2254347914b109522566588ac2909732c44b54171849a05c406341859096452c44a416f84f2054c0b7818514761a3c6588ac8913333042a685531989225e14b9087034e007c063486398ca25b2427c68f19622b12426ca33146e0a56345918a830b10c40b9825100562264431868f2316225c43e859682df09e404181530d7e213434985970d9e05bc0c2868d2296213a0c2c59703c605cc43e802a82df078c33986810aca1a4c29381530d7e10c443e802b02e603cc0b78e9920460a54804868d1a560612426c083109a25824b7c66505dd25b6367866909e5213e6588970909b1a340a98431109a452c658896f231625b2426c68d02a610c41268171018e213c8a5884d231715a4695484f909e452e3468d809927016c02f84f892c31a3404181530d7e0494012801f02e603cc0b780f92046099414a914b201228443618737192625820c2c95f141a06e40c250098daa29948c59008830b06144af51a78d3a27fa1a8c5f30cc615a41a88a02a3171a7434c832113fd452e34686cf0d2219a48a550af8d421b72804c68d0daa42bc8045179837206128a5c321215e2994858d019103a363e7cf89fe998333042a88d8ea15f13f4532509189f613f450f5009992e299241dc0d710753f3e285918a92cb08144b24add81ae2b7228ac0d70a293eee06b91a69f63131c6894e1d81ba3f3a28cc0d30a310d861448360855f035c157408b806a022a651c69522f1326e01890909583034456047d181b61f423e7c0d90f9d10e623f843890db06a44364c9983521faa2ddc0e11c390a7614e85ba900306bc4004c8f80fe1af435f808119363fdc64c914f191e452c65186790ce242ba7d4c6bf0d8205ec01386bd02f2030c22c81a700d534763448fba98bf180c68e40fb835203ea457c6d31aed0d0e1a190b4914f06a462f48598bf24022429c2951f61119e8e488b9014109be7d4826e84db119c300826d0c0622bc433860710b2079c429489b808a0842429c07d216221623adc5cb0bc61032233c86704da119c429845b0d1e1d6c44d88a69173006c00e88ad84be0314229489b90ce09b444d461f8b3e187a44dd1b908cd215e330851e90ab05ac296475b88ce1a3c42b446790a6020403e88b910aa182445681e704de1d6c3c3846707720f14618889aa39701fc65051c9816e02e412f802908a5471e24e91c58532031a8dcc68f0102172c45b91918ade34aa857c59f0b7e22da453c6150dc602043c285f30ade171c45b48578c22183485788ae90ab22e4306885684db219c34787f90d96219c429826d192a158c42a48a58d96158a0c2ccb70309215603e88a70c0e180c42a91911149468680682f0993b05ac79e426d90a609b43798c9d10b6184445846f38d1e1bca136c68f010217c4040807d1f5209b43218cca90a7214c3078892911f3ea4136485391621a3c8d088530c0e184c44751a180fa46460f390b184de1d7434786c290a71a3c4298605216145f616f8318a16342bc42b488f911e42be3798c9ca12f20143ae826ca12b00341f946e785b20d6a31cc497053217ec31c461f8c3e1b9a834c1af0a91417e024812496c7398c2c4856916c540c659e86191685400e35484e906392d965c883c516c9018e01780628a471634407864681f703ec2914fc9839a0a2410a4c6d81be31b27d9c03d01d6052c08f4f3d898214aa093c1a9024d3c9634288091e4715f40154f038db2194a21cc3a108ba10e2771c5ad2331076e0ed900280c7032c81880629dc303ec293817c9d33428c34285fd04c921b624a886c9d2f18142bf84470bfd227636b889c9d2b00741d3919305ae467a62cc0eb0612316231bc1ab06f918d631a80c50c6d387613a8e15808e0272702c041085a01ea6eec69b1bb937a61668fb29bbb159c8be90149baf167c8d04dd58d4a179a420c4bb09a91f9e3a682148ab31f9c2ac47eb8a4a05da3a3c4bb1081021e13481cd05061fac04383810e0a1d1c8809091042a0bac17d8346810f09a40434dc9854e0e226dfc19f1c2936be6e48dcd0822372a3d8c3010f61) (ReplayFast.packedGroup 6 0x2e1c4cd4a518862178469c8a5292bb2b2c218895d1986257a4aec68d0be234ac8c586170aca2574528816b0ceb16fc33a852a915b0d4445688b902fe0492137c08504dd294e56586c1086232fc2938cc109de19a435286cf0dae2d5c5da8a53177922b601280271159355e0428d56a1df15a489a50c98e221e5c8f1504b8f2e136a658c3b50b050d462eb83509943054c65f4c918dae45ea0b9c4cf02e614aa5c3c4c71d31294e1e28ddc94a3294c8c88a5086a3005c565843106a2131c6488b87052a2e625c3c68f170e464474c8b849923131c1a8868f002e2b2c2188c91052a328427786690d4245ec36b8cb1078a3c0e36187110ee61e5c4b7c96f09b132c65b584fd16ad32868f7829519420f143478d6e994330a45b54c91898e0d4400b8acb0862324427786690d421a948bd86d719422f5427e8bb499431a3c8c88bd1222a2eca648d1ef192230a45ea4c918d1e34ac38886610f2e135a614d0ef22452b36253846295970eb42498452957315a486f4a3f859a459248ac29f0ca519460dc81b5126d05c60b880231fee1a5425f8bf909de137c48a86710d421a9423681d50bce1b3c328827e92e320f4356491589be13dc1ee83a701d600aa483c90712e5234e283850b1229189e061837c859f06e4469424b81da092c01542c383ca3f6a125c3a709bd05c634a86bf09821114220852b02e24584167809b02d20594367811723a6092c85182c323c2157485742cf898214ac0b8844512e20b3c1ed80ed23a647940f18596859f130429580ed0c4e13042958171147e25c48198153088a1afc34a843123a6428c34c904b0aba0b3a51fc4c10a5605c451f4627898214ac0b88445147e189a552c7ff0f4645b2313c9710862189c0f181d51a4e297c8ec82950d12295a521c6890d16295a51fc4c10a5625c422286a1098214ac35f86952146189e07691d2859f2f145f58627059e2b62444c6951af5189e3478cb1157105c62208445086205c42609033236e189c443c3db09bd219600588888c4f189c432918b00162212432c00b110d189e344868f10c905c60b9825102e200ac04983dd08f50266061813c802f005c04c809b0c4e28045178a3782fa0632517c025004e09940628458940303040618acc92db0a5c0d3837a909f009c00e8122909b40ac52d46278132005c313465989fa1aca313c84f0c4e1a3c2188659109a25b232cc84d109e189c218865914021a3c2f986630edd1966347865892b70b34176484f9732189c04d843112b62eb2426c25101362134011c023109d281634886d30d9d252e4a591f51549256e347882d0fa6256a501c4c900552136426874a9403026c21888030f32256e64381530319215e34e90148c4f09441a8809b0c4e0f3c426884f817e1162426c3cf07be00ac0b3818c86a310c4426868d1e0502662188351198202623c0c6a50b7d19668c58ba6813302641a88659134610c456c815719421e043cc8c87109d196600b809906a22b2c32bc68f219117163cb87f286a3026400b843106a22804517895b146e055c2e286570cb217cc3eb851e8b8b20b469587d310ad0d4600b809906a2175c2188a5f0b8e1a346488a6286a310c4426868d105a1f4c2e2918b06a2280c51f815712b917165028a4312be055c6434099813210c42e2868f18522e7c5cc90191a56207432d90149d331a942774c298b8a1a3c00b80991d3210c46148185239d47d609b84f6965b13f42808b2ca39f3fdc5d691cf0b8e2f828e7c69b0d6240544a7881d0eda13dc88c8137154d44c637884d698531a3c2188beb106634ac80690130aca198433191308b8b28ec2188c2901323a648048a6514be298c64890191a56207432d85c514421404356513185da13640f283b90b2d3a6604c801708621574898868f23ea25b4681c68f1d321a3c8e78d2b106613f43308d02a3eb2e645e2868f17d613f485f8bac9a731a3c8c590191a5634e44cb4667a03220cc40e900d0cce405269cc65b103a34e28f4d19308b11ad63308d2a8133005c35a80bf087e176c1288ff723d211ec04c802b099647ba8f6ccb7031147a621883b923da47a4347896d0d1e462c3e18ba6a3db297c5cc83b923d947ce3cb84d8a3e3159c87351ed8d1e2eb43e1c4bb0f861362561c2b9158537a625d8de88d6b005c35a91eca3df1a8427746b59fee11641d986b509dd47b6348917aa3ab47546b651e9909a1a348ec51d18d421a12614c017185247a241ec83d103935fe01582e71a97132c3424c29887e030c05f82bd185133862b48d7f22dd30a667082511fee30a423d809900560b9c126896b06b60df426581391a95353e6a7881c985311b4614827f009a47428f5c23f01c9299e06e8a66a107420c6fc4d798d2235e28f4c01708b2479e013801d0249158636b8560a2634024781d1d914bd338612686d905823c0c22c8023074e44c423d82c11e061b0404980c719c20db4337835aa2630d5c1cc4f03892e3c0a00bd131002d47960ea820d23a5412e347904aa3c713f426d5131813606346618441088a05a40b2809b226209fc8b082bb0e0544c60ea9130a3c3099406381d523bf0afc13f51318402474a6cac6911b29407e650901f226135fe6bf85f2858700840ea82c304fd005e00b8cbea3bb18645c951db83aa165a8ecd18b14b1475e15c827ea3ab2fa42568b42a3a7)) (q (ReplayFast.packedGroup 6 0x268c3478ca116192ce688a8b9895d312ac6b6499b998605ce00b80451fee05cc4cd86930d82183c3678ae90daa2faa574cff70d1e10c436e8b99175a20b43e98c8702a62ba48f74b33854e191a0b9c045178a2ccc218868f17322eb427e882d192e1f4c0b94b33802e1aac34986c10dba1b3c3078d0295d319fc34183b30f8e115c307859694971a3c513d01b071126fe360802b05ca3c92443c97f0f52267a022c0450982221c26f83b9132b2f5c02789ea910f005c0228c9d098214ac0a9868f0862221c6ee899507720f644df87a916d926fe5b489e7133e2ce459f49959b1a0112443c4c1110d01160228ff7097e26524d6c3a708ad266e22b83b3132b47bc5f5495f897e47ba0b9c65d12ae147c0a9895c808b2f14022817292af1a7455341739fee30c41dc83a708ae0f4c25f90ad1d322cca0b8c60f00461a042bb83b51ff2116407680c3244205da022d21707b6137c1ed860f08f6008c33f8597008a07dc7ce4017802e05cc90e4017a23a297c00b89570c16175c0b849578d1e175c88e801702e63fdc5eb89eb1066079c806895b154e12fc8aa41738ac205ca399c1e714a105ce2f08017098214ac0a98c9d223a1a54399817311821834304895712be289c4d68a432405255e3478695118218243068c9d1336265469c89569337130429581530d2a23043068b6d13d602143478d8082e7005c260852b02a6327488e817314ba28344af92011495218e306917a82e7005c3998863098205cc26f804b074e114c1288fdc90c7005c88e8c9d098214ac0a987330d1e37744318b6b13422c2c8bc89e890c7005c88e84c1193a14ac0a987330d1e175c6ee8acb09be0ee44318e991335218e65b8863030e2ba404289be996f1a3c65b4ddd96ae263c90189da9673129c8ac499b933637744ca4733a23a005c90f84c1193a40cc5e284c10a56054c3994b338a0e2ccc6ee8b388e672c345f589a31686141c359881d0e66218a90ac6c1242944762f0911c90f3079c43c476f8d1e1dba915c68b170d47fe0f39204a23b47fc88e522983ce27c2913c1e71171447621885d722394896353857d0d09488e02180e10139488608b802b074e48660c5847a9ff33fe41ad51ff802e47fc2eb921914b1487e34a860b1181487690b8016a4370f6c61851ff802e47fc90cc6891a2f20cc3d18569097e345a90bc457074e0ecc26f51ff802e10c42eb91fea42b0b7c65151ff8d1220cc80686c123fe0b7c65185651a55484e26f83b920f948467d686aca41f130426f920d874e482e02583e6a413448c34d8bc096cf1a6c5b35179810a45e2903c6a50d094816178858aa4071c440428735030d345e68b8586a4031a2456251ffa2322a8200bc5e1002d44be34886c105be1a8c3424fb1a3b6097a376c6ed2029005e00b8b9f002e44bc7d8507da0fa45b2897c5cb0d1e2e4c34d86ae9f63005c51d47f3878645bc89787f2830b1a3480c4017830a005c306860b1a0711540628fb108ad005e2f08016962f0f141e18b16802f158468180170bae47fa8edc57723b547fe5eb91f78d1a297c4f58beb23ee2f128b2c77322c9005e2eb81851a062f5c00b8bad17d62f145b684bb09fa47f61e290ba9a0717842b08d02a3f701341f44d038bae340a8fcc3bf09f6474e25d90ba895f0b342574675844a19d28a3d1d30f8a1352681c4311a06451a8fbc4fd0c3b079c30e51658cbe0bb28a3c29514b1447614a8bdca0971f143c28c889f6300a412f4a938d1a2ec45e58b49097613ec85e4a4989fa2a4a4cec431052922e6166868f10f11f263e484da830b0614306860b198605cc45c81248be7412c3f945f18d1a3c0a2eac1e70ba7159c34d8fae86a313f452441858ac20d442e98351030a175421885f10d1e2e645c18b9f164e1b8c8a387850cb617ca2f8c18514750d461a881850b810bc688e82f08b8328ec8b28b98830b15847d885d3030915660de8558830b0d442f88fb121c206144d385c1133943860b5852b0cfe1a0c3e3859708da06320c2c56103092cb6353831c830b3ec434988c1030a2cb42e98b12965b43840c28fb10baa1a348fb85d30d821b0c3b99119165a2a5a8fbc68d19412cb616f8b2ca1c306147d885d314c92cb634990e0830b3ec421891f7185217540c28b2ca3ef47dc7d850e1898e455435490e11b0547de3468833103e293c27e902b0b82296a8ecc6a921c147363d1916ea1771a3485d4a3f947e3e7a7d8c35123b247dc7d8868d239a34e43608d7913d147363608d7917a93ec67d88561239947d60ed91f49f63445461485050ac23ec449d51f7a3b210c40c2c68d0309328636187371942218a8fac32b22f9476652f868d0862476288fd11f12b547ce0f382cd2291479634f91e18d161aba8e9c75322d9473e8ad916ca3231a6c80a518b9476459634789d5171a44860f38ab8933b1a344ce89930d3644826b5c1e712b534e60f381d89983079c1784bb58d4a43825c3c56921cd26163d18586915b1a348c545f186a2175c2f888ad130a330c4c3498588620a54233898514a705ac0c64a519ad61b0a4aec2df06d20d6a33ac6a722f917c61a885d703b62b2c21885e1115a257434685f113422dac5ea816b078a14ac38884b923e517c68c58d2b0be2265c2b2856f0c2e05ac33a8bd092bb22b41a885d703b62b2c4ae8cc314a225fc4ca83c51bba) (q (ReplayFast.packedGroup 6 0x285624a845293f312ac7cc49f7859a1dba4f9c32f205d268e41f8a908d6b141461444d58bba13521c4c1bd0711135601189a3008a267c50a86b513e628ac50f8a39148a297425d843509a927ce4d18023008a285435a899f201227dc4f989f5a0d627e24f9d00913ea286483589f2943312ec1df84d5108210d43cb90cf13f927ee25d8b7d09a927d683589f493ef268c0228a15133e40244178f9f13ed1ad64cf8a25143227ec5268a310d6a28f2511c4bb086a285e27d84d5877e129c26a84630eb21f1235ac3bf0d3a285a28dc43508c6153435a851a942f341c42048ed91da2f2a50ac0451346267c0118a9320120b7c360871120321e5c40e9109148a288c50b83bf205642ec50a8a4096fb10d452f4a93808a28ea4d1c9a3008a2a4c5cf473586d21cd25b5c4bb1f452da600d802907c9285625c8b3a9347008c4d18a1496af197485d4b3b8d26476250ac0450d1e2c9c5c190190a0e449a4d1c68f0cb34064476881d0cb123b65988ba511da14048e948ed96b60efc598489596ae261a43ec4fd0a02141448943d58d3a1a6c54540238bba26541ea900702e201140118cc3098e463c2a3852f088a15dc476836b071a031c60a801f00b205440914023932a0f544ae80450b8e225401183b910fa29945d889a30976285485d487d8496245c356881d0f82478c4208ba48047183c2bb89e70b2e008c3e3823d0476216443e8392959b3fdc277487d86d60db443e4895973e171c5b58a3a87ab0f542bbc60f012e3f2a1eac16b132a01142bb8357159a0ee41ea85c702e622544cf8a3b14ca363c40e87c11082291a44ac68f16d22e7c4d18bb1097642ec50984fb112a0b348a08b3a93471a3c54b8bbf134647045e14b6996d6245c5b44b6b967e2da6125912296af13fc2818b2e967f2e0c2838b2696732e0c285892e959b183c2cb8a5b847a08ec1c94a1589f62d22509ca9709f629f248bc4fd0a022cc2378c6f109a921f68168473087e031a2bbc16702c605ac2bb85751fba21f448b49e78d0215dc7fc49db9986131c2a389db0d5236424edc6c10d0a3ae442c48ed86b60b9447649d18d36296a4d1cba309762e024cfc99f143e293427d8a38933f267c84885071429267e50c85011461266e543850114f126560b885d70db9261e49f891909f624b24afc02104ae031a476c95f122d092e34e869b1545008e0118472808b30c402283d107c212fc8db86a10b9a245a022c119186201142608c9d02d614bc24a824a817f12ac2568a12808b011461883d9017e043452789871442141c28488ec930f25ec53240bf98620f841e882df097e1aa490a85cd1ff2245c0b180bf10f925fe2b786190bdd25ee34490b090fb152443e495f817a097a4a5c85906b5245e42c802b117b059c7fc48a191423ddc2a98edc9143153c2a68ed891233b6c7ba85511ef5216617282e7005502667fb8455013213e240fc8590d091fe641687d31f451766347865f192d011602284c102d614bc64e849509be092e1ed83a708a5011602290010bb21a3c125881f18622ec45f583b907b21fe448b424b808a092c80085310d1e2d6c5d28bc5086a1ad47db45d998620f841e884bf0d4246cc082802b0b9b1a4c36082e50aee1a12125c24b103e30c42ec8bb1114217322ecc68f07b20f6c1dc86c10dc61d6445e89170bb2252c1ed88910b99245e5b98b49086a2b3245ec8bd0b9a2faa40fcc310d1e20cc40f83d9122e1aca4a5c4350f52118c2538b46922f142c283810d1235221e28485588f87142c283810d122d1cd6354917c84971a3c3608bc5174a30c41dc83db07b22d6c59886e3106610d43ac881f08c612a45e485d9179604344a0850d24123e7c1258a988bb318246bc45cd87c20f641e886930d8212fc4af81050b9a1a8401582e50d0917362bb85712335092e2b89214808b011424a886d0a92062606081af201d0116175804482e31a4c307917a808b32747fb895f002e01140c4824b0d1e1b8c36188330f0a1dcc40f8c9d1fee005c21885cd229a05c422a84570186009c1d9810d027a44646d68aa282e3183c1ed81710b2e07944ad85c7154517365558bed1a3a04344a9424b993a3fdc4af824b0d261b0436e86cf0c1e115c1da92148313005c64e818904963fdc4af868f1066207c5e588571531092e68183db0c1e008c4ae8fb1018a095c22c801d0766092a0c4cc9d1fee257c34986c10dba1b3c307921682e70da435491f4808b01140b98b99031227ac3478bd703ce0f0c5a188330f46398c5f085cd23ed06264ca81738e6a05cc1d383b9008a1a3c00b84310f862b2c22b8887130e062434790c90bb1221e4ed898f1aae2d5a3e1c173077201141ea87c317320ee43478d7316851f0e3478f0316f91cd60b983a7008a005c3e1860f21c21cd4349860f22f60f541dc8be91732221c36a889523a62eb2443c3d5161a27ac34782a723a91cd60228173074e1f0c34787348f87330c22b473596fa0ee430790e10f862e820b9c99b002e2f140b98acb0e6a06222eccacb0d1e10c438887870bb2252c26391ee8bb326844bf8887077e17644bd494b93d22dac255808508c91cd6347843113d6268c59c8b6c83131a3c4f3899f16d202144198711201a1cd40c481b72232252a4c3cb9513a22d2c4c38b3989560214665417382e6183c5e2899b008a1b0459c8beb1b2a) (ReplayFast.packedGroup 6 0x21060b587c70df20c9416c816b1482062466144d79422275c50c817109ad1efe264857b240d135e16c8beb17623fd43e381e5021625544208b7302a6062c51387c50f7e1d4c3e9858b09ae321a50cc2d91431275e50889d702e21a2c5528a44957313247ef4aa585b21a5c0b586e70f8e1be418784c71741275e0b88a1113ae1a2c522cbb10e221e5c513c10b221625524ebc2d902d61b9c520835d031214b4218868b052a275a0edc36906461aa40ed4a1982d61f1c7fa4a1182e22e7a4fdc4fd13eb1a2c894461d8d1618744fa45898f46322c32d858893f312ec27e913093df1a2c416874f1829275e58590190f160e1c0de810b129925a65528c1492470c940ed44af8d3a12ba45ec6ad1f5a3ed2456c3c507862c620b8c8ad02e2008c5dd48ad915a05c45e248ad8d1605c445688bd1a2e273a45ec68b0dc61d4c8b788bc915b22b40b88b7d03ce293a0edc1db22f922f62f289c4915b1a2c50c8ab88faf009445e46598d1641922efc44502122162232c465179105c60b88341868242d22acc04912d1135e1dc843108e905c60118be109ae05c45818ba70ab22d845eb8a590d1e19645ed85df166e288c5228b8d021a251232cca590d1e406440689f913c515665d3810b0232275c5c641718cb2248c26b865902e21f5c34586e30ea6284445689ef0bbe15644e58a2313a922b63eb84d70cb205c45f0868b0dc61d4c5088435115a355c2ef855913f62c9c0f383c10b1528465168b6d16e227340f385df0b16156458e893187862d42491c5e117d11f5e5f081710fad15663458d1682e3196426b89230ab2046408589311422254c4a7892f0bbe05c2508c1190d1620cc8098ccb0bbe29145a18b27086a22b2498c5e116e11566491810b0cb2135c5f08119175e2d4c49a8b770bbe15642538b2a9247042c26b8be11261196626b8be10cb2248c508868b144e27344f584350f520ee41e28c3113a9289e34582a7144e2ba45b64a278d1644843458a2d086a1ea445683b9186228ea508cbe10cb21f5e3eb89d892471a2c5768af5161a10d43d488ad077230c4578465989ae2f84508811902161a2c5138659139a27ac471884113a9196680c878b1b9206f4491894f0cb224ba513c10b144d2846085893182322bb457a8b0d121e2bc4420c4ff1081135e01186c11852135c5ed84d7004624c45ba8a59142227dc5504b759262135c0118b031497278c4a28a59054e06f4525493189ae008c5f0810b02322c0c4988b8d0216275e3468d03128924c64eb893116ea06f43468d0689af1b046148be109ae355e3458baf13de2fa43888797199644845314ccb821604644a9910b1739284635082df0666076c81745c183ce30c41dc8fda89af1a2c0118a1109ae04342e089eb13aa1b8c3a9916f0bca272a2e0c10d02161a2c36186e30eba1d4c2e08ccb03ce3e4a665ca5f22de179451047d79996291a26bca110d162f846ab84d711c620cc80987d713962fe488589d489af135c508868b20321e2c1c4894f224223ba1c4c2a70711135e5f08a111aae046426b88e30232275427f81bd067a3b4226bc68b203220b43c587d31b9206f449784bb09ae40940a9818d0106223a26bc68b1066404c2a784d69aaf1a2c513c9d9126a0a9c5134d07a0321e2c6e44a118d1627045868d0702162842683cbe115ea2c344e0868b1a0e28468908a109a0f243c08c8af10d16340e4199013221528660f28a1899971a2c8908bac99431a2c80c4c298c1635e260ac5690bdd2f86348816b17c21a8466184c70a8e15142978ba108a60b7c00e8a31016e02840c64be182d61a4435084c70a5e46cc2228ba110b2025c0c64ba18d8242847fc4b9586661aea447c2a7111d29ee08b83cd10b1289e0de8a26949b1a3c69c4a1b906640343d182ed0cc616220acc1590c91221e1538f99149a0e123ebc4ad110d17b664387d70bd9171626c85c522d9271e8e688328e6729ec4e387331435210621a83c5209621025bec68b1571286619e86f893cf13cc27a84990a91118e254846293b7063440fc043024505c64918a2312350116360881e8047008c022816b13ce0b6437381150f8e3fe437c8029143205c41c689da9433011416c816b0dce0a5c7fc8b7d198628640c4837c93b71a4c4ed4b7d82d61b041b6915f01724724140885496d714245924a4d8dde1e3a32cc2a70cb1156634684ff0ab101162ee80448cb320b410787d306ba19645b5499585b240ea26ac49508a901162ed84d505b240ec02248ed89921a1232cc1530dcd01162ed8995008a19645c186590bb623b232cc0450bb613545be8659175a29345b646598bb619645a98bb116560efc2838b5796ae42da32cc68d0bb62e54511865916e52e56346865916912df65a88b9f164e2bc42538689110e2a4e085892e942f0a9c40849fb947627ec50b8a1a93f713ec4fd4a17886a12ec50b8a20949b47e45a14a45894e221a520cd9106b5289630c8b3288cb18645e040238bb6008c5328465008a008c88a8a3a90df1b2c1cd4465949e008e01184d50bae21bc5e5868f02d61c443c38bed16e612ac0c684c7010614bc218846490df1354512886f02d625740229115147b1a3c419900d22322a3a437c4d502d628944ae886f1531289601184d5198605ac0c48a2522be02dc518c37d201d28960b582df1ff2286626386a90b99)))) (q (q (ReplayFast.packedGroup 6 0x41fa475c5e5149a1a2c4e38a2090bb23e45cc485592aa140c5a447d782320b6401188550aba2e7c29887c31482054c475868b0a3a2ec22ecc9f123e62ab228dc5d9215a26d43eb851b0d06045c2ec82df021a137c17386770d1627f442e83e7144f0e94508c4f5180a13ba42ec68309be0b7c08b83cb10ba21624fec3d310c229ea4bdc18b11b91f5e2ec90ad0fad213634e8aaa8faf17644da851b12f6297c2b487d70d2a1b0408b84bf0d52137c8da83b91e4a161c7d6884c93e70f4c81984c30ac61b2c4f9847292f717644da897a93eb0ee461849f39fae15724f7c16b0a5d17664da85d90a362fac25f84df14ca0ee4914920493db02dc05a837c93b7117441d4523854e148a4dac1190a3526ae12586ac93470cd467945898b1220ca28dc9f50a35257e26b82f8926713248c983b6908b23ac0114173878a05ca399cd2d0045146e28d8733004623ac16f82d90d16211485f8bb092471b2c239484593a628e49138a8c8bbf0b64173868302d614bc2ef89da8e67008c16f82d911d621142f287331731211601182df11d60b6416585e51172248c42284bb12be451c1e189ca908b21144ec4923948e12ec8a383c3144122e651d914903ce2752399cbad09761cca422c1e7108a079c45c8a7691f328ec8f98a8e91d714ec661451b8bb2146a473c9ed03ce298228dc51b0046239636d85628a372e7c473851b176123762ae85630a821b2c36491e908ed234e452847291773ff478047338d1642ec1e1873290f30cc4457485580460cf44574845878626aa41fc22d06391f0e0b181888d63008c0b5835b052e008429f8855031a10c404190971911176601181db8da6158a010c02302d63fe48038021018e110429e885482e70f0c58d41718c3227ba011c1db00462eec0b986770d0605c40ed80230bb2043435888d309be46d408b83cb10b11ac6011817305be0b640b881db0f851766011817305be0b640b881db10f105ce2ec8173107e008c358817103b60434422850b11f227dc47548458046076c0b887c3107f0464358c5d902e605c40ed802310f2076c0118aa102e21a7401181db0bb2289c0858b8d174e1ac44a247c38f8629622ecc17103b6008c2ec82d905be21e408688448bb305c40ed80230bb2043441f88bb0a16251245dcb0314b2292c8918bdb0d36172c5e9484594b21f0c4fb850b11f120fe08c85d982e2076c011851b108a21e441f86a914b22e345d385d9224643c434d894513e62f4a43cca59107e1f0a422c6890e221e5c085884509fa142c4934845971a44245d3483f89fa2e323e1c83f15410b964fb8a9e82e3076c0b8802317b9076e0ed8a4d05ca277a0edc2e503b60b6452742e583b60b9c172868302e221e44d188dd09be043408b88bb0f86142c1e5884510b122ee45d894d005614241e58b4091bb076c43c88dd11ca237443c8171149a27a246ec87903b60b640b888dd14b9239616f89eb03ce28fc55348dd85be23744fe487983b60b7c1658683124623944d1887913721a7490948e59246076c16c82e705ca19dc341893311ca248c0ed82df05b226d24fdc3cd202d026626a8098936b1a2c85848e5821a141c28591b509be239408b83cb0055268e49189a313f627524d1c93303b6257e16588789267076c16c892305be291427e8a3a90bb41ac42e492383b60b2c3b781db05b2248a43cc68b10f123a63528685095f15ec79141db83b612bc3458d3913bd22f60b5835a8a3722f430e44af83b623a4257851b03b62e0c527850502162502257c4af03b623a608c8a4e895f12bc0ed8b8311cf12ec34590bc895f076c52784af1749146e50881db92be23a4285851b03b62934420c10d11c5170639f87408a37210452f895f11d2142c28385c110821a2c0ed810d097e239426f871117f20ee43c387990a36239a474c9f512bd2376345906a8b83257c2e08a2703b6043425f88e91346142c26f88dd12660ee48ff49a38b8205cc47485c1144e268c4af48e9908217045138a468b83076c25f85c10d521a545d0816b108223a452689d891d312fc3548695174205ac52348bd82d6131c661835b1ff214bc2a3854506e600840148c7d08a518760b588bd198517064af81db0c3a043447485c1136a237434e850b224526ae6b4858a8c3b076c4af8841021a1874474cc9d02d622f230ec9ab11d2142c30e495f82e22104532868b106648a48d0492382e2299245ec5471481210608c81da89af07d4102802a895f05ac7fc895f1081076e26b8923117a076c5528173095e27ac4fccaa7244e297a257c4fd0d1215a4257912112f512be4ec84bb0d1226c425789b883b722f449184d7154a076c08589f9175a255c358894e93f3076c2b489f915221a745498fae954b289c49148bd9246135c0118b9923162e6408581db125e2a3c285869d117a2a4e0f28ff49247135c3448cdf1245291634486c30ee6406440e8d8f107e33044dc49238d122bc44ea90190d8620743b989231476079c9138f9b23222a3c2858b93125e1a944f9c22513e5248e3449019103a1e2c5228a8f02161aa449781bd070e0d744914a459a3a2a4a26bc1710046135c5ee4a2782d63fe44afc16b00520d6c1b68cc3098e1514297895f200e114a26bc17113e205c45f5817109ae1a2c8908a6494331aa44f94a1182e22f2a26bc17109ae2f2a4ebc60b08f5) (ReplayFast.packedGroup 6 0x12542929194a00312548ca4d8f832605046c74ffd8a2605da7f9c3ab07cd3f9614290749cd706547354fdd8e2a071a604c0eb18113f2e1d1848707e93f0601780649f6f00647db434f85aa0d3a7ddc1a902e93ede01383e69f6300a401382e910113ebe78683011e891ca6394870a9563181c50248a181b62ac2448c8a111212ece01e8ff2970b00f4091497997662e1427e8bd091af235c57e890f036e25e246bc8d7132606d44a048d7837a06e446b4bf7882e2fda50ac3a714293eb68ce82489f3711242974f99826e0542395c0d50e56019a7bdc04d04213dde07f802a8b131a2c2c44f258d7e35e24eec49508a1237e341867709e5236e79288df09fa236a470c9d313ba13fc4704f258a1614144e7480f8c8a203c2c34ca199422072791cf9d09bd3c0e10383229dbb113c2944eb9899613d2191c32318493ab63c28c14959b3f5c56648c1809a2a32248c60d11811226244848309223e3274cc259049a008a74ac18b02ed387602890a89bd316cc60e476981ba0aac259873f0ed1377624091a49b93121c1d183f283c7098412e81e30bfd36b62a781970a31074e2fd81d29b2b3c4c1808f4a9b27035403347ef891e07343f74d918bf6114a6c7c0d3037e43fc0324d81867e05426b9c69b1a4129463448a509adf1a04339831c9ad337642cf8df29aaf3f940334d4b89023eea69cc2871c39318604d8c609a4f184c8dc4d1d8bf643d268bc60f1a4d022e067808a9a0718148ae4a438d1e290a53dc6c114f52e5635186d31729337e1d98e94810f032c0434305832e0c123f7c59f0fde375a665c41f00660192639c1411f7610647f387bd00220014639459380fe164a648cc9100450afe3468d6e85670afc15980c6998700f403d4c9d80960f923c6c78d2029325e04791de99170304061863a98fb360c2394c69827230a627a8a5d09e5300609c831c93f3261c4fc4be9861e1a125f0c0fd00552f1606f80a0975b06bc1bd499b8a5214bc63481a9018d21064cd8840975706340769036972f012c0914a4b94962c4a5c3c02b02ce252a5bac4c9076d2dc616f884491db1aa447642b584fe0ad41324b6d8a7632fa5b5d03d0dbd2d4e3528d4a967f15244368b1f835e0d6a58ec6df207a01aa58cc16909192bb6147826095bb0a3c12e4ad9a3a62ec2560c03715812a960d280f302792a4e0d3817c86f30de40c68a7b01da443c025806b151b0e9c0154a23973e2f2c5f58b4916e6288c5d84a7b8052009435f817d20da030c53ccd0f00d528c61d984509337266c2838a3094ef1a3c8044a618ce6211c08584ef035a040c09e4a5d89321032525cadf06be2ab246ec44508e51d1e46e8746948b28542974a3f82ca14aa518ca7514f213f453e41fd820607f2514c6a7130e1a1250ec35f15b1284e3a785ee941b0e944e440f7863a03dc34249fd816e02d41bd49f98d52352a4f9c62f04b92746081802a9387271427e89c293930b6c16e802a936b1a244d9c24b192d261e1708986936327244ee84fb13a526a6061840c930f0b8c0154911930e24442858b1e930f141427e891292f7051c56e4895912a261c5b58b80855f3d747ad8f131e963d5c6fc8f631d5a0a2c2cf819b055d253e2539156922f1aa426582e30d0923e6082802a8faf1f5c475c917167d23765718aed077e2bc242ec13503612116354902e862f04dc18b484194262a323ebcb49173e13ec5e5474796262c245788af50e8e40aa358cf4b1e620e0c76845df86be24022ecc0ef1a95146e076818c84af129c12b448d899e14aa1b5c9d1202909c651484a71439095e1df84fb1f0906261b58c00817b24d42818b2a8043008c47280231a5a02f40c4869500420b7c01186c1097e1aa44bd8ba08313095c4f5851b04ae06241388a5f06e7079c8b1427197321414085894e831302f412b86a9004609c40c48be684e3008c05e80210d52095c1b985d905be1a2c36082a70bbe29740f386e3091a09c404188dc8bbf062401145d98d1634e45064257817a008c354802105be1b0434585630aba2e1c36586c90bbd0626369917080430b7c0b58ff90312095c0104373804617644f883730046176434b82df0d161b043588b970fae2eaa1b9c2df02d61b9c0c4837300411ac601185d90d2e0b7c34586c116262fb45cf82a70d622ec43ebc6a909761c443cb85630aba136436585df8a820ee48f484728bb31b4c7e0434b88ee31e421f8fd6817b146c01185d9017a23ac1a589cb0a1a21021a5c51b0bb202f408c802311d62934510850d021a23ba05ec5d90fae02f442289eb0d1615a44ea89b11372276434e8de8817b1f5c2ec851b13f202f447c8501144247cc53f40bd804621742ae85310f86177c47c89a902a6290451881090d0619dc05e885907920ff41a5842e93531a2c28e8a9123e6291a42ec85d11f2141452688ee925f24bc2808505123524be59388b98a1a24ba3ebc0230a36176416c855d0ac61f0c3658a4102161f5c42ecb990a0a253a3ebc85d0a0a1f5c47e485d951e1f5e34e907d077248622ecc7d710ba2fac2ec8a648bbf05ac0c48a41146202f42ef4189804606242ae485d804626d442e87d713d6179445c868b138e272a45cc9a913660b3445c485d804621744dac6d3097e04343508c31020a28442e7855b0a823072475cd9313e521763eb85e510ba23ac52f8b4303ce)) (q (ReplayFast.packedGroup 6 0x1a2441990b70f46196c8b44d4f9a9e1aca93dc2a50c42191a93cd2530e1149de2ed83e2a4eb183465450bb8dc642ec3a986610b0d49ce8bd8022a4e3184c654463b893a18ea937c3b909b52eae5d5827ea2f7184c8bd51bb8d2646ea936c68b0ace3f648b4526b8d2a34ba740ce811f1146c60f391b0a4d32f945f6861917d5452e8a58deea4cf3b4c74681411bf515563078445079e11e2169c07d00a2032c2aa4013839a0154134803500fa1d340098713002a07a4169876ea4cb1a9427a431f863e04f2931c99b089a031c51fc547147d49862bc857d04c9340e2249091099e047c02580431a05497e2ff925d853218f292dc53b0ab9496627a80eb1421495e75d8e7b02823762814c249184b0a6c1134731865230921a7c157036a0d7c8148731069d495617c86770d7542f634690bca4a712fc26f804b07ce009c1d583a7074a13bc27a81ad029a440c09e8c5900d6328a928c60522f5493e1b482df1a45475630191d48e5300dc1e387290111286e3478a1a83b31a3c0ec4b4d87860afa591c3331aed22b64568b2307822d32926c14102863672639c48118e5492e0c981c0a40324e42c1900b00360472838d16b22aa04e48384a0d892a480202fc05f1419492600d8025023d491e08a8103095d491617b9036a487011c5f852419f8a10ba91fc35f15c548f621090ff9b5a43fc8d9523ba3be12048de52398086063291bc21f108917161e285c4940703c450152358a8215728e7c6d10e1111a61e091cf08d148ce3068888a463333c10591f8a45f03b40bb522d8086027a914c6d70c5d489e46b8ed0a05f1a5c4e48a790d090c5e3528225205e0c5c09b8b710d0619f4337868109e613d44fe8499035e10240638a29052201bc0248248886719a43388432a42348442c652218052097413182991d2d487e2558644a43b182c6974d89836a1e32317c6bd1b1118b6317862ca4330124191432785ae0c9c69152178cba42f2909c4c9081213d2904c2d7064e2112902c1ff2079480e309827ea4030e9c22c4939804e007408e4929927224a248fc6cb0729247648e891f09fa24828f6c6db072d3a0644a841f1c2130ee61d91ec901f159c4074e6d9d0239b28ffc6190c894216360908506f547e63088596871b1b64860430f861e0e341be451d8d1a1472135c6190ade09aa8fbc46d13593a560768e949833036c60c51f5812e2e1a8f9c4430c0a31d28f4c46d219514de2a885368fe300cc20f87f097eb01445fa51e384ce0aaa8efc4190fe11c9e39386fca0cf00c483351d999060e4a418c481082220c28eac5730b2d24461d28910a39b0e8c1fc51c9832e424a8e0c5fb21d516f68638dc88b6f16dc2de868499df065c67751b9890a0a3486643f5891e167c1fa51b78962116c7e291b58a2614ca8d9c0d3028e01925f9c41117e546be851826494cf190c5335067a0ce019a677c48319dd3f8e0ca82850261086e833821a9c1b08548339176924b20247f1400f801e08523f8c0d700cd0fde24783f6896b03742428643096a1fc415545a58b561692488c4271dc5225644a8e0d08323e1244ac411082a385a43ec895122221f428685071249233646688cf09fa23528d2c2f91613012408f4ad78a0a142c5bc49c196122b5c1af8aa2937b2a84581835f15a926e64e089b906be26f22efc8fd0bbe243a736ced11b8a05147364cdd95e22bf427e8b1293bf27c44ef84fd13a931066718cdd08c2310287dc0d321f5468660983831835462e4fb8aac91c3236c470517d930e0c6a8bcc13b22d545c60c9812ea2db12042a98417096d458602683eaa2bb010c09250c9808e1a4c34a90c8a2b7012c09250c9874e43221b0c1cd06c1456606b8423096e335c03250ad808e42b28abc0f902e9444e5478ac906be2bc2808c56f22253e7e25f920695871a9c11282d7205d1e26153878894273e7c8088f968eaf1844561426b84d6284c3ab514b9d8e050474151498302070238bd1670e2d451e1d1848707f145066c18476a26300a401382e89af318346bc512984fe45843815127804e13347ddc52f1f7614a2891c61107c2452a177c2d305dd448611985bea23b035c06a8d2483a307340e882eca22b11a48ad858c9acb10842118d64a217073487ac283042d43c6211841b1ae1438611e8c168f2b41ec3ca50cf9f9a3722864c46d07d542fe11382489997035c665478d8d3a1e3244bcb8b112e2ee2858c041101542b63498695101542a62a0855a96f71b242b1492996f6142c494493989fa141449c493d89fa141449e404586b2229c02250a18bb200aa84bc68b1fb1424629781270a5129b600d8a6c98970354625507f8086028a83ec41f1e7527e64fc802a963f06a458f4e77898e28c20cec1990322067473b506d81aa41b2168c2d105dd41b606c80dd1b9936860cc81911b4141ae2a881c49d87035c0698ec2a09712fc5e2c6a9026e13d201dc03b1789406e53c83a700d5344e25f8d128ad7012c26f43bb893a406a009c269002600243a690e50e26022c0f6856b0776439a246c0ed091940f61928c248c5718ac63a461f891e187a819c0cb00cd1c5e0ca80db0e2d1e267cb835f0f1140b6122839aa0570bdc1cd50258062019280dc29f0c751d9638a87649d0346bc0a381411d1536966d2814702823a026d2cda5028637b280bc0e902bd403e851825ca013) (q (ReplayFast.packedGroup 6 0x31a537d2b714de4adc91f8aaea56f2af41af8a7ea56b428c1314c3b810a30ea873c68b21cd4ace25f88e8a563142c89552af85624ab615d80c695272a4c1cc4ec59f620f9a6d2cda51d89471e071807a88070b14201400b8016471a946c00b25194a260059288a0bf002c82f49f9801627e28e2c00b2389173600585cca4a3002c928522580164892311c00b0c4543ee00590fa97d3002c5f44cb7801632da7f4c00b1fd11fbe00587ee9213002c48452638016498a704c00b1c1148c600592309407002c50144af801612ba474c00b11d1491e0059246a0e3002c838431780160c5a817c00b205d18b6005862ca3eb002c8fa492580162492460c00b118128a60058a28999f002c6674d7f801635fa201c00b08053c8e0058f228567002c1594f7780163dda5c3c00b170d2f860058be09337002c4cd4a8d80162a320fec00b03f90626005818891f3002c47c49c9801627224c3c00b130d135e00584d690b3002c42c494b8016252a4dfc00b137d1c0e0058702a047002c8114b1180162c427dec00b1f79031e00580c68057002c0154f9d80163e72955c23b0ca54aa616c833b1be94a965a28b1b164a4a9459752a78d2e18ba952c4ab1f094a8e34b921ca543141485e529f8d2e3e9294ec1e5207917d62fa86cea52f0f1494a5287878a47c2901c33b0df1342e0058d0b022a4a5a592cb2502e62cd276ec00b20be3b7401551ed8d0a127e005849ea1c703fc4af4de3822a378a4afc00b12bd425e30386ce9bc7002c685825120bd27461e684de82f30d5c0bc48c9801604544e848b5a076179a445c28b250d0f1e1cf83c6866f0cdc8f646db841609fa1c6d0971cc5072636d839a8387182c1c640a5839202940e14885882a3b92435d0890dea364a432c48107e5016628984508017002c02c88b50ba2222a430c43118a101666b988c90bca438c6b980590016219419e833110d6218400588850d16378a871cd730bba176c4324e8b8136480a424c56721c5016e0cb81c080b34a7402d805902a221226cacd951d1522f616c88bca53b016c02c8e6ca537081c12452998c1a430294bc25b20bd4a5634591f0957f1a141ac900e957717fc14c900e956f0a5c8a4496592ca2adc2558aba92cb129c2568abe8b9b1a4c36085cd1afd007e013801f12ca40f2949c36521a5055e0ab8cb2a5231b241cd528f892639da717c07d010238ba290c521092a28c28e4c55123914a3635484f5108e19ec34189f89e7f3e243218f3ea5171a2c3468b8a93f323b44fc52898d7e1a1482fc4cf099a00aa753c61308f506760948193033a06847534ea183262282737c4850c8612da735d1c324bd399e82f915b0b2d367e6d08db10326367a3fdc1450ff5066e0cd81990326067c750419b9cce06440cd8e6e9ccf39ac733505b90a6416c18c4d91892e3642403c07f100d41e603f9078a39311fc06d91c9102d4a1e065861ea38b15fc2c090fa9fa747147e949c58a0213f44e250a180b200f48505157898e13ca533c48514cd449e5cf84ff17953fa61bb885914812fa64c38be88177455c89380bb1f82272277bcfe91041084e7b18ef71eba3d5c1098f12988f3cc46238dc8a50b0f142f991349c2b11dc70a8472a2d3159c8b4528380e60922940c68b078647c293fc40d09f149ce25f84df209649cc68950d580f23e623b0c08b0ec24352939c3a514b9494625f904b21f60e9426f523da09648ce2138c30a44b261c01585811945264e4c984fd1311478e2b891f8a2f3150c8bc491586f60a4448a51c594ba211a8e1c63318e94236846873ca2fb3f1451884f4996f261c65b5175809a165440c476581b20aa43b281c6a11b42944104cb78d5242348be4af9897642f20c1ccb70305269626391750a51263e2fe8684859f0b3c57c898f036a24ea4b0cbc712c226928bac4c7197e319427851718cee13d28b6c53b0abd452633b866f0cfa1a0c8d7512781f205ea87dc101022200aa25ac191096941ce9289272a0ab00cc91e5033828645c2813c19322e93f5606d916c9f3f1a547cf4fc1888a449a7bfc19321f50de63608378804316140104f31890e41ca761c6d924652fce2408bf29767052c5d94ab18d7a2ac206ac0d51d853a060658fc09c9f00bc81941d3892e074a315c6010c55351625f856a834b069482a4cdf8d52337a59fc495167d266e263899a81ef0b8c07b42b58c1a0ad2067c0cf1fa914560a3851499d70b8491247ef8bfe126c8e246238092409a25ac0cd229104ae1a288ae801f4294880800f0255084e25a82131c9d12d60e68dd721121bd46a2803523be37e400982451e61084e0e68dd70eaa459c2cf88311ea644043b1828b03ca084c25a8f5b08da3dfc798824901ba190c8f1803a896b07346eb875522ce167c4188f53008e1fbc88087630e7e0a2c24783a319d63a046fc8f3101be037469c84b50c4606cc76847ef839a375c3aa91670b3e01f4040800d116e393c7ad87ef0b8e103c7ae88311ea63e0602383a708da0f9a7bfc59f2346422437a8e810012477c7074e818b3e468c3aa91670f5e383e1228df89153033c4544e0b86ae03b45494e09834e408a44ace09112a106c20b84131c1538267408e09084210747074e099efe108c7044e819d023e024bad1c31ea9242608b8105095d0b3e16781b7037a25d2167c2cf1211199e3448666a4fb) (ReplayFast.packedGroup 6 0x14ba481cfdf095e28a2285c9030a1614145774cd3906634843d18cd2a4df185c50b52178b8e2a261258d20856b485c04f82b493ff27fc690840b049527fe86e866713fd291610591a905f2043c5224a4994922a222c3c5870cc3198426c526b867649ac33e8df4a407081c901526b8d2e183495481ff057a37d490e810f04fe485c04f4a45879e2722482c4c1148a3cf2481c90309fa2412931c4091421345e68b923b822e041466752318e962a348c25217816e45228b4c5c7040618442ee89068ddb1a6c3764b4b82060454937923096432e3c5a591691641474e33b92e89ec718d47b151a58cee4ba41fe89c8a2f31a9425f92d6a2a70af430689069f5b1b941244af78d2e34ba47cc611040647e48ed8575022e23e2483c27f0dca3eb2468ced10ca32344328890715ed23de16c88f6a0d71afc40a4fe38dae194a737c0dd1cdd14de2418536931b036c4c6497381b625ca639c0d318e53e8626e917882f3069c0bc4f878a861572717c07f1c5d35fe344928a956f0d4c55b4d578d8235fa66fc0511aad30660138cde810f00bc0434bf78d4249e232ac655242d299e16b91a494c30a1c53349cf8cfe29824e2c4c724c5270e20c923a936303647f1461f832e306229bc1970a6d0a2e145861e931b12045fb4973832e41aa4abc957136107f60fe92e491a325cc46881bd1319218e36b886292af270c4e28507139d1fce0258bfc89ab1834935440b92ae102c19d810f09aa4bf40ff8ce11bea19dc3418113021648142e385d108121fcc27784f50a8615047d980c71e77088c158824889ab102c2e389570676044c6fa86810ba20f8c90286770d06043c3f992fd081213545ba47f38fe62aba26ac4ef0a761352670c6130126212a33ac11b0d8219d2586c03d228a092256ac6a50d0221844e44ac3943a09fa553ce8b143b0ac41324957881648142e8895693d710245ba4957955e44ac690850d0d3a23f2479cf851e76190c7c348eb80960faa205c5c70b96102a45cd0dd108122a698184de909b44ac45c90dd11e51e0634b84bf1a8a041c474465d80fa22a2205c65d06762b0c205465d88161a9c16b8225064a0c7432e80eb0f01197620585d10cb9102e205884d1a4119d616c92dc8817102c16b8225064a211420585d10ce9218620485be8f030c8c0fa92191406486416b86a7064a089418c92c1095e10248aa83bb0f0119d632e8675225a0c8a32ec2d70d4e0c941128319063a06ac842865d0f121be232ec2d70d4e0c941128319063a06ac842915313fa19743c4c2d70d4e0c94112831d0d2e04e455c84d68cbb0c9466182488817174455788eb081627ac32e811325a62b543c4895707862a9c8e9886093d714043c4465da5a619723c4c11325a62b244ea8a8f0f122bc432ec10f256e0cdc97e8fa108124b8a205c5d1155e102c32e49bf917244aa430ca9110c233824abc69d0d5a207441389570f2227ac50e8b0c92af1dec3f6916f25fd197632e88b98a0222e2205c6a5097e351426f810724b210242058957137e0ddc80d869700be23a24dfc697137d255e19a805f12bd23ae2e88aaf2612044c3f9c8eb0cbb42dc32e869d12ae2a3c3f98aa0a6131744557912b0a0e14344a052eb804e1024975530788124ba250ec2a7143a0e12950d0b70cba1a7447e92a1151d4aee95d86f8a5fb0cec4e492fc898b0cd434184c5260b130c4af530387964b0a980c251005548fe91f8022a5ff2b247cb8af0a5fb3ddc012895ea5f715ec5ba50e3835e3e8247bc33b21c523d647b84fd0a1623d25dec4fd17794be60758150a5ef0f2c61852f58dce058c74c80c695371a7434d8a9aa5e72c7c52051fd826a2a1e58f84f687ab42dc32e869d0d360f5454091fd153523de47b8505150d444625d9110a5e32e342828944952b2e4c2828948946b2e4c27e8bc086a30d4451a4a8b952a13f45454ad595aa2a82493cad7124d4bbe25f9258a5db4b940fa88c8a5d7132450852e98d060b7450852e7953213f454752e585f204544e452e3835e06ac27b52e1993e1be296fc04900554b7608392b28b9b15c435284bf1a8a30c41e885cca5b70f4496cc2db25854ace34a92b2a5af4b1c2049258a5ab030464f4ad59606284c56a4b5d877e2d72969c33b0d2e1b0416c86f903ea081407f84af240d4b461e888f8a59f176408f52cd8056333c4764b7f899631a249ec207207924ae3088fbe841324f45bf850b125507de10481f7005545e60788b968db7184436d4d3d897e45e2054c0a91a7931a63548c68a59718fc58852a38d824a8a49bd00b122d249e49b84fd124d41de83b8a5ca1230f2c47c4b61897e13e251fc4c7147d278e2609090933326644f1808516c14b262b5802aa587046c96150fba592137c1e690faa593130c87d457d8afa15ec87d524388e6490c23b52c79a8a0f9c6184317865e0c5a4a9d08514f11ad635a8952a44b1af491252c5930e300408e52c3820e00aa33ac369065619d2960c2d71802135c191524785b23fd40fa8205247e1a5c3608a03240e23a49238579020e03fc95e52079406481a95fc4c911d14af616c8ff5257708143e392b981da047a95bc33f039148fe16c83351be9378e2bc8f9e917b05ac16c88bd1bc606bc52044f189ee13c42048d82a2af2d24557d0dd14fd29d65b6853b18ca455a479ca750a0a23ca319c6310c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23240e183fd020642846f38335123e28fc09e89cf09ee1514131844f10de497a78fc61917a5247e3c481ff03ea3c0c46481c307fa04648508de7066a17944e7900520563d8c8939081016e031478f891f24bd449e22583931056436e83484f6a00b3c0c08c8789040e428480250b58bfe0a648404bbf97022d645dc9285177d42862e881c2a077248c86d8474a05b30ec4f84f038f1207d410381ff040a070c5018f03248e384c08f92bd0bca03b48028af92057449c4aa4af9a0563e6c5d88af9173d40ae5f28bdd173e4a145b9500583ca26d449385d312512f8e5b78bd917c64a145cd4c3b934e4b5c61d8b729f7b0f145cd4e138f1207d47094f219fb62f72781c78903fe07d46f38335200a0e4a70bcbeb16fa2f72709c1c31c174bdc9614de784761e224cac16306da1b9a4a8c4db17191e260e1833505f20c8c3c4807123491e260e1833505f20c8c16d87890492174470b478985720cd415b86f905f21b5616d825c8417092c80a4209979208245ce84ff12a1070e105867d0d8a070c7fa82392055082e19a820a873709fc30391ae8417070c105823f0645082e4d1820b02164bb400e81c3233a01ec05b80b5058a0e4c1bf818d02d6382a105c20b03861a5c81d82071f7a19dc34082db21420e6c0a584f51bce165c365902c873700f4967807b07a20b1443785968417070c11f820a867330d427a420b83861a5c17c803d0cee1a0410586d506861c24967420b85f2070c01e89c90df208dc12285e715aa0e4c204829f25c60dfa0e1c8e50416070c085832307360ce47f8439b9346082c781820b24320b5c0e18335020642d45c4420b91ca0cd40e1820b0cfa042c7f882f9067308ec19c420b83860cd41cd89950f12082c08191a91f7a042c17c92e5074a19dc50849958db24a621cdc39b132a070c19a839b03fa3ef470983930052042c7088c252535384e0e18335073607f40148adc9c23009c352926296f34a9c011439b866a2de43c486d907351e260e183350f1204540818b7906722e226ffc4c923261a1423a857f0c292e2634b85e7257e4bb23c4c1c302160b7433b868303860cd497690b50f112de611d8dfe96bb2d745c44b5596f20efc5aa4dff858e0cd40e182f902164b9408190b50cee1a0c3c4c7891421358e6188809258d1e2620485e6898b297446f41c3866a05540e142238d7e1b1c35e806b2036358a0e1c335216a268c11181c3127a179a111c7890387088c0e18dfe844713147088223098a0cd434b88b500920bd40fa85a7240d22d62d98248898b37fc26282231e42360c15c9223116a081c102880b08e922d66c1833505f2379c23a42239346088c6ff88b50d0619dc16e8a11021e4bf470983350e4e179a111c22303ea0814352869705ea280c47480ff24b1088e92386a5066a0be434182db09de088c15c8adc844709241c98223249913166ff8335098949360d7837e9bff0cd46ff832305ae1aa492686d506861c2441fcfd1107d49366ff89a3127a179c3c4c789064541767448f4906023c426ffc335216a37fa6c0c1351b01403e5fe801d14ba103479cd24d09e537fe79c8dff05720adc4d183350d2e08ec2f386f905f23ef433b900e9e7337fc790c335056e491c35282b90d2e08ec17c8683201d37fe4d18dff1c233844709c2070bcd384619a82f904920b6c70b4dff9c221a5c709804905ea07d450188e901fe37fa709c3350492171c2d983e3112a455a708c9a3066a384416d82f50492384c70bcc250725384e4d18e110236272433b8107097e044c9314e11820e046c81d92b30bcd37b635284af0b7d379e025805e9bc30c8c16b81371bcd376e6ed8de09bd700cc4e14de78d5220fa623cd9d1c2e384c708845f188d186e30d8de70842108c79c4de79bd610746f3461b9e4237b22f5c191032617ac82e861a9fe3046443e86e088af3fdc50880271599026604c802708ad3db67ba841f1ed13d96270855c9bff1a947f892589bfb15cc30187ee882b37f46ff8415083e3db26fecf671bfa10647b253158d7a15e49034b1588ba2c52989cd832332317a988d19524bd378e35e8de2a49b030c41449e986461be41bf45f38be627a271ec11907c5389e713924d1c794c3e5a28b1b09562cba986c013234537fe6ff84111c014c2e1d392c28b5f16bc124405d8fc6017295bd2b71bb1436e86d839a9eaf111c97e4f1f831240120a2cf13028a39ea63bcc7722ed376e6ed8ddf08423c7a6edc423083a376a12bcf9116de2e6c12b8bc680bb3d5c02e8df8a56f3c3420c8f10a0fb0a6412e433986721b541cd4f4180960fa2790d07d1e810e5617c82db072937866f08f21083e3c9a83ad2b71d9d40a606690749ac711ec22a4a45804e007408f47278c1e0f3c6b141ef8e4e07ba2f9c9d30be6278236dc10f0df21a5c52286db013e02dc8d74fafa0622d1a7a7c0d3038d36a67d78da8872b40a41ca4975823601ea250c9751e9e12846fb44c5898a137c1e6810726134b644af47e38fc637dc20b8df28fc7106c3f152ff839a004c87a52dd8d020eda2f9c3c30be645ba96bc955179606dc4d352c1894e2dba7a7cf4f082237c287bc0c521ed4ade20f8ec89fa30be40248fd09613101435292e909ea0be42658b089ec749a47b1528b8b2a4b6c17c50bb8d1a42ea942c567250949e6667898719452bbe2608905074e) (ReplayFast.packedGroup 6 0xd3c4dcc23f1cd9222608d822303860be444489c9198602d4083813d0cee1a0c97489e7075a278a4dac9ff11fe23ec16a8614869f0ddc5528c05239e3cf44da8891159e0d3c49f48898236041c0c3837713fe0be434182cb13922b542f089d10c2a26d47368aa5180a3cf44488acf069f2e8c54b8afb069e264230ac9ff0bbe23fc4a1868b2155088e0e181870d2e088c36082d90df24b840fa8207040a041c96180c11f3a1cdc4e88d8d0c2a2494857888884472d6c11f8b5b03ea4b0c0e1802703ea08147ce8207030e0ddc17a82231cda289c35089b88447009c34b813d0186443411192bf0bce1a8461a833496b70be408386830cee0b6c51392c295ab1a0c96d84de944f289c26f49b993fe25524dacc3b1371268e11b8ad48387061c35e81c31bea07fc341867705ba0b644d189f3136a2ff43f9801d16b639b448d8e6d0bbe0ddc33b868316c22d8e2628a1096c3173c43e8a7e96b720a492c80c3081a173c43e908322ad29fe7b68e0293e707fc2e59152936b070c6fa868305b64b0c33b86810c0e0e524d1c6971986467407180b707350e5692c83ad080e102492f43358d4249620f1ca6f1e95070e0e18205066a0e544d185cf03ea061c3508d77136a1b2c4e4802b099603b44f981e324b1268e7e889a30cee1b2c35d49f39482030c58f927e93d31a2c86f41e3881a46646c180c503c526d610289b4872b070c1028335072a18044d1887d03ea061c34b89b5139200ac98a80ed13d226a67f489a925c527a611f8e6d047608b447849b5804e047a4d1c6bd0d2e3f4434186770d020b644e492e9075a2aea4bccaaf25490e560e18207040a07d42f38697072a272498a4395899238442f34335838608fc1ca81c303ea4b0c19a86010afe25e42278889133319342ff4979830e0b641cb8979074a39b448d88d7132741d46e24979804e1cdc58f839709ed25465a48b37167a479453f4335872a070c0fa92c30afe0cd448f930b03ea15fc48f83ad030e473c8ab83771cda177c20a491f8c0227cc2ff4335804e0cd409e48f18d6236544784395838607d4102820707291e2606080b505911cde0bb8a40872f2a94415835a872b4b0c2bf8f9d0d7a1a5c17a93150d0a1a842f341c385f21be407786830cee0b6c0e18bfd007a28448078add11690cde16490be866b030412e41c385f2070c96d91d483870be437c82db2586070c34086770d061af434b83350c022aec22584470d2e0be434186810cee1be435e860115763f1407791cf22ae0e5405a8336872b04f42a48b60866f0be416d86970d061a0433b86f90d7a180455d930b12ea128219ac2f905b64b0c17c86810cee1a0c37c86bd0d2e09bc1d684091576179c365870884df474c17c41c99f6a398c5ef41c3889e278a0c3c789066a061c0e48337056e070c03c8151035608ec4f441878f120cd41ca82d9030e0da469141878f120d0c19a81c3072a491c2f1920304de4aa491f88f70df24b5401382d90f8e05dc39b811303ca061c9348d7f0dc61d4c37787ed072e2ee4437d21f16bd1fb65f38b7d17b11cde22287ec830f0cd43c4811304de0e5491f92a92406491c1a18d7f049642dc16c86f90f8e054c0f286e30d861d4c39b8397132626640c343958f120e54323d03d045a48221cbcb7d1fb62d8c73183c5171d0e563c489a30386179408985dd04de0e540f285d11c2e092c85b891f1afe20b4371874f0ea60e5c4bc897f17ad0e5e5be8b991cc62ef21cac789021e4bf401481c300f20cd47fa85d1072a3094124838f072d0e560e1878904de268c08792fd066a044c2ee85e51afe01e42e883fd085e0e4c1dc82a1072a191c5f692691021191e6bf891f0dc61d4c3778647146a46fc30c8bd6872b1b8c4da86ef17da49a4323426f8f12043c34b86bd072a0b6447b80290afe27e41ca8789038623dc0878335248e254437c81e52406042c95481131bc217946bf886f0bca35fc51a89df13262d6c27e826f16a12d6e5dd8b83250e2d6a48fcb9d09fa2f223f6c3c920751f06356881d0fda1f0448f4951872a1e240e188f7066a1be4085810f12a237861e48f57207525461ca87890216070c2f28113240635fc19a86f903ca4aa44a8886f90de27c24a8c789072a491c089920307a9247e2c6895090df2dcc13789a6872b1e2419a8de1072a1e2408792fd03860cd41fe886f0d964122437c1ff0f12043c97e81c300f221bc48f439583861e2403c8335072a0ae42e88fac872b3fd43c4810f25fa070c03c83351bce0e541cbc6770d060ff427790e3072d379e7fa86770d061e2408792fd0afe1af40e180790d2e1b2c55d83ad10df0e9c217483f9ec601aa3c4c789066a379c0e44395a07a070c19a85d107291e264d181c30f1207d44378f030ba21aa410382f50d2e3d8c41f90810b060ff440490a1847e10ba840c7891e06070c0fa820510de17447b182f50d2e27e241fc7891e06070c0fa820510de20fc08185d11ec60bd434b9005893e27e27b1c6bd0c6a08ec68d4f0390de1aa43c482f5066a384e1168318907f21bc3c482f5066a1aa4709883e90df268c43749cf8a0a250248fc57f216921be3c481ff03ea3c0c4648205140621bc011891f089e27ba48fcf0310de1e240ff8de703ea23240118103132a04f40e183fd066a0e4c27b8fed222e3a5c1ab915e90df1e240ff81f51e06)) (q (ReplayFast.packedGroup 6 0x404c0e188ad0a0205cc26c84bb176122b654790dd173d1e3652585010cab437454741c387c6455c1bb81c314961fcc7b4416d82da1fcc7ed407180e244b43c643378d2e0be434183368b130f0c2c343378cee4ad2107c6bd05f2043c34186770d02083a038c07100da43a435086cb066e16240fa82051eed162617c80ff021e0b6c01543378d7a1a5c0148027003a15fc264825d0a162aec06080c5075a4312038c071030e0cdc0f282071afe16244ff8a4b080a20cc3d18fb517d516262c4806d115a0cda202cad3153e0b542024589866e01c42c4820703ca19542e888cd9afe2f7441987a31fb6398c5b248b9a1ba292232ac5890ba22a222c8c027089e417c7dd4589866e081c0f2807122ae19542c4859091533f047bb45919afe2fac4198bdd0f4616445cf458b9cc6162c5ef45898b120cdc10281f500da22e47ab88a9123d22e632a8187149601c42c48337040a07d41bb806d115222e232ac5890b9601c432a48b9840e0f8c2e5915703ea247c6c1823f0829162619b820703ca162470b81870b12292c19b820722ae01c41bb806d115a0f8c44bc2571eea3d9c3f988968b13061c19b820722ae0794038837700da27fc2c488ad07c622e47b48f7502da2d742568b54915b08140fa8f570c9222a62bf8f768c93181483e85fe8b1326f43eb8588866f19242f183370f1b0be416d8262866f192403682f90d06043c07f850b00f20be416d86770d06043c0c385d1066e4bf41fe84ee8c930be4165818700e219242eb8d7f22ae1e345258ac7080a1f5c5a64891877e0f0c5af47f387820f0c5a7478d8b96195612588b9216d192617c82db0d0219dc165867d0d0601b408780ff00e21a5c32a86490d5b088c1314649830e292c6bf91570c922b1c41987a317d645bc5ee4649830e455c6bf8a4b06ee083c1f180a317ba095c80c8efb1eea39547b3880d12ae09a432488ac8cab1a5c4ff820f0446455c45c81c28a173eec22792fc880b42ac569434f9f224c3a111d1d50c062a3455d420f8d2e3d5c3028aba83871a2480c881d02da1ab432a8b8c82db49f45a68b5080e3044c036c187038605b403682d90df2081456a822280db01b40b685e50386083c6fa81ff0bc61fcc5fe804300e210144aa8ea7069d1016036816d0386179410781ff17fa01c46fa818706ee101452582dd136a452a202c06d02da070c2f2820f03fe1fcc5fe80431d4e01c46fa85e3069f27fc30386810cee4ba4202840124be29d4920420f80da178c0e1806d069e0814285820f16122a244aa450b83860d3c103820503ca061c1bb806d041e2c24285823f2295142e4de8a4b0ba627021a7c50b038601b42ee8d7f17fa01c41a78b09203220744aa91911291142e03681c30a151856302847a8a172ff4038834f1cd905b603685e502d90e3688d8926836f06dc0da8afa841f46947e8416d841e081410381ff03ca070c03681870ba208fc1c682d904460e5c08f80c102da03c4970835b06ba39b447e850b121e235c3c6902a8a172be42c488d0871b0794285861511220e344948946912327a49508567128d18562ef88cc8a170bd47e88e6c841f070c5fe806d05f2492430a80710bba061c2e885e5041e255437c85df0496233485b892923ca23d2107cd7f17fa010c37c837705f20b7433b867d0d061a5c7368829180a03041cd82a111523d2c448850b041e2bea285c50511ea142c6c489829153292c4548505222523361bb893e915326f45258ca11355185603880430bba1be40c383770cee0b2c34185d10bca178c45488291cda177c7a588e113ce23346818614919b233448e80851c910cde45485491fda031419b48a9818202d419b41c380da070c0fa82051f3a22a249fc6511d8d222649f81b91219070e03682f902364692036c1c3198601b44ba8888959f3ebc7a6422385b24ae452041c3838622bc11182d90df208140e18187159e2c3608f80ed14822b5658f855c959f070c69682230df207d41028f9d2586274410391790bcd237e62887368447070c4ba82231bea07fc341867705ba29144da88df0a86284424c8a5d1e764ab445a44c58da61aea111c975148a088c10382f90bae1a0c33b85c7069e131492c422392ea29140e18f41115e088a563d0ab158d088e8ab889512ea49240e186971f86158c36b85e70b4e16c4967820515ba088a40ac6bd1029289e52592691e9927ce369925493933dd470184191edd25d608389c909be4a2c4ba49c98d064c124bac107038622bc618897522f234b42f349b5980a15724bac3cd2611088e8ab82490bce16cc25041c38386088c6fa81ff05b60b644ba8bfd143a2c324bac2231bea07fc16c867713e60b6c0e192c315aa25d42e786bb120f1b2c50e890692eb179c47fc677260d088e0e1822311fe0b6495d48ff8446070c4ba818711fe178443e922691ff061c1bb89ff0d2e0d3c73685df11fe17242ed85cf136a081408f900b0d4217624dac2f917fa1a0c33b82dd003a2d8a47fc87d11fe23ec6ae90d6869f49240c38fd1105219dc17a92e9016a0d3a4bac03d111308fc5fe434f81821e2445a83368447061c0e189ff04460d3c16c86f90f8e4b84103839702a602dc4ba85e11cda235449f890d12861a2c562434f8386046c1a7809d016e09821a7c11b020e061c11185e1038627fc44481f5040e135c7ce89d1136a) (q (ReplayFast.packedGroup 6 0x1be40f286970b9608fc44a922913fe0b7459a40a3810a22bc02f806d24064b4c2f34085810a178404285e300be01b447b82d925a6480c08986f90d821a5c11f80a3186a13b40a840a392a20f8c44a408580da017c04285e50df2480c47b82d90d821a5c11f80a30d4230d2051c11307c61be40f282d90d821a5c44a80a30aca02ee3508932814727a459b4085830e01b402f92a911ee480c09a85e70df208fc0b78513081e08ec01482d90dca044c08780a303ca0e7401386c1027e1a5c1fe816d214229041dc83a710121a6405d8337036209d493480850bd20dd476e84eb0166122c21e87ab218e43f41f98c771b510cde0d8827519ba277c2918bdc810b26dc5418a97153e02144b342759fb62f620d8d0dd25cd021604284ab222902ee3e08c4717c631dc37a907b01763cfc24783f281772f8c5df80bb09b61f143a986ef0b1a21ba05dcb91171602ec407416f804e0b6439b816d87fa47f209ac06d25a6017a05dcb81173612ac5a7407187c625e202fc06d021e01c46fa86830cee1a0402f85d70b8e18448d492fd074e0e9405d8c5f0d5a497a05dc1ff1bea0b6c33b867d0d06287436d405f80da01c40ff81131bea0b6c0c38377021e02ec2f085e513e604d4454816f036218d40b68acf030e37d4309816d05b619dc341837704ea017c0a582650182279a02fc61300be1f8a13ac18704ea052c12282371b2a1ac453942759392017e02f8c7c8363173c05d416f80da043c03881350c264bf46fa80bb022619dc2f085e50d021a0c7ab8e97049e173c0b7925f10161ab209ac07103fe02ec6fa85e505b604d492a86cb04ca02dc06080c5245a44a209ac06d021e01c40ff86071bea19dc340811301764bf42e786e5049e17841f1816f0bfe113c225813518da091413f413584920aec381813522f905be34086830bf6313431e416d937a444c5379281138102ee0388df50cfa01b4087869702da05bc90e92fd0176179c03c83c907fa10ba05dc06d00e207fc6fa810f01760b6c87589a31e76099205dc06d021e01c40b68df50cfa05bc97e8697243a184c19b85e7030e01b403881ff02da37d40b7810f25fa3a5c05d8ce106ee18cc13a81b10b5d09d63098f5704ea11da0d8c14b0a8606c20b7c16d00e237d416d81ff00da05bc15e926b0c1a09fc12785cb18da42fa0b7c07103fe099c0c3837700da04fc175816f081e01e41ea89ff1496174428543d580da05bc03c80711bea0b6c34086770d06043c30392fd07aa134c1fd842f074e4c442ff86ad893a13ba2c3c7a3237d0fee1d683fb24bd134e2e8816f82da01c40368113030e0ddc1f19157056a05bc2f38df505b607fc50e88a509a505be0c3806d00e207fc089816d1bea043c97e85e70c0e455c15a83e306ee05bc269c27f18da22d420a416f8c0e1a0433b816f18ea0eb4890416f85763e1c319416d80e201b40ff81131bea0b6c33b8683021e05b445484d3057a178c8ab858702de451413282490182052c4f3416f83fe0af42f1810f022637d416d818706ee04fc7ab824f0c56089c124814b0fae3cdc7ba8f731db63c6c6ca8e9301ba0a0c040847f02dd161e0c389bd1496444c3c689ff07863d5c26d862b0f2e20944d544d380e205b46fa867d030e1b7494f433787921a043418f57076e0fec1ff925e856b26f452591130f1a0f0c6a7416d80da01c40ff81131bea0b6c133818706ee043c09f82eb02da27fc15a8a4b066e103c03c84d30a1749a431a8eff1c0e00c403486f70e26326c3728f1c89a701b40c3837700e207fc089816d13fe37d416d810f056a292c2e8833787c6225c8ab420f8fe622445c5416d80e207fc303816d057a09fc2e58c6d1f5905b603886071bea19f40c386dd218101c60b685e10bae05b4038818706ee01b40878697066e4874107860b25fa1afc03589ff087e31e452590d30b910cde0c3806d022605b42c385e322ae0f8c6bf83770d5a27fc2858a4b09a61fcc6a883368d5b01c40b686558d2e48a22c3c5cb02d9142e4ff8a4b080905b6036810f02da142c103872725f9142e036807102da083c089850b115e161a2c8cb7d1fb627a45a183c30ace2e3a2c3c18713fe35fc93489f117da285c589420f821e3d5c10792fd03ea15fc324450b8b9e061c036816d0a1627fc0898d7f1496174420281131afe20cc80987a313fe292c8ab858703ca2df45f545898a7626922c3cd7f05f20b2c2c48ac68a17043c7ab8579041e07d4324416d80da043c34b816d040e0be407f86830cfa19dc34082db0d5905b603888af02da2f740e1d0dd154105b60368071022605b40e182c313e61794269c1e505bb1a2c4198b7d1fb61e8c58b8b20858727fc34588330f462fac5cf90ef16e5070e0b6806d0226070c2f282c303ca0b721eac59125f90b7634588330f463f6c4f48e630cb6198c5b290b709a61952161c1c30bca01b40b6868b021e044c17c82cb05ba20cc3d1901305860f542c384d389a60f14285913d16ca4374540450b96ce2d9434f8a8287ab179445642c387aa2e7c8848bb0838701c445785e702db01b4089818702da173c2e8868b13fe20cc80987a31496455c3f982c30d160be41658587158d05b62e8806d0226173c8ab816d03850b7634182dd0a1505b60f2816d115a14040b98fda8387061c2e7915700da044c345810f05f203fc341850b1066) (ReplayFast.packedGroup 6 0xe520f1c3c90c0a111c239416f80be1a5c0b786c105b21be4976820502064afa0b7c05f02de040c17c820503ea171c03688af030e174411f83770d2e4c545c489ff149617220b7c05f0216017c47f92ec80db01b416c805f25da042c1cb8df5004615fc0b781e30c0217fc0f88b3f075a13da0f8c16b099a113c29741e380da017c16c8df500464bb42bf86c10d2e07c40f14263818a189a0f8c4c923a1078e03686f9040e1b0416c805f0232042c0fa820525da37d4011857f047e07c42f3822d0476061c1cb81e50d2e0ff426486850d323a6427b8b1f06fa39b447881e312a907c634b920682df05bc2f2816f00da017c16c8df500461b040c386970bc61b742fa416f80be01b40b785e105b237d401181870d2e173c0b6826306b64bd40f8818b22a241ca131c963053e189a0f8c05f00da04640b785e10df2081c1f185cf02da4bb416c8df5004615fc97a81d309362dd20b7c05f00da0b64085811910fa37d437c820725da061c34b823f02de19345bc416f8d82179c36e85ad0b4a41cc1d4889500e101b602f806d25d902165ee91f117c901b6042805f005207c40368263003a009c0148e9704de113c0b741f18b960a720b7c25d016e03040508a36810b021402f802900da3a5c91081ff154d02160b783fd00be05bc0368085081207c413a82c3021607fc014890724a90b0e02f806d02de021420481f10052098a0f8c3b118be17fc2f386cb1aed05be0c3816f13fe01b41bb81f10bca174451341f182de01b402f81f104ea176c71e816f00be01b40f882750bb60b0c08c82f505f2079411f889505b50bd634192dc84eb061c4ff8377149649a408c810b10fa3df20f8c5cf0af609d42e38e3c83d707ac00381f085870bd416142db8b222cda161c3a7076a017c036816f05b617740c3811913fe292c6bf82c308090b6e0c389ff14960ddc13a92691ee23de47b58411261d05be036857f05b617fc3658d7700da15fc16d85ff0c0e214c0148add00be317c12e80b7003a028419a8187004e030451b84cd076e04642078ded077210b412481e502de3f6c45c8f2082df0e74085816e866b179c00e80271bd90b6e16d82f58766017c085833485b7017c085806d05b60e9c14985e7003a42848d282f885b70e9c2bf85d104eb455c35285bf046e2252036c05f25da017c036808500520ec413a90ed0c56247c14ec1ff0216178c8a9427580da00a414e818706ee017c042806b04ea0b6c2d6863485b717941d8808509361a5c204816d1f8e497c36590e90d42330c61a82f5049109d60368275081218d213ac06d074a09d4149c20723a909d603685ad07fa179a042c3ad25d901b60c3837700da021403582930c1609d2149c08500da017c14982db0b9e18d216dc5db05b6012c08c83370bca0fa219bc029004e0eac918864885b7318491092ec8527061c042805f00da1a5c36e88150c6a0a4c085805f25da0ea4708429380be4bec976408580da02142f0805f0216017c0c3806d25da111c4ff8119149602142f1860b06ee21f46af82758c9a4302042c05f25da111c4ff8445004e18d464582750b9e061c1bb8a4b0dba0214860427582fa11bc0c640858cfa172411f82f880db01b42f0806d0bca021205dcad115fa0d7c54c408580da176c02f8e3d00da173c0c38377010a01ac05d805e82db02dc05c863c81771a5c0b682f9040a040c13a80bb25d909d624f863482db1a0c340816c80db017c085806c82db0edc976406d82da01b2137c57f123d088e14982c880db021402f806d044610b411f82f90d061a0416d83b71191088e03685dd030e017c08c85d1081e021421783b9043a012c1f583a9073a09bc0f2823b045a05bc50886992056078e1c6892882df07941bb816f1ede3dcc7ba8e031e6e3c6c14180d70102121c6e48bf513861e840c7800720c620a46ca821482df26f40b78a4a80db061c02f811906ee0214035887d00da078c11f8cc305f202dc36a41e3830e0ddc34b889513920f8c7ff804b0b1e0f945b483a91496081c4ff82f90cee088a042c05f021602120b7c24b242105b68e98df4810b1a5c2fb805f25da474c17c83a7010a42848ab80a3847e225204cc01d0052464c94486bd08a902161d983a701761a8435e86bf013101b61bb81e280bf017c16c86c10d2e01b447b80a3186a0ebc0b68085004e4aa40c3816f1d2e4b84060873709ce14a20b7c18700da017c954816d010a23dc05183a50d2e043c16c802712461b0461a85b908ea0274886863f20d61cda051c16d00be01b447b802705b2061c0b780a283632e748ee8b9882df31448fe87368147021402f806d11ee028c03c83c9085d028e02f806d021e23dc01382d902da021490181132552061c05186730d422dd41dc816f00e647f439b918f018e09643eb89ff057e2e7a0b7c18700da043c02f92a911ee480c04280a30052280c0b6802705b247f439b852909d605420b6c08500be01b447b802725520b6408781871eae111497080c10e6d028e0148a0305b21b0434b919310121a14491857f25c202dc367809d0c1637fa042c05f00da23dc05183fd00da0214051805f021e01e447b802700520b640c3816d0e6e3144546842e81470214051805f05b201b447b83ad004e061c7c388de826b009c42384f716ea2c7c64c8a40814701b404280a30bc2017c901811307c6)))) (q (q (ReplayFast.packedGroup 6 0x78c01280290e6e030c58f875b09ed078e7fc81e3245d04d634b92290c020b640d581e9020e046c24f825b0bfe4b0c1d68a8d0269097e48681b712ed07c65a48daf1036107c44241e9835629147e985ff1b0613dc58f886d1481078e060825e836b172c0384149917609bc161891880e3017c19e81e313fe2fb403885dd00e2052408c81f103c627fc02f833b067a07a49348be517d62e7c42a81b513e225fc8268b4a836b27fc0da8b9e85272d0458d8435165106d63468a16829301c42ee81f100be0cec19e81e313fe25544d381b517d62ab40f48b4924d22f942b7869f0bde1ffc40287fd0e4a1e9c3c8880d0b4616841c391ff0602105c0a441f1830e078c4ff805f067a2c4a0f4c5c700e1078e02f833d03e2061c0f1837700e217742e382930ae6180c067805f040e091c11a824307720cf419d81e914962d2456f8be512aa2c4c55682d50d3e0a744f8834d0efa1dec3bb87a50f160c1c1c38141036a050c21289a709523a2c5b9429d854e221c1c28f071bca3cd43c780d708321bbc1458b3283c7017c19e81e303e32fb40f4d21700e1078e03882930096061c12d8255077217742e3805f067a0cec0f181f1151a00ac1e883a9173e29144f781e883e30ee408380f101da3ffc5cf8f9b03d3215456c4185830a1e2a0f1c04b0496405441188270dde1e440f181e9151a00ac62f83cf0c2e2ccc4e5913f139907a616c810301da0d6c1ae83ae83c7012c1dc8ae3121e14340f1802b07a20f3c52281f10e8d078e0838b5715e101c60f189ff00be0cf45f6818700be0cf4038829d03c60a7c13389ff24d2103c1758beb17ca2f74556856f182a25a434f87ff0ffa1e8c3d3880d1cc616842d191ff00720e7c0e681e90e8641ec432429f93fe2fb417a868b13fe2fac5f289f1162642e4512417182e22c2a0f1c071030e017c19e81e3071a0cdc1da8bed14962f7414f89f0876b094c70543af870a0e1c15388e3036a25621c6c1e3030e017c19e8d7f066e2b7c5898aad0d861e0c7cb4337853a2a220f1c255066e046402f833d071a078c5cf439584b623220f1c05f067a095419b838d17ba35fc038825b1192078c1ca439785b205ac9798d0a871b0a74125805f067a35fc35741ab954a29040d5835a866f0b6414e807100be0cec19e8187072e0cdc12d92c326060ff409a433785b235fc19b838d15122e7c5ee839590661e8c8098b73078a198489a438d961a012c0218614866f35fc46b8a8913e22fb46838b1285eb27fc5ee42f3934e2f2c5628b12856b331c39b429f8cb22c4a14ec5d100e3017c19e80710bcd033e6c188390bfd01c602f824700e2033c02f82430d2e0bcc08c811502063d041d38b1d257d01c602f8187053a0cf403882f313fe1a5c15a837722ae292c2e4829f08290ad64ff86c1053e22545a4429f9eca3f8214ec0cf00be0bcc08c8071030e0cf434b829d22ae0ddc2bc86bd0d4a1a1425c829f082a292c4de91130f1a0f0c378429f8d7a15e43528f650d090a7608a85790d7a1a5c12d920684af031412f40cf80be08d411e824300e20cec19e818705e6033c12b83771bc627fc52585c90f0109be7138e7904d2369212bc18700be0cf419d8071048608f411a82f3019e046c083829c819f0bcc2cc86971afe492412c80cf06ee455c15a85c9082a169c2d685b1259e010c1378257041e3be47b58f191e664c347284257a2ae35fc12b8bdd17d6271c5cf425786ee455c15a85c904b210542d3860504ad09be4df9156819f096492482f30d2e1b044269157053e09bc10782591bb6186c44a82830b4e16b42d88acb259e1a1402184b9019e0bd44a68943125a171449040cf9f0a3c0472c88f3019e3e0a14fd15704b20a7a19ac5f305b60b0c45d42f58a062e7a16dce791c4e369413489f08587250c1e1892c853f1b0444a85a70b62095c96785d90d96181430980430ab63fe464c847484df15e436088950b5a16c4342928f0bfe1b2c270855a84af11ec021920680e3017c19e80710bcd085e44488d480e3017c123859900be0cf40c386dd06761a5c121823d046a01c412b821722f61b7434b859904ae085c839924905b2205436e907304b2291443e86e11ff24ae407680431ff21b74839915704be03040628737112a11d429387e4842f21f437086dd0d2e0bac1bb9157042e05fc860881513fe292c78d8f371dfa380c0438e5708e229fa10bc3771afe0ad478d8f371db63bf47018283039a00c410b874d2112004c38986f51cae07a46258267028244344148e9284af19d436e84bf06ee1a5c1798107023620544ff8a4b0b9223a2038c05f067a0cec137887d07c601c48958257041e3e12137c26f00bd0a7636092b284df1a949294259948a3d020b7c04100f501b64ff8adf16263e5c556405f80da34b413786f900be01b40b785e5030e0b64085839725da0ff427b9235163e29040c5825913fe26e44aa4259963e08fc12c80c7047603920b7c26f0df205bc0368207115e179a137c06d115e05bc1378635030e27fc1bb8a2684df01b4457805f25da09bc17c857f053a0ff40f190a1074e017c036826f1bea0be4085820502de0a7c45285fe853f05b4050829f09ee150c005429f954a063214ec05f04de0be410281030d7a081c5c442758a763b72137c05f0216017c03686830cee22bc0b7868125da00748d285e70c06) (ReplayFast.packedGroup 6 0x416a038c06d05ae0c940c380ff04de092c1029249148a097c08f405f821e01c434b82c300be0b5c49e903d022a07940fa811b22e6179471e86c513f24bb41d880a316862df459b41e384560bcc03d411b80e2017c087903d03ca24f408c809d1199043e0388697021e1b0416c86f91bea07d4103820503c6417c02f86a913f208a43e38583186a0b6c08d4229821e01c402f82bf0df1078e038810f05b237d437c81f503c60afc02f420f845a0bf2087c071021e083c86a805e841f01c402f86a905b60a7417e410f80e2017c15a82c3021e0b0c107807100be0ad416d86a905ae1a5c17e873114ce3f441158229126e2dac18d42fd80be0b5c7e8831c841f027415a82db041e0b0c038805f253a0bf216dc07105b630c402f930303ea40f216dc4bf00e2017c16b82db0bb61c24362856b19463fcc61842db866e01c402f8113030e481416b809d0d2e41fc49e85e705b640b219bc07100be1aa416b86970d7a24f46b1420f841e2c9217ec2fd17b90cd63458812864f3ef45b742fd8d163f642c542f5971613fc5dc4171961e2c040b88b06813b0274902806c85bb00ac50180eb09e5027604e82b5927a01b20ffc03123bd03de7788f2b1c363a747a187b11ef9027607b85cb00da1aa4038809d0df20b5c16187c701da07d434b86c101ee1ccc4928c31058601b404e80710d521b0437c82d70f8e03b410281f500561a5c61a8a0302372f1495c409d80da03dc03882b503fe041c08d81190d520b5c0c382dd079a275c81e809d045a0bce4fe831885bb0b5c4af41ff80e203dc03682b503fe1aa430582d7030e1b5c17c8af704b34aac81a8e1283ff01b435480f7056a182c16b80710d561a5c0ff810b02060be44af85e3059e08fc7f841ff81ee0ad4305806d00e207fc2f182d7030e2914924825904be11ec021811e859f464c921410f821e40f215ac06d05ae03dc03881870d2e0b3c35484bf020e257c61883a5074e20248aa86c70d8a0ad403542db8d521b5c8b68c311a7a178c4d68d6305ab421403542cf80da0b0c12581e501ee043c2f1912b05ba4bc2087c1f50d2e0c9c9048221045208ac5b589370d520b5c0c38697021e0c9c09b8bad13f2280c01583b109f10b0e125806d00e20afe14e820503ea1af416b86970d5227e418e857f0272135a14ec22d049503fe07f829c856b06bc48a429d821e1af416b86972412087c80241f1a506031a07bc06d05ae03dc0f8806d01ee40f40fa81070d520b5c34b8c31261620fc492426f820e046c16b86bd093e328a12bc42d09bd03de03682d700e21a5c12b86a7044a102c35e857901ee2ae44af4257a25609bc12b806d05ae01c434b810b021e0a7436086f911ee07d40f1905f0d520a7e61a8bc4853b01b408782570c6a0b5c0c386970d520c9c904813701fe27f461b821f251a00ac68d8c3484af44ac12b826f9ae62a5212fc01901e204e46349071063632dc5d642578d7a01b416b8697021e092c0fa80ff2009092e81e806c83ff191c03641f188161af42bc8ca283d32fe42f341b7893a497a0daca9b1a4104d61cf8dea813f348434d869d151501c6192806d80e2175c0c3805f013e01b419e8a4b137a01c42e5813480db06dc03881b50dae061c04f837700be0cf45ee81e9254e182c0368beb16e61dfc3c28c89220e10c46288bb083d30bf457b41b780e206d432a89fe836b017c19e8187013e0cec0da8a4b0bbe4ac405d41b580be0cf40da8bcb036a017c0c3809f06762bf4568894115321a745098f9705aa1df43bd87770f160c1c0a18386836b017c19e809f036a061c19d8b1315be255455681bd0ef23e5a0dac05f067a061c04f833b036a141c1379156836b06d40db8fcf11f906de8278a13037a24020dad06f14e506ae9368be482e7483c4f14149836e097c0de8990826b092c8f0409f80e2175c03885e300be0cf409a8255030e27fc04f88bd03fe01c415e8e8b0d2e1b0444e81191445027e09a81ff00e2183415e827f008609540da81492546027c31f8fe2829304d40ff80710c1a0af413f80430106061c12a89ff00be0cf416c81490bc6027c05a8a4102a60bd4345817316922f2c5b984a708d105ce58589a1158a2f0a0a4c14917f204d412881ff02924b0c1e6818700be0cec19e825513fe01c430682bd04fe46741b288dd08623fdc0f88bdc829304d40ff80710c1a0af413f8043036a0b6402f833b030e291495c835b0bc626a209ac0710bae052403887330269052609a81190d2e04d436080710c0234bc0c3839700be0cec16c81ab067a05cc2bf814910fa0ff427b8b1f167e445c2ff414984de05220b9c395026905260f4805f067a04d40a48b9f17ba05cc15f41498292095c2fd80710c0211cc1e4839483d3017c19e81b503d1095e0c382d900e217ec02f833b0c0206d40d5847308ee20e40488a870c59052674b8394826b06d402f833b030e04d40a482d90e3e030c12b8497093a009415a924884df178c03841e99afe26ca0a4c13500e21a5c326862e826b01c4696805f067a061c19d8071036a178c2eb8243047a091c09a81e90d2e1b0416c814904de0a720f8c1f1052a0b3a14ec9ff05b206ac27b8b1f1482054c5ee868b05e509be6c19077198d05264ff82d903560964924887d1ff24ae4021833505b6052446c41e9830e017c19d8071036a178c09a82d90356)) (q (ReplayFast.packedGroup 6 0x3b3414690451d9d0a3671b828b046638c2130c18d0512066c09f91770dea426c324800f080611f424c82611d462084739426185720cfc08482c501420e3c09f91770dea1e4c15b8ecb08b60e8c21d85e90ac60982144c13f22ee1bec38a833f02fe0e040df8f7f032239a409f91770df61c540bf83811efe066c37b90e5067e192400782c50316100c58884991d0e0a247148e25051608cc7104289805e022422f8e88833704fc8bb86fb0e2a1bdc8728649001e05fc16282b70702031c24c849d0512066c0c5828d1efe06547118e8f208a3a42146c28d033e39cc73a90451c3d0a36030823309a50a2615b8649058a031c24e849908fa04fc8bb86fb0e2a1bdc87286f50f2641ec028800f02fe0e040df828903160b4c1468ed71daa3b6471a8c7f07463f2c22f85918c4a10ea169ceeb1c7e00bc8218eee851b014414682d318fe38e2144c13f02fe0e0419f82b70c920b14063849d0932003c14482330b211926030833f0c8f06b40a84289851218fe06980d71d9d0a268bb86fb21fa1c540df8ec7051236fc739861b1ce1003e19f8495080606b4007806102a116462c880d301ae3afa2c8c05122ee1bec87e8715037e3af475f8e9f0b223b021b3c0d301ae39d2007c245001d0d8655483371539003e1c0817f067e1254201818f035e06a40d68233027e0d9c31f8da706c236c46db8db520c2003c39e4361a11a41846e383611b8518fe6ef8e011b560d846dd4367867e125420181ad070206bc0d48233027e37dc0bf823b1ba637446d18db306ce37020f8c40303e118be195836907260cac11987348c5b06bc811462b8d264b32313c6890d86459469046238b9e2972106d0150d362cf20fdc20d03f600aa0b8c1712055186e02b8081090e433230ac2831165182e07588090c45125e360849684c3008c130460189c21f92108c1d5003e08422fac5691f4626143ea45f38c323ab22efc37700d5172e2308fcd1061172623f845d0fb117162e38a5c8b7f0d547f745b98066019466580d31d7d11468c984508a37146c5c245af92724b122d3c0eb1cd9164603f91b882b712740ad44b98d1612e22c6c4950a91162e33f91231f3913f627e84a2888f1aa4223420787b6081a2c0d0a9018d131635184c48af715bc86c455b8d2a148e27e92728a17124c3f741f7874a07da283c607089e06dc20244fd897e33ac928446588ca24ea223c2e31801109608b842487f70ae405043b78c0a0fec22383b689b3111c63044a985c603ac25444d78afe3f4a1e2cb73078a2e7a161c2c31261088e0b6822289a7371c71a8ebd1daa222c76f434f869e2f1c9608b44897348ac7ed91f114be079c4f244a9844a2cb2253c2e1246d125e16f8902878f1e541e3448f84a61012238c67d0cde3e92237c6bd212d11a6341856a88972df452f443d8d0627e2212d0911e45105666b917688230fa463e43eb81360fac0c643d7812e0f5a0dbc1b70bfd102e223802a872f042407e8396880b2c6476e417182e22ce21ffc605088611ca1fdc3ff07f50fae0768b9686cf036c1b343d5847a475a1dacb9708f50ebe3388cba872f3a5c1cac25b00550e360248210871716042bf8b87009616042bf860523ea17f423c438784b62e1a1b2c68b03ce3eaa04ec6ab23c21a74895809d0ba221021a8c793102d0cf600f8667056a0cf452c434d878a136219ec01f067a199c516433d803e199c3449019067620741e0836b0ba2288219bc667066d0cee3448cd2866f007c8d391e0864b159c0f389e8863717441a84319804e2dfa007c301001d0bf626189d085231afc35e8ff700d606bc3608291175a0e2c33e84e90ce244dc1bf42f98d7a2aea179d125157d0b6e06d8cee801f0a2400742cf917244aa161c3c507822c9a072c71707e501d603a80e4856b171c15a42bf816a058c865818c856b007c3448667203220741b5429f836214047d7429d897e0f44634826f87c20f4493c426b8bb2399a12fd20700561a0c20484f884b3351425f893918d20472125c32b049108ae15c810d22d108a689192d0841f0ae468d4207a47647e2102c24f138907e621692f922b507d6071827e83d30a141c18764839307340098dd6830f48d4988417189fa273a08dc6a90d0a13d4186806a821f1af48f6410b9012027a083c5a7108d028e274842e813f075c61c409d813e44aa038c67f0bfd01b617c81f92585017e5dc899703722c0200fc06d003e0b5c34b81870d4a0c941128319165a04ec8428ab90272257a00fc01f067a01c402f92ed02321a842ed869700da0b5c8b985e50d961b141674071803e1a8419e869700e21b0416c86f903ea0814501806d013a0a7c47b409d849601b416b809d003e1a8419e820e813b007c19e805f097e041c4e8895e803f017c04e869701461b0416c806d240a24f481e81f5040a27e4085801f093e00845ee410b814601b481e820503ea1a5c16c86c113f20c94354893d00be0b0c49b85831962249449186cf0c16042c1168b70821707a452240ff8c324362051c05f030e1a5c03880a300da0c9416b810b127a40f4354811503ea03fc305810f1192178c0f18ff1059d043e02f860b207a0b5c192818715ee1b5c12c40ff830e027405182c300da40f40f29205127a35fc0b888330fda1e8c0e48bd113c22f54153826a81470464038c06d240a0b5c19280710d52) (q (ReplayFast.packedGroup 6 0x37640718f05050a3c2404c87b70f6a431c87283f51b923c3a1facf11019202dc2fd83f501163bcc0ea8c9f2382099c1ab847101190fd622d846104f336441d38f0a8133100c78880c9017233d425884b708b6117c32080991e1d07fe0cb8f110906100c06480b903fe1edc3ef84b108b6117c2308f0f1e1646d48ca41ff805e100c87e846882f3015c78884830806032478b8ebb02f23c3c1d1845f096247243db87b504f221a42c841799e2e05e478280e31d76015c2018f1103fe0fd43e887b30fba14da1facebb032e3c442418403019202e431085cb1e1609e43db87df096214d422d8513232909e620190c707ed07fe6ec802f1d7601f478884030c3e1bd4234417980fa015c7888403050e190c16d8eba815b01dc7868f15015a3c3c06f8dd91e223c5420181ff02f23c2a0ffc4830066276a0bcc0471e1e037c788817903fe084613c8595042107fe6ec81ff1de505e61d18f110906100c8de40ad81c23c1478884830806032405686f50dfe41ec39f8179096239bc1ce845b1b223c5a056c0e11e0a3c442418403019202e467a80ad096212dc737845b0c823c5c04cc5f71b2218e42d5809882f3100c788848307e502b675d80571e22120c20187b70f66431c05690950c3d02b60708f0501be376478880b9050e3c5c2fd80ad08a60e7439087ae815b037c6ec83f51e2101de7888f15090601dc0bc8f0f075a02b472080df01c237647828287071e3c5c3db8d9121fa0fd6236843a815b3c547888483015a1c1438590fd0e7e0e3c78280e307ea3762056cf1500ee05e478783ad015a37640718f05050e3c5c6c885fb08b63fdc0458ef3091a075496f40ad82f23c3c0568f110906100c06483f50dea1bfc3ee873f236d11c60c08ea887eb3aec017840308d105e6788848308060fd43db87b521fa21a487281791e0a03840718e411d7637640178469a3663c4a0bcc4031e2233d467b8285050e3c2478b84691c82117c0458ef303aa05e4785804d1c9e11c46ec417988722b04289851702fe05e4754447181720e94214802b081a3fac2da85d888d3037c6ec8f171e22244421dc7f11e150fd62018f11019212c422f845d1c823c2c0708f05050e0fd203bcf111e2a120c03b8e4101be0384782838f1bb23aec788840301920d9c02887b70f6643f430f800300c90e3e2018f11019212dc7378641071e3c5a03bc0771d750fd64888f1680ef3c540cb807d1e22120c20180c900ee04c429c87b30a2612c422d845f07e901de20180511bb201dc2ae888088073c4405c8cf519ee103c7898423083a105c6ec8f0b1e1a038c06f83a512223c147208ebb1e2e190c2a9828708d23c5421d81970fca100c27280531cf511a67888f13084637640718f05082e3c3420e8f0b12223c5c14384851d76154c06f8e4100fa190c06480b509d239ec02981430326230c534845f08830ebc787443b9e223c4c20e8f0b0846376402084171e1a0e944c388591d76154c071855d06fe0e4c05d8f0888073c44241807d0192230c29c845b08be144c1facfc51e1d0dfe05a80b710b2261c1bf43df92223c321d7c17f03023aa407687ea871f16b40b64367828e3c4a169c82924ad0b1e22491848517181c13f8095091d083e04b83df08f103fe2b780fe8407108c41d40d38c2219ec35e86710cf219f435f85c70bae080c31a80d3041e01ac8fb827f048a090c0aa420f8cfa19c4360820f1a3642141bb9099048644ca118c5eb0c51081e30886930136081c7d28fa708e20ebc33c83790406034a103c2c70d8a310c076828b01361a4c10381fb079e1554630919306b228047f74207988603b4745820705a615dc66791f9079e0914015825104610b4e745828f188603b416386c505161a4c0b584c7235d0b1e62182031d160b1c0b2918508824aba163cc4301da19cc693820323f20f3c01582511d1609141038231834a007c121815104610a2e14585731a4e0a36129802a85170f3c26c428984062b0a109c2430466084a130c6c1140240e2118cc4301da026c30883b4837f0bf41ad84691295066e21887a88043094412d802082bb0cac72340d38d26165c3638684814f14944ee40a5814a029c6e684171b9d029e20c841b1dd902967728dcb08463b9a007c24501a6003c19f805c801f003c053833f048a3712007c0a7067e003c12280d31be5003e00780a7067e0b1415b82c702ba02941228dfb0b3e08cc6ec40a5858e0adc162833f001e0574053813f02fe0e047e5879f0f421c5483180a50336154c707419b9bee3d8411882391e22468c77a415d9f2a16647e5879b10d23e5424383a30c7617a4319843b0352116c0c692392115034e19f84990c8e100a007c0a7001e0cfc61640a7801e0cfc09f817f070218fc8bb86fb0e2a034c05280a71eb2154c7ad40a7827e0cfc31f91770df61c541c0817f01a602940df81910dee439437a907b014e372419f84e91eaa05fc82285531cbe062c75940d38c92034c0ae849d0805057619f8ed281a70cfc324863f01a63b2c24c840281a70cfc14582331d75029e324800f02fe0ae416281090336029c06980cb01ae0d9c7748e3b031602842018ea508b6126424e8ee51dde0e8c130879b20ae21a40ae843b069217a4576426187ea08cc75f419b867e1924007813f02fe0b148bb86f721ca066c14482610316100c58882d30932) (ReplayFast.packedGroup 6 0x4fc000803d01d6007c03d8b8500ea138c12b4075827e0d9c6ec8001007a01ec00f80eb170a047403a8f15011a0f4c7d08f110aba15448aa84ef105619dc784835b01760e4c1fd818c811b03ac09f83671bb201de00f8c31170901d62148c3080cb007c090404788be12c2022c01f0245000605a80470cee000472080df00ca05fc022813f05a60b5c02185ae808b000472080df1bb201440708f05008a3c5475d81971e22154403b8483008e100c06480b500ea099c8c181e90dea1bec37f8f090e2a1cfc2df81c70fa23aa4152880680eb000472080df1bb201440708f05008a3c5475d81971e22154424180470d0219dc34180c9016e33d40f0825d05e60d4c7548f0900fe0e0c7f240658002390406f8dd908060324046873d21fa01d42dc902500ca3c2c779802d042101d602380011c82037c0f0807501ea02d405b813f05a60b7c16b804304ba023c08e408d8002390403a80e11e0a037c0228f151d76065c7888551008e032405a897303820e0c09f8f0906220b4a000c0451e2a3aec78885510906100c064807d015a12c43da87b30f72439438a80af12e602240008035005e187c7798dd904723c14151808c815f3aec03b80b502fe06041fb40ad9e22118478580771e2202e422d845f232a3c3a03bc045008e1a0c289852b00ee05fc02380b501f20d640ba40779d763c440228f150906011c06480b50aa2065c0568f0900ee39ec29987490e8207040a18f12815b011478a8f11015a25cc1c18f0501c637646d68f12815b011478a81971e22154424187390fba14ca03bc0f5032e0c4409e8533027e1d243a081c080eb3c440228f151d76154406f80c91cf6495c925873d21fa02ba022c0471e2201d478580e9008a376466586f50df61bfc83d909b0e2a1cfc5f98f0d09d23c4c73d807710423c24754819f01f23aec2a985190b9205fc64c8f0e808b03a403a8f0b008e100c78880c9016a038c06f80ad1e0a390475d8f0d00fa11842748f131cf6154c029819314c23c5c01e80450e0a1c1c852879d0e2a2084287924b1d5213440bf8c5d12d5011602386771e2233d45608c4f02fe06041338ea9008a049a074c0e91d7602b478684e9026b3c4c0a18e7a815b01d478580df1c8200dc788846117e61e6c43490e5015903a603a8f0b1e22376407481351e1903a6274814480eb3c4403a848509020f7c78b40af9bb2100c8c140759e2601d40748dd9015e051c75d40e9808e19dc341804101d213d41d2837e81d3011c33b8683062203d4274814b142102be03a804708063c446ec8ebb0aa602bc73d831101ea13a4786804b1a961c5438c850f09a203a40c88ea906aa40fa074c8a102fe039600f8124815f3aec20180771fce026637d918280ef3aec0c9804708063c4406490270f7a208417d80051d523fec1c0807680eb3aec78480af1bb2038c02083931e2602bc6ec80e31e0a0e0c14281950132390403e804708063c4405a855300ea04fc0a18e7b09d220a4786898700ae0e74072407580fa40a443b8075108502be0ca80991c8201f402384031e220324028802f1e26154c0a3807723661bd437d909b02621c541b184b50a32423c754817f1cf60d6463240999e22037c0708dd91e0a3aec1c181950a2a3c4a03bc553028e33fc8d9404788063c4406480771e2603a46ec815f1c8203847828ebb0aa6051c04c8f0b037602bc02391b31e121bec1c181951fb906ee67a8cf7090a120423f8f171e1a3c3c27084e708da4622023c15f1c82026478580471e2603a46ec8ebb028e3c442a980e11e0a01dc20180c919ea33dc05791b322b21bfc32086430e7e3c5c2588bef08b6427c2d240af81323c2c75d80e91bb201dc7888cf519ee00140188ef3015e3c346398e7b09d6138c30540af9d7603a46ec8f1300ee100c06484e91cf6064c3fd40999e2603a46ec815f1c823aec0a38f110aa603847828077080602642dc86fb0dfe1c5439f838f015e3d3c1c083831e12400c4f6417988fe3c3a0afcebb01d237640178f1300ee100c78885532366051c37b86fb0dfe439438a873f096a3aa40af8f0b0376116c22f81788377100c78880c9016a0224258847f0881057e0748dd91e2600bc20191b30dfe1cfc37b90e51e22154c03b80b51582172422040e99e2601dc2018f11019202d406f8e411d76154c0af8f0b08c203a40bf81811d520ebc9178f0f0a2611fc1a8843881d3037c7208f1102be3c2c23080e91e1a3c4c75d855300ee100c0648ac10e0e1c2c38a873f096202bc450814309d239ea0afc0e91e1a01dc05c8cf519ee0e94214860081d3037c720807d1d76038c7828f1300ee3c440648cf507ea3c2c020843b08b6117c78783a70a42285480080a70a263aa40c081910376057c07380e9021e13ac73d41bb8902015c2a9872f0e5a06ec39f859d0e723f5415281c488773c442408ebb1e2601dc201898d0f6e1ed4863886921ca29ac056c0df1c823aec06480b5011202b40bf81810a260fde9178ea887eb3aec06f8e411e2211844c682798f6e431c6ee41ff9d5205e68048f0e815b032405a80891e62110204cc0df1bb23c3420180c90066019437a8f1120f62fca03bcf111e2a01dc2a68f1280ef3c5403b8f0d015a390475d817900fa015c78884830806032404c861f0f6612c422d845f08c209e4787409982f23c44241840303fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf43a0873f218e1074092807701d23f14258845d1e1d049603a805b1e163c4401b8e411d76062c7548191000a152c0bf80db03821cf487e8ccb1bb21cec82b85131b1a405c0228e7a81d3121423f8f1703a63c3a071c07500b63c2c78880371c823aec0c58ea9032200142a5817f01b607043a0873f19ea33dc22d921d1e26234c20e84b1090a074c78b405b806e390475d818b1d5206440bf80050a9601d478880db03821cf487e805b01c6376495b918281c73c4402d8f0d090200dc7208ebb03163aa40c880050a9601d40bf80db03821cf43ce8f13082e049473d804509a2143a02dc0371c82010c0028001074a016c6ec84290aba01ec52e810d0b8e202a02dc0371c823aec0c58ea9032200142a5807502fe3c4406d81c10e7a43f402d9182811b116c23681790961016e0468f10806f00140bf854b006e3c2c0718dd91d763c4404680cb00ea3a040a286fb1e2a1c5402d40e39d763c4400280371e1603a40008f13010605fc2a58075031a038c78684170902049473d814b1c0904960c9924b00221ce2071c04b0852038c086807a806f00dc074c0cd1d7500de78983b9024a39ec01b816101d237620b0cea9000a152c03a84211d021bec38a8143896a3aea09ecfc509dd00de0928e7b02fe050c7868413073e04f401b40e99862011201bc03700ea03a43948dd909a201120a1cebb006e05fc002854b00ea000409e80890e0e1c540e08197032a3c5478484991c1104f62308f10824b05fc092870715823c42092c17f000a152c03a871524963aea074ce8101963042051c4e91e29011e075801f22b900266ec807500d100167888f1301d2002404c8ebb000a011409e8e7a802341ec84d83f3002204b2002cf111d76036c0028f1501463c2c0258009081e01d46ec814302c239040928e81028a054437f81ad0e7e0ebc787847f008d058606d8075000248b40afc45b08da3c3c23f8af2828737647888ebb000a3c540518f0b0012103c0bf8145028639020a2c0db00ea00bc74086f70df6439438a8089208a12d422d81fe828705fc6ec8f131e22062c75480f5832225ea002cf131e22026407a817f000a39ec0228dd91d76065c4bd400581ea05fc7888f130012103c03a81a1028a37640a1909b025a3aec00290fe828b04a429880a31e16002421484f68287103c03a80d70dea45da07ac009013203d489c8064824b026403a92b908e2233a07ac0a31e16026407580ce81473c4c7888009081e026403a80a31e2a15342418ebb01ea39ec0228dd91996415437f817f0e7e02bc3ec40f58906153429b80db00ea1c743a487b90e8212c407a924a81473aec1dc80090132049473d80a3008b03ac01e814b0089049600481251bb204f603c81931e263c4404c8075003e04845c2817f01da22848468ea8824b04a47888f130aa6036c04c807500c2332c0a886fb0e2a492c0bf806481eb05fc05740f39dee2fca057c00108b611849168e4080133c4c0048f0b1e22107407940538a9e1d148d9400980a63c3478980f51bb202bc22d8f111d76120420d898d0f6e431c87e83f3001246ca057c0531e1a106c04c8075000232741d38f0f015e3724720879f21a2062c38a8ebb02fe3aa40c888a11e2103d678980f500a63c34025809900ea000403d814b1d76007c73d8193024a05fc09e8c9d074e3c447878417114241646e4413d8096026407a801f024a05fc0c98f1300a63c3403a845b1e2226342e088a081eb014c04c80f101d63c4c27a86a10fad014e025809919ea33dc40580f51d52014c067802501ce03bc0758e7b027a15c45a9413d83320e9403a8d83081a29749898f0f018a3c5441085170e36415c0b0834904c9033e00f915a80a7014c04c804b1016163c025880b074a0f943078cf519ee17642d88911019e3c5c3508f130bae0a7c93440538132012c40583a503fa0f9410380f51d5201fc22d807502463c4c4888f17027a052c1228ebb0bb6171473d8f0512ae3c540298287060a3c4209ec1f712223bcc78983a508b6376401885c70b8a360c78a8f110912153410140f58132038e025880b01da333c1d283e50c1e038c0c585c72281038e025880b074a0f94307801f1ccd026603a8f111e26038c07a8f0d013239ec09a813d0286054448941439e2203a4789413d9e223c4c07180f51e1a026473d813500a63aec06d85530326220c0a18f0b027a0eb417e8b151e1d050e7888f1301c603d478680991cf604d475d85531106064c06d8053074a04f61228ee31e0a3c5c7378485050e1ba209ac053000210742118f0b1bb208fc122891119863bcc7828f17021a3aec06e8485050e190c2a981930cba3904868845b08da230c0408f0e8133038c7898f11000202642118dd90296330a04ccf131e22038c07a8f0d09d23c542a680751226052c6ec8f131e22108c07a8f0d09a201d42748f150a9a143c38c80991d7503d67898f11082e038c079cebb0aa62cc2071c40f1e263c442688075000248cc78680e3021a30c470280f281c748cc7868bf9081e3c4c78884d100ea00049168e4101c63c2c21680f39bb2352c38c850f01d3154c75d40e397e600dc23083c681934a4c23a40bb90423aa2057c41b0746121c8de8e8080eb01d475d40ad88be433a046c4231e2501de5f98f0c80eb04d41b38dd9027e000403a80f31c0a01da03ac3671bb2) (ReplayFast.packedGroup 6 0x2b32069c155220601aa046c5dd1a8a00dc25f80d3011a328c2ba831924f103c601b800b097e1a54618819707b60f441ec80f10d8a19e435f87090b8626b4035811b061a1f32078c197186200dc25f808d01e1065e01b86a9097e1a540cb813716460ccc18e86c503ba49420cbc4bf0ad630c401b800b003e02dc0cb86c50cf21afc384819901360de20ccc6a9097e1a5492989ad084e046a0cbc0370d521a546188809097e15ac00f80b7020a03d6851802a816f006408e40379862351417082e3016e00ac1e583a5209646741e6867d04de0b5c00586a9097e03d415e84f524a60c4c01b413d95be407c53240f59a8a0b84171802b074a412c16b811d1a8a0b84171802b074a1a5407a813b251903d605b8d4505c20b8c01583a520960b5c030817f1a8a0b8417180b700560f2c1e683a52096467433e826f05ae002c35484bf09de13d49298313006e017413e92af168e04f424e903104263abc7698f6101ea37ea05bc6a9097e351417082e300560e9427a83090626002c16b82df0796412c0cb867d0d2a066401b807b016e08fc1cd403780ba092459b81e5006d066600582df056245220cbc2e105be002c308828882f3109c8aa400b897e007c0bc82e105c635140058a8d00560eb4825919e8017007c0bc868105c20b8c6a286070d5212fc2ff802b18620e945e2915509ea047409d800b011e212c30386810bfe002c13991ea8323102c01590fb12720f34630417ba33a07d403d41798d7a328c0ba8d45093d05d625f81050032137a0a4c4291d71006600c81390d5205e2012c149042d00660ba84cb02720b8c0138019004a1aa400f81210d2a3ae416e8259093208942548321065606bc4a98fe082f3109c75c4175865e04e42238027003200943548eb905ba12646f4416184a2008a0afc18906b5056e0ad89390242103452e84bf1e71056e977812082a30f241db41459f123e3c2cf8f2682874a545f2413d895e056a042ca43010904d600f8346825f1afc130412d8af2135a094c32f094d049e196924e824b18c48f9411f875a124c68787e081e71a9412f403f807e078a078c3d9053903b6264833881d32b5c17a40e58d8a148a06dc0db166d038e018886b0c29036e2ed868f1692171c417820c81a309541bb40cf8d1e1c42065c2b906d20cac1c940c9898214bc2358aee817727dc54b40af91ce2f62056c5690669028e2ba8596811b1a4c5da407985fa4b2203bd0fb127101d65898bcb0372269a036d19d0a350196349892a80c3010c076818b0239016e15c91d880a739dc09e40479ad237ea01bca1b089500465258ec680130d5c85940058f9e26c43af4001806e004478580471e1a000473d8f1118623ecc6ec805b0906028a000c0111e1601d402980ed1d5201840008dd900662ad4004400180a6004407884df006e019403c80471e1a00040028011006e157407680ef004e00640128cf500ee2974720931516da48b47fb80c880c300447858f13083a3c42029c0111e163c4c01b8053084201b2029c129002200dc0298ea900c201b605d8dd880c33aec0088f0b1e2600dc002854b00ea0004030808d02a21bec38a84b51c82010c823922d023e047417e92d900d9014e0578f1503423c4c09480111e1600dc002854b00ea3aec05d8dd902a200cc04680530dea1bec84d8719025e143c17d84d113fe02b40bd8d03067902ee01e8c3101c902be0948011006e229c09384df015a054401e80e4815b048408f80490df1023601991b2808f011c0088c30808f00dc0468e41015a011c73d40ad8252023472083ef00223c2c002807509ee14ec2a18e951d5203cc788408d9e223c4c0088f0b082600dc002854b090202bc06882790961004678880bb1e1a3c4c01b80750002120420b80ad011a1edc3d990fd01963c3c0678e411d0237640228e7b1d76064c00840cf88da48b2046c0bb1e1a3c4c20b8481000a152c03a80cf1bb2035c04684b11c82116c74086fb0e320cf428840cf81763c3405680cf1e2600dc0328ebb131a116c03c8c9c819f00dc00f91e681973c4c20b85bc815b3c347898417090200dc002854b0002032c1d382fd1e1e434472080d10159032e2688f0d1e26105c24080050a9601d428787cb0f3a41ec3db8dc91e1e157429d849513ba465c22d8e4101a212c205dc04b1e2600dc002854b00ea000406d80cb1bb210a403d80cf0296134473d8f110aba04d428787cb1f0e14ec84d922f0175032e78880e31c82036c1d2804b006e0014065845b08be3c3c2498a8d1f8a109c60e80cf14da17342c440cb80ea3c4c2118e810dfe1cfc37d8715019600dc002854b0962120c23f8f151e1e32640a18ea881c73c4c03a8f1101c6376406b8423082a0232071c0371e220e9402580db00023c4c0028cf519ee10a403d80cf029615740ed84dd1cf6297409a84af1452455a06dc3a5009600dc002854b00ea000401280e701d603b473d8ea9033201dc720922d1e22036c09687230e7e02346ec807b21f615742e283e8811b00dc7888001245a3c4c002854b01ae108c04640db80ea103c2148dd901ae057a03bc0eb1cf603b4754819901ce00142a58075025a429439e814280b700dc002854b00ea02bc6658cd70fb100de7898cf719ea001401b8e410002010c07180a1113a01d402d8f0b1e223aec0c58ea90322152c0bf80db0382)) (q (ReplayFast.packedGroup 6 0x6e4570403f807e00649068c30807f00dc719801900163b34767845f007e016c76584171da1016e76780431d9210747684043874a482a01fcb37066e2c6a01bc01118da0064005922d016a00dc01f88291862482c73683a500ba246a01fc037002231b400c800b022630c490583a500ba2cdc19b8a7d13ee287a01bcc31001604d40898011029a48b44f680b918da006425f83b924163e0480d83ab074a499401b856309aa1b2c92f89ff010900de27b80110032002c7f6817304aa27fc5a48075014900460088019009a12fc08b84df007e041424f803704a608a42f340378132046400881050016378c12982e88023026400c810d0086045c03d804d001600dc09a89ff12aa0ddc5258f4b1bde051c0084037813200fc25f84df0032016c08c804d00161a5401b8fb107a2375201bc4bf00b6041408b86950056428c02d8019006e019421992c6806f00fc3528635097e010c08b8105001600ac26f8019021a01ec026803709da13ac65f818d188647dc53682b5045649a45f2834f046a3e3470c8f8b0152051201bc03f0d4a18d425f8043022e0414005802b09be0064086807b009a00dc0618a3f08b23fac62192e314da0ad415c822b24d20d3c11a8f8d1c3203dc7c580a988360a4a01bc4bf0086045c082802b09be02a4482918f0192026c15980368153026400c800b015243dc7f590da815300fc3528635097e010c08b8105001600ac26f8019021a01ec02680b309ee13c40548fea816700fc31a84bf0086045c082800b0056137c00c810d00f6016c0268fd7050202a68c2847d14da0ad415c822b24d20d3c11a8eb71c323a6c7bc8f2901aa0c0a04cc03f020a013408b801900164c0425f84df021a04141e883a51baa284201fc4bf09be00640868043022e01ec02d804d0016175c01f8098813f3d2c6f784231e91026609a91570132310c9054099874a0172046c00b097e1a54352809f1f3d01ee03d80df0319016e0868019001612fc35f86710d7a496422b806b208220ac66184f305222c44325404d821a006400584bf0d2a1a841a09259009a1b0433e8377023e01aa026cc31021a002c25f86a124b20e9408281170d2a03d2021c10d001612fc34a8aa5022e04140c580430d4230c427a8379074a03d2021c119020a045c0868019001612fc34a805b00861a94257804d238e055404c404d8016016c08b8105008612bc02691d913fe023405486c1149634ca054c117020a12bc3528119001612fc34a80999f3e026404fd0a305d1026608b86a5021a4bac42c408da21e0ddc1aa8f9e8087010c00c808d11f2179a046c0430032179c02d8105022e04340058aa5003218441e881fb02f60ad4736895480b70434005813503160ae464183990d960f52026c04303161a54303846f00b61b7402683912275016e0828117093e181c35e80430232002c34a8c31246a095412982e90056064413a87bf2621013634a846f00861b74005805a80870af408280430c1a04640c5811702a6043400c800b006e09fc1ba81e5009a1b5c368813501322304436809f002e023204fc02b075a0954227915702fa02d466184a0813318340c5827f022e041401b804300160dd4026801904ce026424f89988133043436881350dae1b140f28375022e0414015811903162a940a98695011a0d643df86e5013219344ff81350c82027c0598e8d1da60c0405440b393fe2f9409a8b490b3e02cc765823f074a264a059c055026a19040ca80a91cfe02cc180823f0102122c0cf40a994e223ec0de8a96813f01547418e491e8e3cb47638f4d032601f4066828309164142046c9ff0279013634a846f195204bc03540438d2a3b0c36c82c109222a4a012c025066e194200dd271003246ec5fb40198ba21794005801b003100de0ea827e80370cdc00d401186ee004200dcc310772050a00cc5e518620f6400f800b036a0b9452b400b8032006c0058c31009a007c0f98425016d002e04680f10086002c01b85e7007f1b6493a40378d8a0572005c019047a1a5425f86a9001600dc04680190086006c01f810b03ae0124791403f8d8200fc0aa40438032080400c8043044a027a021c043006e4aca04fc23d088d010e00c823f047a055200dc0372096344c24c801b24e6102409c904b097e1a542db8a188037344c8258499026e0064046803700161aa425f869505fe0ff409c809e8033006c618923d0032006c0468a6d24a1006600d813717f230c41ee8018803712fc00d8c3102f2006c61886a9097e010c21384f4808712fc00d8043015204ec0058bf918620f2c08b810500561a543548a1505aa428a054c4bf09be15ac0cb4043801602a400d8037008602346518323240210940ef8c31085a0ae412540a980860c8c00d8bf9006e002c35484bf0d2a1b1c36286790d7e137c2b589ad016e01ac64b837106de031c2c0840113ce13bc08d8315259602a468d40438ba2006e021808d0036184c25f80370d8e1a547ef92c68087023400d80f10c1a179a00dc19900360074005808d00862b0c90a858304fe034c2d482431add067e836905105060a1c73e419981a630c400cc0370d5212fc27a916b074a126452e801902731b1435f8a790ac641a200cc4bf0d2a328c48189090031034e01b800b0d5212fc34a81391862012c0bd80d3101203d20cbc01f016d034e35f80d3074e) (q (ReplayFast.packedGroup 6 0x2962049d0150cbe024c3b780968127024c35985d1062e24ba04bc01f06d5024e47286b3202a1a6c35587d70ba228d2046c4c9075a2f12042c69503ae0e3200ac69304d5001600a87e68007000c00240818006187a03fc00305b501f60018cde80f7000c70e40158006005203ac0030261017e00190cc80bb000c829405b92ca2b42026c0bf04e101260f3911e803b1dc43a98e630ba22f9200dc01d1762006c2f28b2a803701d45d8801b0bb62e9a00dc0490036007c02e8a46809301ec5d7801b00ea2ec400f8a470d1e017c03e8af50092016c5bb812b009a2e94519898a80fb01d45d88343003501ee03a85e11761006e00d8bb100eb017c895401b803e291c02f85db174e01d436988af22e6173c1238a9117521b84166804923622ddc00d89d880eb24d42ed8ba7003e291c02f8ba500ea0d0457a85e1175e12b461883b91aaa1fa466d40758bb62e9c02f8b770786136c2e787c510922ea202fc05f174e01d42ed8bb080eb017c15a8ba680bf103c2c2805f126a02f4286850916ee2ec45d286d30b9e1a846188bf722e64bbc2af83cd14b9017e03a805f152101d6197807517621a445ca86a3174a1aec27d86c509fa2dda03ac50116ee04a4928405f85f6017c00f8a470b9e01245d48b7700ea27d48df40758fea1dcc88c405b948e0bec02f89d903ce35ac3b887531cc6016a02fc337176101760248b77152201745d883730016276202ec40f00922ddc34a80e51645016e2e78ba8803b1aac00f801c8093007c00e85e50092007c523404996560f0c2f8401d948e199c5d8400d8d920e6441a4009a48a0bdc2ac40038006003440e90150d3622dc2e3801d000622c41b98008803b216c001800d103a007480a869b116e1acc005889f0a021744446401d801a2074001885710e1003637580038012017443f800d00fe000c45581b90305000e17588cb000601ec03a400d80062142004c01f10cd000e465805d0012007c43f80030bc201f442d8867118a1a3c44740038102003403e805f00060074629809710590036024801d0006003406280c306f6016c04286bd08860232006c6a1003a000c348800d19ca016c7f78ee1010a1af44c7405b803a000c02f807f010201f4716804d10fe21d4451889f06be321c43887db0f0638ac8e5832910cd003600e80031a3a2804129805b1d2e2324006405b800628c47e291ef0093017c02481a903190126001801d00be16343508691010201f462a8e2f1fde03ec342854900fa0204062849d0932498445b8c711c8608d4725401d803a310c1288167003a1d2c0259230803b1b040018d790149000e02f8a530005003643a805b10cd000e0018207058e02044588295117d000e02f818d0102003402f807d02ca33947298e390d7e35e404c838302d2013402f8691010201f40068e4b1c8a09dc6bd86b70005003643680490125000e26386bf010201f42948e4b1c8a428c120828f1b320994040807d1c72093c4cd82530c0e000c006802b1192042415d8baa801b00742bf89eb0a0d000e00680030156020403e804b093e00ac0db83a50b32396c1fc91670dfe398420d91b28093081412982bb0091017e0c58c8f013e1b4430692751e4a01fc04088a300be227a04fc09b013e0296462807f010222ac4518893192a01343d68cad113d027e0c588ab118a026c04f84ab1125027e348807f04f635ec35c8eaa813301fc4398cb3003e217a04bc8a321e61f4c03f80810a3e33ec43a4093959621b429391ee811b06947e286910d4221ec27c845101863b82004c093156200240464085940228bc0be4009810201f436086bf191e00240428c548013323c53d86bf0d82026c004826500d6031422a4093811a4494647408d803e01d2042ca2f025d01ee7d48c8e80eb09b4502405f9ac2321a02ec3411195016e03f8cb280930a2c0248404807f1814239847b012e102a012c37306760ee4618801f0d563484895869b0636267a00cc695003200446188d45004a184490d83d10bae00fc35e8573051a09540778b530b12061a01fc55d004a002c90d8c310032496c2eb83d1077235140088543245e17144ff807b1296292c5a4803f0dc61d645b98bb117da2fac21a8462807f35746ac84171aa50096618869524b600942b09229141a01d2012c02524b6184c6188019007e3e0402d834b0ab9016e01282fd1a8a002c34a86bd00b61a942bc8de304a617646ab92d905d1016e00c85e6807f009430980110032002c02d80930aba15042a180c7007e39ac8e18673238a007c0ad403f80160064008802524b6016c2ae8543245e351417e8fe9037e455c2a08093007e27fc52585e700ba15f409a8cc3013d01763528d45097e1a542ec902f0119016e8c08024807f1b042ef4025804a30c201bc0bb149d0096012800b026a053401b8019097e010c93285e70c1a0af489d40258022006400584bf007e30c47db8043241a009402f807b00ba016c8ab405d98a201745a4407b84c627b4971902280bb01742ae854302ee1b9c5208bb322e1016e1bb8a4b00b501d6005869509aa218c2ef405f93fe0cdc12a8b3706ee26f402dcf451e96105c7a440258032482c1d5920d0022002c25f8695004a016c03a805f13fe181c23785ff0c9a1b7202fc05f0356019203ac04324ca052c02e406593022bac0dc8b5880b72cdc19b8b2f12fa) (ReplayFast.packedGroup 6 0x301c2a98bb7066e2f1a001c08b00be307c03e80a9181e0a0c02a8c2701ba022434a8697109e04840bf807f185e000c61984850162116c22e846118462fec4ee80a7103e144c60180e701d6368483c40038112309c0548c0f00aa01f4141808b0d2a01fc6178c17016619a43378691000630ac10485d109d223945f783211069000e0448c270152303c02a807d0506022c03f8c2f016630842e8848117de306c0018c068163305c045807d0152303c1418c2701ba022434986950ed212cc13387b70f760024880876718160ab430a838105f620d203fc07f180d022e613805f183e022c611845d08fe1b342398089016601f42e88643186602a4607828300aa037400786930d921a4434b8c07239230bc5f78c1b073246840ca8ae715ca2bac50385d500b9022e04480b300fa309c2e886430c7230ca02fd0e100fa02a4607828300aa309c06e80890166109c6108481011602c48648c230d2a1a5c6e490c7172e018402f80eb1b3d02c6615800f181601f436486910d2a1b3413f8bfb04d2158c470408b81520224059800f084e022c0648c210492174431c8c27090201f40548c0f0506015406e808918460e8c43290c7029a02c402f408b811202cc05484271842303c60581cd00fa1a1c87a92ff0eaa2fec8b380d2811301f405486930d221a1c2078089184e303c0458c1f017a302c2f381cd0b3243d497f875517f6459c85690c91842308c24091cc817b0224870408b8112309c20e8c2a811302240458d651b0d022e044840f011608f46a0408b8d261a442f38599011635c40548d0900fa1a1c671910b25fe1d5462b91672192451c6be408b8d261a541f180a91a1201f434386cd074a42b48fd914118ae338c2cc92fe8113103c03e80a90d261a5420f8419011233f468083e3215a45d4488845b188a333468a82870c861d82044c419083e022411e8d350d2a45d469b408980fa108c20786930d22179c67385990832108c20f840f22161d348728d670d261a541f1845b011635d48568c5a80fb003c6928c13223a02f437d87150dea42240548cf10d220224066817f1a3203944aa80e919a20734694807d11ca20d417d82191f921bb448740e9801e08f468c40e5801e05346948c6f1d4232aa066c00f1a4a304c0548cf1223a022434a86970242003c692911d0d9234640a68d2918de32ac2b18dbf032614542a98385030a2e0a044c0bd0dee439409f800f0d261a5434b884f024205fc0668c49005e2b040448d1f08b623aa066c13f0d2a1a5c007881f01d632ac0a08c6e817b003c34986950d2e1fc468f80bd187e393c8bb8cd1189204fc68c8009109e048404d88ea817b003c2118d2881632ffc0c98c06815f02a40078c271a123494671911d20ce442a054c0a9046a3502054c235045a003c066911d017a1b9434380a90d261a442f3840f19aa30fc37f873f0dea41ec018800f1a32087c1108be5015e02c43218d4d24ba074c24d8d3b1b9234da058c6930d221a545cd80b117b102be34986910d2e099c12e862f00d20a9c05740698d261a4434b8069160102c639580b1252e12ca06bc6910d262f6434a86cd0d2e3dec44d8d3508f60c9a05ec0cd0b66174411a80bd0165034e8648fcb184503466768cd917de33a2066c235182d01a60f38a0e80cb0a0c10d8d9280a7020437a400f801e17440598245048635040668c16801f19bc348824304660914034800f108a305c4aa8caf028e351a007c0d3001e0a3c06b806500a603443c4837c80cb034c34886930bce19a43368fc71f2a100427740538d2201a4007824300a6292c698405381ae1b3433585ff01a6090c119800f051e01945bd86690cde19b430e835b04aa2cfc0b38163059213cc18f80b9072e014a06bc0690d22034c121863524d23532032c66f0d221a4c06982330486003c0348b7b01ae286412285e70542035c34a86970d9a4be40fc915d08f61a4434b8687195e00dc0328ae912c1035e34a8697024101a6069823b048a08cc1218b7b0d221a4c2f3866f00d2211403e8d4680d31a542078693066e33540008c17014a00c40e6881d0eda351c56b8a4900d244640f7407d8d2a1a440b8400f84860ae403e800f1a8e2dec3498695124e009446d400f80fa1a4434980d3058a0ae415b82450466090c11d85e70cd21b343368d8103e21004277800f092a385419e407d8d26034c34885e7054208ec1218233048a0adc15c807d1b0219ac33486cd0d2e19b40f8840109de125421781b7077212e45ee407d8d261a445f285e70d2a1a5c4aa8cd50002305c0e68b7b00fa295c5c580e9014501f634b869111ce1a545bd803100fa079c4e988e1014501f634a86970d2228e44aa840f0d0e2dec5278d6d252a13fc06b83bd217a12f403e40db97ae18645ed40d5979a3c7c5e740d3848a090c60b85e31a8202cc066c4231a8d03266078c210b3e30ca05ecd41083234da059c0bd01662cf205dc68f009a362a059c01f1442036c00f8a210d1e02ec5a180b30dc617842f98b46817702ec12a801f1442195c55e40bb81762cdc06483251395032600f8a20817f1b2c5fb40bd8b9e02ca05dc5db016501360268a4e81672d245578097169102ae04e82ce815320bc04940a58126082a051c76f0cca42f204fc3d101450266128858a812f3ee4049c2b5012630c41dc90150cbe196c00f876f21ce)))) (q (q (ReplayFast.packedGroup 6 0x1761df80b280ab015436282471c8d015615c914f0d8a099c1c086df0c9e0154141823107324274882830b00b900b61e1802c81330b7c36080991675032606481272315032600f8a64817b225421780b2808b0114905400380063b12058c003214502be00184968157000c07940a98006043a053c00301d902960018fe0813b000c98a40938006218a045c0031509022600192b4810f000c44e408180060be203fc003251901f60018be880f7000c839407580063242034c00317e1019e001891680cb000c47640618006176202fc0031741014e0018c1880a3000c7df404f80060772022c003101100de00186ce8067000c3424031800619fc21e4025856a0092017c2c30165009619b81c2803b142405940078786001a007c3c30165003600f8a588007000c34a8045000600740078d410166009420b841d1a6e003469a40258006091c6a3401d8cd219b421584f4801f091c001400d80061a4c34a90b08013107405940038012178c0014009801e002405990f10019003e00480b3001a000c00786c90d9a194c4888d64801b00240598003001e1b243668653184e105c20e8c211222307a004cc2b0d261a54004800d1ace0e947a0400d8166107c6c340099aea02cc20c8d86800f178c05940038112000c007911d001a04fc8bb86fd0ece002419f832f000e02cc03e80a916f61744017801d0062190c34886950d261a5c01282a905060a1468a8cf9015600dc5f78898804b1a4c0348025160500c6054808901660024006832f067e2dec017801d001e00cc001911d027e45dc37e876700fa3424057828301c60aa434f8d2100d100be04480b3001e02a401985d1001a000c88e813f22ee1bdc38986f5000e014403e82a7009e00bc68480e313ee326a017c07d000e0224059800d16f600241978003001e447409f91770dee1c4c34880510dea00cc2e8804f0062014c19b82a50d2e00bc01b84a5036601d2017c691011202cc00780a9006617440068009065e01f40038003223a04fc8bb86f70e26014437a804f0062014c19b8be5194e00bc0714053854e07ac0f681cf0edd013e1528ca519c60e0c321808101a100ce11e8008803b1a4c348869700662c045078a71003a256a019c6950d260274581402f81120034343800700fa20cc3d3869f0c86000c007911d027e45dc37a907b0ace4a545f985a0801b002411e8009000e003c001911d011202cc03e80a90d221a5434b85d1001a329c0328ccd00ce048437a86f702fe426c872822f188a207c03080eb191a31ac387814121ba2552006c6950d2e0484141802f0c86003c88e80b30d2619a433786c90d221a543668697009e329467680530732003466c8321032a0e0c0758515103e048c5cb83d7188200cc572914315d5014e65280510e022fbc6338ce900a6461a027c17f0506014400786910d2e30fc07180870dea1bec17d8715026a00341c08701009e3dfc6648c3d0c722fbc65c8cc5212601840ce404f98c632140408bef190100be00786910d2a1a5c6848cbd19c6048401880e302fe0bec09a800d07021c046c78c7a805b17440594009805a1bf43b380a900fa02240018007001e092405985d1005e0004141911d00a21a4c34a869700120aa41338559206d00b6054807d0112000c003800f049202cc2e8802f223a1a5434b806722ee00b42d38122805f003c88e813f22ee4a4437e876703ca003c88e802f0d261a4434b800105060aa4019804f141e174c504404f8d261a443138a4d160100ce34986910d2e2f94505916315fd00be0288009854a0a9c37e87670dea35046578643010210dc6a68d4917de34c2003c00f0006447404480b300fa02a434986910d2e298c003824903ca1744000828300be003c9488caf00f61a5c3488a630d2a2c3c578890b160a141434d8970800f1a4434b8a63001e000c88e808900fa02a434986c90d2a00bc141804f07020cac19f8399055a0d841ae8763059a43f48808c3f00ce001c01990f512b61a7c3b58775060e461c6528cb5109e048400483eb22c1013e03e80a90112000c01786910d2e298c027883505f6038c03f807b161e20f4049407f847a329203dc69714c61a5403d86b5173901ee34886c912aa06f42b18bc6809f003c001911d00fa02a4044802f050604fc8bb86fd0ece0aac197804f0d221a5c531869315520dcc54e404f801e000c88e807d015202240178283027e45dc37e87670556099c34886970d26013c34b8a63001e000c88e807d015202240178283027e45dc37e876705561a4c03d81e717b501ee34b8a5114c500be007911d1a12329c03f807b006600bc0328cfd188a04fc86491771a1a341437f855308fe303203dc0670dea1bf437f909b0ece1cfc3e787d119f23444045832f1002345414384851cde34e40d9807a811720d417d830d204e31aa03fcca70166003c3648381067e0e6403280670dfa1bfc3b3873f1a721f4468a8d110ba22fba032c6930d2a1a5c0168033005e00c467e8c45199a048c09080610012310c10e404f97b2239c348869714c61a4c5ec807f009e364c03286f5009242242b690f4809f00cc027407f8d261a445ec869714c60bc4731405f827e45dc37a86fd21121d9c155826700be2f645f280d70ace072c0248e0c80bf294410a80a520420742001c0030116309c34986c90d22158c60b832f1856) (ReplayFast.packedGroup 6 0xc400c81e5013e004491d859707c2216468b86c1006e0d6c08283950046014415f8fe8806f007c07180310032079404f923b0b2e0f840b3839501da175c019c68f0b8e050409c857a8033007c01880110d8200cc02885d700321b0402880230ae6059c8c68357072a296c04f40338062175c01580e30226043c34786c30eba3e4a018c01f01c60094526802b80220392013c093002e00842eb82df06b6054c00b868d105a1f4c643843102ce1b042ee85f1077201748ed811b028e18aa010c2df0d1a033c15390650f320d741ad8153190e0d9421880250b8e050407f80ed24de317a00bc163002d00664ae801100463a6412d86c1003202e4010818d2472457c0928227006e0d6c0458a03004e03f45f0849f011a03741e785e6804f049441580270ce606fc0db84f6804f050c4158a03024a05040158033004e04142b985f9007600c42398149233900ee2008410805700ac05483a907fd00de09286830cee1a040df81b709dd008605c80110046110c8af40198022008c00b818d24720064010809101be01641d683a7017900c69338001008e167c8d58e848043096c8f480a102be0b9c01f40198022008c91c818d002e00640c280b506da06b4050838b070e053492f40198022008c91c825b0032280c008802306a648e412d802101d6027492f867309e50086054849f24be16ac2ff40198022008c0c692390032038405a825b0d820d6c1c9868105ce3164055925e803300440118e99018e02840af8189132a1a04173885924be02b442e8122802f1b0400c80510042096c00b803102b648e401540318062005c12d80110d8205fc0be818d247200ec0508b87005627b407580fd00fa39b40a140318cfe17f40bf40218022008433f86810ce6017a010c019004205940694021803200c4008802100361f0c0c6923908ce401c0bb90231295008600c803100221a0c0ae87c71ff2114c0109007004a06348f48596806305cc0d940198d8200dc00880231d3200640bd80d302fe127403840198022008c00b825b0d82063491c8b870056035c0ad80eb01fa18b40d7817f0286037c2fe8061061e39b200bc15d02f205fa008c01111ca006412a8083004a005c0b1814501da054c34587f90ad21a2c6958431230a042a00bc083004a005c01886e706b6095407182cb01da15a4621807b210e1ffa018cc430022015491c88e5035e021c3418a4104a200c2043d2390106009412a80ed0ad2005c043810301c61bcc03d40878d820044043808311ca015412a81af0776005c0129301011e0254520837d0cee1a0416c829b01c621840b080ec812b03b42b480af028201ec3ff813d0b0d023e00888e5003101ee87c810a80ab15740084017831a004404a808f002e05cc0b880e8802f035c00d815d2601004604180250d16005c085825501da15a400884351a5500460088083004a058c02a4011802e042c07d8083004a1a2c087807b01360554008817f027a066a04dc017021e03ec12a80ed021610d4041802502161a2c3d48011027901ee12a816302a6005c041802501da004408580f7027a06aa00bc07b002e1b7400f8c430022026c30980c901a1015602a835b04aa1a0c076899d02fd020e2e380830bae007c071825501da081c0b0c1410272070408540838bae020c360816302c246ec36e817102e6063404780e88107020c0b18161049a45fc0b4816b018d051625d80f68107051412a85d70b3204e4076856f11ca081c3ab85dd010604ec2f7880302161e1c8d641bb83763d620b0c16301a6035c00d867f076605820e0c6f320210586308930103f6012c2cb40d382c6034a00bc25502c2005c08181152461005e12a9185002e21b462141bf818602e428541bda232039a0c1c495030506ee7af85171d55025e3548096836b055406641b382aa006a0d5c4bb0be902ce1f880b28353105c05941a5883202ca0d0c41b0165067e20f80b2833b108405941998a0602ca0cbc4ad0165064e20980b28323108c059418789f602ca0c2c5130a91060e2898454803714ac00d417f8a5e006a0bec449003505ee226801a82f3113c00d4177888a006a0b9c53d003505c629f801a82d7151400d41698a8e006a0b2c53b0035058e0b5801a82bb133400d415b899e006a0aac4c70035054635f801a816f012c05b40318cf600c20a6c6a52425051e307820e81e3430c2a440ad898627ea055c4af015502362bf815080a702340294093949a009203bc01f01c5015615e835701260d7402a801f0bae290c0568c4300ed02b608585e30166095400f85d7004a0f040768a43012602b4041894f01f502b6306827f03ca02b203bc0fb0226407407840558db2183402a8036805300a403b41458b8e0502012c02517b9032601280c8828700944aa4141804a2f9209ec025078904ee012834e827300949344135804a231a098c025156504be0128b0e824f0094515411f804a2baa08dc02516dd04660128a0e822f009451c4113804a2c4a087c02517d9042e0128b728213009456f40fb804a2f2a07bc025173d03d601289ba81e7009456d40f1804a269a077c025135d03b60128bea81d3093406340e7804a2ab2072c02513e1038e0128a6481bb101c21f8b7481b70d5c4b640d79632006a06ac0db01a9025e36082df0065009604b802481a714b400d40d182ce0ed2066c5290035)) (q (ReplayFast.packedGroup 6 0x6840c98df71ea2091479780130bb608dc11f8f8100023bd47ac8015003a185401582971e9100760028f551eba06846fb85db046e08fc77a81931ea23e047ac8015018a03040208d43003e0bec0ed80030d4201a41f48683226213bc1ac80f0802b005401682fb090e3d740d08df7048a3cbc00082830052007476780d902963a2482e859306fa069c755402d802a3d740d08df7048a3cbc0008283005218543a891011fce00ac7a48ecf01b240cc30d8e89031e18dc5b8837a80570a0c01580d91d9d00ae880861b032a3b3a009c0051eba06846fb85e1048a393479780571a7e08fc77a823700020a0c0e692ff002622cc6eb80b31ec20a6400a82fb00020a0c31e8d8504c63d7c7a481a3029e0e0c7674029800a34fc7ae800b00523d540d081931bee3d448ce816f048a39342f08237047e05b479780011dea07247b040298052007c001802b00da37da015c0050016360c0018f5d003a06747a88837074a244405c80c3093222bc2f08f611ebe3b3c7a0854f1bfa1192014c01f00060482012c8af000900760028017000622bc7ae8199003a2e0a011c003000a176c5c18bbb001e00142e792951781003600680191719003600f8005001a2e0c4578331147a28ea010c3310009003600a800500422bc40dc868b003e28ec2f285cf032e2e4c0ac82a713aa03fc5cc82551592155c0ab85310019008600285e11739006e00787c88033176c00240178bca001200ac3410009004605380a51851002e2e78004800f1784002c00300ee195c084868f0d861dcc002800b019606f2002c0f7000a01dc34686c30ee61c340844005800e0014005400781ee007c07185f101ee175c0038024801b055400d80cd18ca13c2002c2550006043c00280ed004a1a2c00681410be61b8a006c01f000a009434588332026403407180f7005a25ba002c077000a13442eb8010800b175c12a80ed001a03dc3479019105a1d3c0878833201a20343fb82fb0ede324c2f882ef05a2198c32f81e500720ee48f18113026a050409c914d0b4649ec1d08004802303dc00f80e304aa043c07682eb07da005c3c2809912fe0502005c00b0032008c0088029006218243078003002a007c093802114c500a60aa816502c6006a00ac00b0032008c34780ed0062004430786cb000603dc085855f105a14c40b287d32221002e072800b00ee043c2eb80928017002c03b81d901ca00a4354807705d61b0400181e7004a180c2b980148017039432080770d1e03b4419900d198200cc01240038006002c014c01f002f038c006c9f701cd000e2ed86a10016179400192ef1862010c25f84df00161a8400192ef0bca003427988290186173c41b400d85fa002c350800325de17943114003825617842e78101022212fc08685e5003e1a8400180291852302403c90a71aed000e2f2802b04ce040408884bf021a04fc00f85db0d42002c87483450d8a02c46188a8d00860f9c022800304aa13d41ce8635029600340f28fad06b21b9455b85bb002e00d47328e5f034a367201ac0351b2e064472e4035835206846cd4017806a005c1578037035206846fb40379be6064403181811dc9005e00b8eb51d66270c6de4017802e3ac40c88db8802f06a400b400d8016176c35090e918620ee401581110bca1b1400f800304aa01141658fdb0c6a035405d86c30ee60bb4006402b897e179400f85db0d42002c87483450b9e1b140428c31005600dc02184f502963eb201bc02b097e007c2ed86a121d21b1404285cf068a040408685e5005230a403c814b009e0922015d0e90d4212fc080802b214e01e2015c5cf06821a842f08223054243a461883b90d8a1b2c095801f022217942ed83e7008a48341d582cb0bfe00ac25c80d501762042015c4b90ede2952013c05b0cae0132005c0270bb6009c61883db07b2002c472832b007604ec6a1826f0b1e019a005cd4502ea00ac013801f023a12fc005923b012d002e01385d7001630c41e88fc324f1002e005802b0286007c071868f0cae1b0c07a8ad1026203cc3c88388805712fc013904b1a26126490d802b0d7a05440c184df00d60e940d789528057156c2ee8027803e009c618804b0d52002c25f802b22e617942e786c509460c6405b80370112041402586a9001612fc35e9225093e488402983cb017e020201bd12f093e008a015c879004f002c0158027006d00ee1958cf2806f03bc32b80f4805700c40158c31097e025c05b8137020e49ca015c031186248f405b40278126038a010c0ed086a045c25d8a77105a20cc3a79013229a05042e3834d0049006601886030021005e0d08dba8023005c008801901ee1a3407386c30ee6007c88c80e2802f175c0184011803203dc34682df00220d6c1ae802b12ba044c832810e8023004416f86c100ca009a008c16702a6006407b8011002e00c42b285710ae6333c0768075022a04e401085ed0862051a013c153003203dc00b80310d82009c2cd85d70c5e1b7428e85310ab9009e0b38153002e006407b868d006200ac01b85d7072a18bc08a86e31ab61bbc2188c5f01b6185c01d8b33004e298a01dc0310862317c30b801901ee1a342eb862f0dc61bbc08c812f023e191422e85f0806f054c00f8021802201d4360802300a203b400b801901ee12ec346802b0ff2047c093802102350066018923b242a) (q (ReplayFast.packedGroup 4 0xa002c009001a003c0008bd3154600144a4400380062e4a002c199059a006a000c0130022000400b800f000a000c007801901462e32002c009000e000c2b380150009004e00b800f002606640038019001a2512009c003003200245c68567002600560248a8e8027000c00c8b8d0022000400b8005800600144ea8e8b005e4a52007c003002e003400c88ef14b228ec0cc800f000642ec51d400184860002008c23d000100360088000801300840004005801a2622000c001002e00940028022800f003c94a4005800e001400b80030032007c0cb8bdb15562e7453182cd030e006a002c01700160c64001801f000a2e5c5c28008800b0014001801700160c6400c800700261b2c00f8f99025204dc01e823700fe466c5b883ad101611cc0134009802a00240c88df0802b3d4c0cf8df8800b13140024013a2e60012008c3450009000600285e5000a173c0028f5d0052350c00080031b06004c6fb819d1ea220dc06184990d4206d40dd8015099604cc07c8010802b00146bb86cb1ffa062c23b9276802700140008d83000600a46bb85e10d9601cc03785db002a206400e8f511ec2004c2ff849f026604b200ec49b0c7900560028d8300520304062840d106e176c87483b11ea21b2c3f786351ec2004e06a800f036100060028f5d1eaa) (ReplayFast.packedGroup 0 0x17003e006400580050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35736 : (runProg 6 (evenMask 217) (s35736,get4 s35736 0) p35736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h80 h84 h85 h94 h104 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),Z5330,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 Z1796 107),Z5964,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2800 126),(R Z6851 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4485,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5459,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6222,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R Z7244 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4825 u63 63) u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1358,Z5641,Z1358,Z1358⟩,⟨Z2256,Z6422,Z2256,Z2256⟩,⟨Z3372,(R Z7542 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨(R u121 Z2551 121),(R Z6660 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3595,(R Z7799 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),(R (R Z5362 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,Z6002,Z1833,Z1833⟩,⟨Z2832,Z6904,Z2832,Z2832⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4646 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,(R (R Z5498 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2035,Z6284,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7298 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4857,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1393,Z5668,Z1393,Z1393⟩,⟨Z2332,Z6508,Z2332,Z2332⟩,⟨Z3428,(R Z7608 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z5052,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5819,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R Z6749 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3971 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),Z5392,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1899,Z6046,Z1899,Z1899⟩,⟨Z2878,(R Z6961 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z330 71),Z4722,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,(R (R Z5541 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u121 Z2115 121),(R (R Z6334 u80 80) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7422 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z551,(R (R Z4888 u63 63) u127 127),Z551,Z551⟩,⟨(R u84 Z1438 84),Z5703,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2432 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3475,(R (R Z7723 u104 104) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z780,(R (R Z5246 u63 63) u127 127),Z780,Z780⟩,⟨Z1724,(R (R Z5846 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2693 116),(R Z6779 u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4266,Z141,Z141⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5415,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1937,Z6172,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7023 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4782,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5596,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),Z6380,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,(R Z7461 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z625,(R (R Z4951 u63 63) u127 127),Z625,Z625⟩,⟨Z1555,(R (R Z5742 u63 63) u127 127),Z1555,Z1555⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6592,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3546,(R (R Z7762 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5301,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1758,(R (R Z5865 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6814 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z5346,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1805 107),(R Z5972 u80 80),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2809 126),Z6856,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z269,Z4506,Z269,Z269⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z6236 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7252 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 Z477 74),Z4834,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1370,(R (R Z5646 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2260,(R Z6430 u104 104),Z2260,Z2260⟩,⟨Z3378,(R Z7588 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R (R Z5020 u63 63) u127 127),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5776,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6680 u104 104),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3614,(R (R Z7823 u104 104) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z5370,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1848,(R Z6012 u104 104),Z1848,Z1848⟩,⟨(R Z2850 u63 63),Z6916,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4670 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1203 u20 20),Z5506,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2042,(R Z6300 u80 80),Z2042,Z2042⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z493,Z4863,Z493,Z493⟩,⟨Z1424,Z5685,Z1424,Z1424⟩,⟨(R Z2342 u110 110),(R Z6518 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3443,(R Z7626 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z5198,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),Z6757,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4046 u63 63) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1017 84),Z5398,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1905,Z6058,Z1905,Z1905⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6992 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4730 u63 63) u127 127),Z334,Z334⟩,⟨Z1232,(R (R Z5550 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6346 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3200 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4897 u63 63) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1447,(R (R Z5707 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2451 u127 127),(R Z6558 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3495,(R (R Z7736 u28 28) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z784,Z5256,Z784,Z784⟩,⟨Z1739,(R (R Z5851 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u116 Z2698 116),(R Z6785 u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3715⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4319,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1088,Z5423,Z1088,Z1088⟩,⟨(R (R Z1950 u46 46) u54 54),Z6180,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R Z7178 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4791,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z5604,Z1282,Z1282⟩,⟨(R u107 Z2233 107),Z6390,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3328,(R (R Z7474 u80 80) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z632,(R (R Z4965 u63 63) u127 127),Z632,Z632⟩,⟨Z1580,Z5747,Z1580,Z1580⟩,⟨(R u57 Z2512 57),(R Z6616 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,(R Z7772 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R Z885 u20 20),Z5308,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1762,(R (R Z5870 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2719,Z6832,Z2719,Z2719⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R (R Z5351 u63 63) u127 127),Z915,Z915⟩,⟨Z1819,Z5980,Z1819,Z1819⟩,⟨(R u126 Z2816 126),(R Z6865 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R (R Z4550 u63 63) u127 127),Z288,Z288⟩,⟨(R u71 Z1163 71),(R (R Z5487 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z6252,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7260 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u74 Z481 74),Z4839,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1379,(R (R Z5651 u63 63) u127 127),Z1379,Z1379⟩,⟨(R Z2267 u43 43),Z6438,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3385,(R (R Z7592 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z5040,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1650,Z5781,Z1650,Z1650⟩,⟨Z2596,(R Z6692 u108 108),Z2596,Z2596⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨Z2863,(R Z6933 u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4691 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1209 84),Z5517,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2052,(R (R Z6312 u28 28) u80 80),Z2052,Z2052⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7378 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4877,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1429 84),(R (R Z5692 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z6534 u28 28),Z2401,Z2401⟩,⟨Z3451,(R (R Z7693 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5207 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),(R Z6764 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4119 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1054 85),Z5403,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1919 u69 69),Z6076,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 Z2922 116),Z7001,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4745,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),(R (R Z5571 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨(R u126 Z3301 126),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4901,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R Z5716 u63 63) u127 127),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2463,Z6572,Z2463,Z2463⟩,⟨Z3503,(R (R Z7743 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),Z5273,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,Z5855,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6793,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3732⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4367 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5441,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,Z6192,Z1969,Z1969⟩,⟨(R u121 Z2954 121),(R Z7195 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4800,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5616 u63 63) u127 127),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6406,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3337,(R (R Z7485 u80 80) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z641,(R (R Z4978 u63 63) u127 127),Z641,Z641⟩,⟨Z1585,(R (R Z5751 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2535 121),(R Z6634 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7781,Z3568,Z3568⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5312 u63 63) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1771,Z5902,Z1771,Z1771⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z6840 u28 28),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z5356,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1825,(R Z5992 u28 28),Z1825,Z1825⟩,⟨Z2826,(R Z6877 u104 104),Z2826,Z2826⟩⟩,⟨⟨Z292,Z4574,Z292,Z292⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5493 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2021 71),Z6268,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R (R Z7283 u104 104) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z485 74),Z4847,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1389,Z5660,Z1389,Z1389⟩,⟨Z2313,(R Z6494 u28 28),Z2313,Z2313⟩,⟨Z3422,Z7597,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5046 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5785 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2613,Z6725,Z2613,Z2613⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),Z5380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z6040,Z1893,Z1893⟩,⟨Z2874,(R Z6940 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z322 71),Z4711,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),Z5528,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2083,(R Z6326 u80 80),Z2083,Z2083⟩,⟨(R u116 Z3115 116),(R (R Z7407 u80 80) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4884,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1433,Z5698,Z1433,Z1433⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6544 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3469,(R Z7707 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z774,(R (R Z5221 u63 63) u127 127),Z774,Z774⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨Z2656,Z6772,Z2656,Z2656⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4243,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1064 85),(R (R Z5407 u63 63) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1923 u69 69),(R Z6084 u104 104),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2936 57),(R Z7012 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4772,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u10 10) u46 46),Z6366,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u126 Z3305 126),(R (R Z7456 u80 80) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z612,(R (R Z4936 u63 63) u127 127),Z612,Z612⟩,⟨(R u85 Z1490 85),Z5736,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6581 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3531,(R (R Z7754 u28 28) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5291 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5860,Z1752,Z1752⟩,⟨(R u116 Z2706 116),(R Z6808 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4437,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u85 Z1108 85),Z5447,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z1975 u110 110),Z6212,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2958 121),(R Z7211 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4807,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),Z5634,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2241 107),Z6414,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,Z7531,Z3353,Z3353⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4990 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1602 u127 127),Z5768,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2544 121),Z6644,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R Z7790 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z895,Z5319,Z895,Z895⟩,⟨(R Z1791 u43 43),Z5942,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u85 Z2758 85),(R (R Z6844 u28 28) u108 108),(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),Z5334,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1797,Z5966,Z1797,Z1797⟩,⟨(R u126 Z2803 126),(R Z6852 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z247,Z4487,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5462,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z6224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7248 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 Z472 74),Z4828,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1359,(R (R Z5642 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2257,Z6424,Z2257,Z2257⟩,⟨Z3373,(R Z7548 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5014,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1614,(R (R Z5773 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2556,Z6664,Z2556,Z2556⟩,⟨Z3596,(R Z7804 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5365,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,Z6006,Z1836,Z1836⟩,⟨Z2837,Z6908,Z2837,Z2837⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4647 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1184,(R (R Z5502 u63 63) u127 127),Z1184,Z1184⟩,⟨Z2036,Z6292,Z2036,Z2036⟩,⟨(R u121 Z3048 121),(R Z7301 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z490 74),(R (R Z4858 u63 63) u127 127),(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1421,Z5669,Z1421,Z1421⟩,⟨Z2334,Z6512,Z2334,Z2334⟩,⟨Z3430,(R Z7613 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5053 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z5821,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z6750,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3997,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5393,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1900,Z6048,Z1900,Z1900⟩,⟨Z2888,Z6965,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4726 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5544,Z1224,Z1224⟩,⟨(R u121 Z2117 121),(R (R Z6336 u80 80) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7439 u80 80) u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z553,Z4892,Z553,Z553⟩,⟨Z1439,(R (R Z5704 u63 63) u127 127),Z1439,Z1439⟩,⟨(R u107 Z2434 107),(R (R Z6552 u28 28) u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3488,(R Z7729 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z781,Z5248,Z781,Z781⟩,⟨Z1726,Z5848,Z1726,Z1726⟩,⟨(R u116 Z2694 116),(R Z6780 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3710⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4274,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5416 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6174 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7026,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4783 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R Z5597 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),(R Z6382 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3319,(R (R Z7463 u80 80) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z628,Z4958,Z628,Z628⟩,⟨Z1558,Z5743,Z1558,Z1558⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),Z6600,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3547,(R (R Z7765 u28 28) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5302 u63 63) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1759,Z5866,Z1759,Z1759⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6815,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,Z5347,Z908,Z908⟩,⟨(R u107 Z1808 107),Z5974,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2812 126),(R Z6858 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z270,(R (R Z4510 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u74 Z478 74),Z4835,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1372,Z5648,Z1372,Z1372⟩,⟨Z2261,(R Z6432 u104 104),Z2261,Z2261⟩,⟨Z3380,(R Z7589 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z5035 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨(R Z2585 u54 54),(R Z6685 u104 104),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3615,(R Z7826 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z999 84),Z5371,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1854 116),(R Z6014 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2852,(R Z6922 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4671 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1205 u20 20),(R (R Z5507 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2044,(R Z6306 u80 80),Z2044,Z2044⟩,⟨Z3071,(R (R Z7357 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z514,Z4865,Z514,Z514⟩,⟨(R u84 Z1425 84),(R (R Z5686 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2344 u110 110),(R Z6520 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3445,(R Z7629 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),Z5200,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5833,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),(R Z6759 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4094,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1050 85),Z5399,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1909,Z6060,Z1909,Z1909⟩,⟨(R u116 Z2905 116),(R Z6995 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4731 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5562,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6348 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3201 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z574 74),Z4898,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1459,Z5713,Z1459,Z1459⟩,⟨Z2454,(R Z6560 u28 28),Z2454,Z2454⟩,⟨Z3498,(R (R Z7737 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R Z5257 u63 63) u127 127),Z811,Z811⟩,⟨Z1740,(R (R Z5852 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6786 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3725⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4322,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z5427,(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z1956,Z6182,Z1956,Z1956⟩,⟨(R u121 Z2951 121),Z7179,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4793,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1288,Z5606,Z1288,Z1288⟩,⟨(R u107 Z2234 107),Z6392,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3331,(R Z7478 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z635,Z4972,Z635,Z635⟩,⟨Z1581,Z5748,Z1581,Z1581⟩,⟨(R u57 Z2515 57),Z6620,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7775,Z3563,Z3563⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z5309 u63 63) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1763,(R (R Z5871 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2731,(R Z6834 u104 104),Z2731,Z2731⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5352,Z917,Z917⟩,⟨Z1820,Z5986,Z1820,Z1820⟩,⟨(R u126 Z2818 126),(R Z6870 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,(R (R Z4551 u63 63) u127 127),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z6256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7261 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u74 Z482 74),Z4842,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1381,(R (R Z5652 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨Z3386,(R (R Z7593 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5041 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5782 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),(R Z6700 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5376,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1876,Z6026,Z1876,Z1876⟩,⟨Z2864,(R (R Z6936 u28 28) u80 80),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),Z4702,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5519,Z1210,Z1210⟩,⟨Z2053,(R Z6316 u80 80),Z2053,Z2053⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7379 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4879,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1430,Z5694,Z1430,Z1430⟩,⟨(R Z2423 u43 43),(R Z6536 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3452,Z7697,Z3452,Z3452⟩⟩,⟨⟨Z768,Z5212,Z768,Z768⟩,⟨(R u65 Z1703 65),Z5838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),Z6765,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1056 85),Z5404,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1920 u69 69),Z6077,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2928 u104 104),Z7003,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z339 7),Z4747,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),Z5575,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2138,Z6360,Z2138,Z2138⟩,⟨(R u126 Z3302 126),(R (R Z7452 u28 28) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,(R (R Z4902 u63 63) u127 127),Z599,Z599⟩,⟨(R u85 Z1484 85),(R (R Z5731 u63 63) u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2472,Z6573,Z2472,Z2472⟩,⟨Z3505,(R (R Z7744 u28 28) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),Z5275,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1749,(R (R Z5856 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u116 Z2703 116),Z6797,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4371,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u85 Z1103 85),(R (R Z5442 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6196 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2955 121),(R Z7196 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4801,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u74 Z1317 74),Z5625,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6408,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z644,Z4985,Z644,Z644⟩,⟨Z1590,(R (R Z5752 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2538 121),(R Z6636 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3570,(R Z7783 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u84 Z891 84),Z5315,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1787 u43 43),Z5910,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z6841 u28 28),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z5359,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1827,Z5994,Z1827,Z1827⟩,⟨Z2828,(R Z6880 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z293,Z4575,Z293,Z293⟩,⟨(R u71 Z1172 71),Z5494,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z6272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R Z7286 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4848 u63 63) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1390,Z5661,Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6496 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,(R Z7601 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),Z5047,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5786,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2626,(R Z6726 u104 104),Z2626,Z2626⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5381 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1894,(R Z6041 u80 80),Z1894,Z1894⟩,⟨(R Z2875 u127 127),(R (R Z6941 u80 80) u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4714,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1220 84),Z5529,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2089 57),(R Z6328 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u108 108),(R (R Z7413 u28 28) u80 80),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u107 Z538 107),Z4885,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1434 84),Z5700,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2428 107),(R Z6546 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3470,(R Z7708 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z775,Z5233,Z775,Z775⟩,⟨Z1718,(R (R Z5842 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2658,(R Z6774 u104 104),Z2658,Z2658⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4251 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 Z1067 85),(R (R Z5411 u63 63) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1924,(R Z6086 u108 108),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z7016,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4774,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z5584,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6368,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u126 Z3306 126),(R (R Z7457 u80 80) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z615,Z4942,Z615,Z615⟩,⟨(R Z1496 u94 94),(R (R Z5737 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z6584 u104 104),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3533,(R (R Z7755 u28 28) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5294,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1755,(R (R Z5861 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6810,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3741⟩⟩,⟨⟨⟨Z189,Z4458,Z189,Z189⟩,⟨(R u85 Z1112 85),Z5450,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6214 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2959 121),(R Z7217 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4811,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5636,Z1341,Z1341⟩,⟨Z2253,Z6416,Z2253,Z2253⟩,⟨Z3355,(R Z7534 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z650 u69 69),Z4998,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1603 u127 127),Z5769,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R Z7791 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z897,Z5320,Z897,Z897⟩,⟨Z1792,Z5954,Z1792,Z1792⟩,⟨(R u85 Z2761 85),(R Z6847 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z5336,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1799 107),Z5968,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2806 126),Z6853,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z267,Z4490,Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z6230,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),(R Z7250 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u74 Z473 74),Z4831,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1360,Z5644,Z1360,Z1360⟩,⟨Z2258,Z6426,Z2258,Z2258⟩,⟨Z3375,(R Z7578 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5015,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5774,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6672,Z2560,Z2560⟩,⟨Z3610,(R (R Z7808 u104 104) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5366,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1844 u52 52),Z6008,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2838,Z6910,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z304 7),Z4651,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,Z5503,Z1191,Z1191⟩,⟨Z2038,(R Z6294 u80 80),Z2038,Z2038⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7302 u80 80) u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4861,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u84 Z1422 84),Z5670,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2336,(R Z6514 u104 104),Z2336,Z2336⟩,⟨Z3434,(R Z7614 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),Z5054,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R (R Z5822 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),Z6753,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5395,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1902,Z6050,Z1902,Z1902⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6986,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4727 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1225 84),Z5547,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),(R Z6338 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),(R (R Z7440 u80 80) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z555,(R (R Z4893 u63 63) u127 127),Z555,Z555⟩,⟨(R u84 Z1440 84),Z5705,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2438 107),(R (R Z6553 u28 28) u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3489,(R Z7734 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z782,Z5251,Z782,Z782⟩,⟨Z1729,(R (R Z5849 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u116 Z2695 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3712⟩⟩,⟨⟨⟨Z163,Z4306,Z163,Z163⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5417 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6176 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R (R Z7027 u104 104) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4787,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1279 121),Z5602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2230 107),(R Z6384 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R (R Z7469 u80 80) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z629,Z4962,Z629,Z629⟩,⟨Z1564,Z5745,Z1564,Z1564⟩,⟨Z2507,(R Z6610 u104 104),Z2507,Z2507⟩,⟨Z3548,Z7769,Z3548,Z3548⟩⟩,⟨⟨Z864,Z5303,Z864,Z864⟩,⟨Z1760,(R (R Z5868 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6830,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,Z5348,Z909,Z909⟩,⟨Z1814,Z5976,Z1814,Z1814⟩,⟨(R u126 Z2813 126),(R Z6859 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z271,(R (R Z4511 u63 63) u127 127),Z271,Z271⟩,⟨(R u7 Z1149 7),Z5471,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6242,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7256 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 Z479 74),Z4836,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1373,(R (R Z5649 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2262,(R Z6434 u108 108),Z2262,Z2262⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5036,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1639,(R (R Z5778 u63 63) u127 127),Z1639,Z1639⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6688 u104 104),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3616,(R Z7836 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5372 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1860 116),(R Z6016 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2854,Z6923,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z314 7),Z4679,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u20 20),(R (R Z5508 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2047,(R Z6308 u80 80),Z2047,Z2047⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7358 u28 28) u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4866,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1426,Z5689,Z1426,Z1426⟩,⟨(R Z2345 u110 110),Z6524,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3446,(R Z7688 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),Z5204,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R (R Z5834 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),(R Z6760 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1051 85),Z5401,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1911,(R Z6064 u28 28),Z1911,Z1911⟩,⟨(R u116 Z2909 116),(R (R Z6996 u28 28) u104 104),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4741,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z5565 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R (R Z7447 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u74 Z575 74),Z4899,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5714,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2459,(R Z6566 u28 28),Z2459,Z2459⟩,⟨Z3500,(R Z7740 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5267 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5853,Z1743,Z1743⟩,⟨(R u116 Z2700 116),(R (R Z6788 u80 80) u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4350,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R Z5430 u63 63) u127 127),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨Z1957,Z6184,Z1957,Z1957⟩,⟨(R u121 Z2952 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4797,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5607 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2235 107),Z6398,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3333,(R (R (R Z7479 u80 80) u104 104) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z637,Z4973,Z637,Z637⟩,⟨Z1582,(R (R Z5749 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u57 Z2516 57),Z6628,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,(R Z7777 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z887 u20 20),Z5310,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1764,(R (R Z5872 u63 63) u127 127),Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6835 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z5353,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,Z5988,Z1822,Z1822⟩,⟨Z2821,Z6871,Z2821,Z2821⟩⟩,⟨⟨Z290,Z4562,Z290,Z290⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5489,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7273 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u74 Z483 74),Z4843,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1384,Z5656,Z1384,Z1384⟩,⟨Z2308,Z6446,Z2308,Z2308⟩,⟨Z3388,(R Z7594 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z5043,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),Z5783,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2602 116),Z6708,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5377,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1879,Z6028,Z1879,Z1879⟩,⟨(R Z2872 u127 127),(R Z6937 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4706 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R (R Z5520 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2054,(R Z6318 u80 80),Z2054,Z2054⟩,⟨(R u116 Z3102 116),(R (R Z7388 u104 104) u108 108),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4882 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1431 84),Z5696,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2425 u63 63),(R Z6538 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3456,Z7698,Z3456,Z3456⟩⟩,⟨⟨Z770,Z5214,Z770,Z770⟩,⟨(R u65 Z1704 65),Z5839,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6766,Z2651,Z2651⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1058 85),Z5405,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1921 u69 69),Z6080,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2933 57),(R Z7004 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4749,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5576 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),(R Z6362 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3303 126),(R Z7454 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z606,(R (R Z4903 u63 63) u127 127),Z606,Z606⟩,⟨Z1485,Z5732,Z1485,Z1485⟩,⟨(R (R Z2475 u46 46) u64 64),Z6576,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3506,(R (R Z7749 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5276 u63 63) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1750,Z5858,Z1750,Z1750⟩,⟨(R u116 Z2704 116),Z6799,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3737⟩⟩,⟨⟨⟨Z185,(R (R Z4419 u63 63) u127 127),Z185,Z185⟩,⟨(R u85 Z1105 85),Z5444,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6200,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2956 121),(R (R Z7197 u80 80) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4803,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u74 Z1322 74),(R (R Z5631 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6410 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3351,(R (R Z7526 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z646 u69 69),Z4987,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1600,Z5762,Z1600,Z1600⟩,⟨(R u121 Z2541 121),(R Z6638 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R (R Z7787 u104 104) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z892 84),Z5316,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z5926,Z1788,Z1788⟩,⟨(R u85 Z2749 85),(R Z6842 u28 28),(R u85 Z2749 85),(R u85 Z2749 85)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z5360,Z943,Z943⟩,⟨Z1829,Z5996,Z1829,Z1829⟩,⟨Z2829,Z6882,Z2829,Z2829⟩⟩,⟨⟨(R Z294 u69 69),Z4582,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z6276 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7289 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z487 74),Z4849,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1391,(R (R Z5662 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R Z2318 u46 46) u61 61),Z6500,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z7604,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5050 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R Z5787 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2631,(R Z6727 u108 108),Z2631,Z2631⟩,Z3645⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3915,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5390,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1897,(R Z6042 u80 80),Z1897,Z1897⟩,⟨(R Z2876 u127 127),(R (R Z6942 u80 80) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4718 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1221 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2093 57),(R (R Z6330 u80 80) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7414 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z540,Z4886,Z540,Z540⟩,⟨(R u84 Z1435 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2429,(R Z6548 u28 28),Z2429,Z2429⟩,⟨Z3471,(R Z7713 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z777,(R (R Z5234 u63 63) u127 127),Z777,Z777⟩,⟨Z1720,Z5843,Z1720,Z1720⟩,⟨Z2659,(R Z6775 u108 108),Z2659,Z2659⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4254,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5413,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1925,Z6092,Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7017 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4776,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z5585 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u74 Z2171 74),Z6370,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3315 u127 127),(R Z7458 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨Z1553,Z5740,Z1553,Z1553⟩,⟨(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R Z6585 u108 108),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3534,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),Z5296,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R (R Z5862 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6811,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5452,Z1114,Z1114⟩,⟨Z1977,(R Z6216 u104 104),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z7226,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u74 Z467 74),(R (R Z4812 u63 63) u127 127),(R u74 Z467 74),(R u74 Z467 74)⟩,⟨Z1352,(R (R Z5637 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2254,Z6418,Z2254,Z2254⟩,⟨Z3357,(R Z7535 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z651 u69 69),Z5000,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1604 u127 127),Z5770,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2548 121),(R Z6654 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R Z7793 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z899,Z5323,Z899,Z899⟩,⟨(R u107 Z1793 107),Z5956,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u85 Z2764 85),Z6848,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),Z5341,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1802 107),(R Z5970 u80 80),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2807 126),Z6855,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z268,Z4498,Z268,Z268⟩,⟨(R u7 Z1139 7),Z5466,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z6232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,(R Z7251 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z476 74),Z4832,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R Z1364 u28 28),Z5645,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,Z6428,Z2259,Z2259⟩,⟨Z3376,Z7579,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5017,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5775,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6674 u104 104) u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3613,(R Z7814 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5369,Z969,Z969⟩,⟨(R u116 Z1847 116),(R Z6010 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2848,(R Z6913 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z306 7),Z4659,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R (R Z5505 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2041,(R Z6298 u80 80),Z2041,Z2041⟩,⟨(R u121 Z3059 121),(R Z7304 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4862,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1423,(R (R Z5671 u63 63) u127 127),Z1423,Z1423⟩,⟨Z2339,(R Z6516 u104 104),Z2339,Z2339⟩,⟨Z3441,(R (R Z7623 u104 104) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5056 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),(R Z6754 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5396 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1903,Z6052,Z1903,Z1903⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6987 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4729 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1226 84),Z5549,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6340 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3197 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z564,Z4896,Z564,Z564⟩,⟨Z1443,(R (R Z5706 u63 63) u127 127),Z1443,Z1443⟩,⟨(R u107 Z2440 107),(R (R Z6554 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3491,(R Z7735 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z783,Z5254,Z783,Z783⟩,⟨Z1734,Z5850,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6784 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3713⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4311 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,Z5420,Z1076,Z1076⟩,⟨(R (R Z1949 u46 46) u54 54),Z6178,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7173 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,Z4788,Z387,Z387⟩,⟨(R u121 Z1280 121),Z5603,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2232 107),(R Z6386 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,(R (R Z7470 u80 80) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z631,Z4964,Z631,Z631⟩,⟨(R Z1579 u63 63),(R (R Z5746 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),(R Z6614 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7771 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z882,Z5307,Z882,Z882⟩,⟨Z1761,Z5869,Z1761,Z1761⟩,⟨(R u116 Z2713 116),Z6831,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5350,Z910,Z910⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u126 Z2815 126),(R Z6864 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,Z4539,Z287,Z287⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5472 u63 63) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1996 7),Z6244,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7259,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z4837 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1374,Z5650,Z1374,Z1374⟩,⟨(R Z2264 u43 43),(R Z6436 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z705,Z5038,Z705,Z705⟩,⟨Z1641,Z5779,Z1641,Z1641⟩,⟨(R u116 Z2589 116),(R Z6690 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3617,(R (R Z7845 u104 104) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5374,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6018,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2855,Z6926,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z315 7),Z4683,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1208 u20 20),Z5509,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2048,(R (R Z6310 u28 28) u80 80),Z2048,Z2048⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7361 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4867 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1428 84),Z5691,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2346 u110 110),Z6532,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3449,(R (R Z7692 u28 28) u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z751 71),Z5206,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R (R Z5836 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z6761,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3675⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,⟨(R u85 Z1053 85),(R (R Z5402 u63 63) u127 127),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1914,Z6068,Z1914,Z1914⟩,⟨(R u116 Z2911 116),(R (R Z6997 u28 28) u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4744,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5570,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6352,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z580,(R (R Z4900 u63 63) u127 127),Z580,Z580⟩,⟨(R (R Z1470 u30 30) u61 61),Z5715,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,(R Z6568 u28 28),Z2461,Z2461⟩,⟨Z3501,(R Z7741 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z819 1),Z5270,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1744,Z5854,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6789 u80 80) u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4362,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5431,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨Z1960,Z6190,Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z7193 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4798 u63 63) u127 127),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5610,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6400,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3335,(R (R Z7482 u80 80) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z638,Z4975,Z638,Z638⟩,⟨Z1584,Z5750,Z1584,Z1584⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z7778 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5311 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1765,Z5886,Z1765,Z1765⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R Z6839 u28 28),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5355,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1823,(R Z5990 u28 28),Z1823,Z1823⟩,⟨Z2825,(R (R Z6874 u104 104) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z291,Z4566,Z291,Z291⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5492,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u71 Z2019 71),Z6264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7274 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u74 Z484 74),Z4845,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1388,Z5659,Z1388,Z1388⟩,⟨Z2310,Z6448,Z2310,Z2310⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z5045,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5784,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2611,Z6724,Z2611,Z2611⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5378,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1885,Z6036,Z1885,Z1885⟩,⟨(R Z2873 u127 127),(R Z6939 u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4707 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1213 84),Z5521,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2055,(R Z6324 u80 80),Z2055,Z2055⟩,⟨Z3104,(R Z7391 u104 104),Z3104,Z3104⟩⟩,⟨⟨(R u107 Z529 107),Z4883,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1432,(R (R Z5697 u63 63) u127 127),Z1432,Z1432⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6542 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3458,(R Z7701 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z771,Z5220,Z771,Z771⟩,⟨Z1706,Z5840,Z1706,Z1706⟩,⟨Z2655,Z6770,Z2655,Z2655⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4239,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1060 85),Z5406,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1922 u69 69),(R Z6082 u104 104),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2935 57),(R Z7005 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4750 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6364 u28 28),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u126 Z3304 126),(R Z7455 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z609,Z4933,Z609,Z609⟩,⟨(R u85 Z1487 85),Z5734,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6580,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3527,(R (R Z7750 u28 28) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),Z5286,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R (R Z5859 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6802 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4421,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u85 Z1106 85),Z5446,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6208,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2957 121),(R Z7199 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4806,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u74 Z1328 74),Z5632,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6412 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3352,(R (R Z7527 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z647 u69 69),Z4989,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1601 u127 127),(R (R Z5767 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6640 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3575,(R Z7788 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u84 Z894 84),Z5317,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1790 u43 43),Z5930,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2757,(R (R Z6843 u28 28) u104 104),Z2757,Z2757⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z5361,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,Z5998,Z1831,Z1831⟩,⟨Z2831,(R Z6902 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4587 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2024 u104 104),(R Z6280 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3033 57),(R Z7294 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4852,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1392,Z5665,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z6502,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R Z7607 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z5051,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5788 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z6748,Z2632,Z2632⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5391,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1898,(R Z6044 u80 80),Z1898,Z1898⟩,⟨(R Z2877 u127 127),(R Z6945 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4719 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,Z5539,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6332 u80 80) u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7418 u80 80) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z546,Z4887,Z546,Z546⟩,⟨(R u84 Z1437 84),Z5702,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2431,(R (R Z6549 u28 28) u104 104),Z2431,Z2431⟩,⟨Z3472,(R Z7714 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z779,Z5243,Z779,Z779⟩,⟨Z1723,Z5845,Z1723,Z1723⟩,⟨Z2665,Z6776,Z2665,Z2665⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4263,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5414 u63 63) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1928,Z6100,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7018 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4777,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R Z5586 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6376,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3317,(R Z7460 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4948,Z621,Z621⟩,⟨Z1554,Z5741,Z1554,Z1554⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6588 u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3545,(R (R Z7760 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5297 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5864,Z1757,Z1757⟩,⟨(R u116 Z2709 116),(R Z6813 u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6220 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7238 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 Z469 74),Z4824,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1353,Z5638,Z1353,Z1353⟩,⟨Z2255,Z6420,Z2255,Z2255⟩,⟨Z3359,Z7538,Z3359,Z3359⟩⟩,⟨⟨Z652,Z5008,Z652,Z652⟩,⟨(R Z1605 u127 127),Z5771,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2550 121),(R Z6656 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z7798 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5326 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1794,Z5962,Z1794,Z1794⟩,⟨Z2766,Z6849,Z2766,Z2766⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35736 ok35736)
