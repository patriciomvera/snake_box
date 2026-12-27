import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37768 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7305793433487435923464) (lf 155653)) (node (lf 99517413499043) (lf 7084324429206577840156) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530236715075) (lf 8486511179185817124916) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175177901) (lf 123153758814284) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740152582149) (lf 98965375500340) (lf 5682272796012252938260) (lf 24740152582149)) (node (lf 97318390292645) (lf 900805695837372444) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175328519692063694914) (lf 8486511180285328752694) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986667575) (lf 1080987064327864416) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 125353386082394) (lf 7453340372176197894166) (lf 10182836931262867980292)) (node (lf 1482805) (lf 864785690750566444) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 123153758814266) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 1130507970141470742) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426501156891) (lf 819738702179123224) (lf 936857585284857894) (lf 10404369013426501156891)) (node (lf 12953559213) (lf 1080958477025542188) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 105561572851776) (lf 6778806339) (lf 6778806339)) (node (lf 3277119) (lf 138002669486142) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 83572212318232) (lf 828743704692031500) (lf 1335435)) (node (lf 161635054706722) (lf 810733700873879580) (lf 161635054706722) (lf 161635054706722)) (node (lf 47834057990211) (lf 1035927976698921014) (lf 47834057990211) (lf 47834057990211)) (node (lf 131957436235982) (lf 117654858448982) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 148439304486928) (lf 1116992772206690358) (lf 8191102047635353419796) (lf 148439304486928)) (node (lf 11879702695) (lf 963856090620674076) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 9150666024534118629430) (lf 14966989007) (lf 14966989007)) (node (lf 2056429) (lf 1130480481410842632) (lf 2056429) (lf 2056429))) (node (node (lf 30238650343447) (lf 123154363039840) (lf 6494019610548032061466) (lf 30238650343447)) (node (lf 846777897163456660) (lf 8486367059599694495788) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16711753881) (lf 7896107289032050409536) (lf 16711753881) (lf 16711753881)) (node (lf 3375385) (lf 138002669191194) (lf 3375385) (lf 3375385))) (node (node (lf 103914386137229) (lf 8486367048604578218008) (lf 936859784576581674) (lf 103914386137229)) (node (lf 11732696719620923899934) (lf 98961147248692) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 195719848296484) (lf 8486466154184659615816) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457353) (lf 5534653800828964536328) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 900805696709787676) (lf 6125012663782550487052) (lf 4630814725)) (node (lf 1515687) (lf 9150404801462079504412) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 900819986133090358) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177937) (lf 1117010363385987158) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187981) (lf 105562445021248) (lf 7453376399873705295892) (lf 1187981)) (node (lf 1369155863667154988) (lf 9150611967044938924060) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1080987069898670224) (lf 1008916274136809530) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248952513) (lf 1130484879725854732) (lf 17248952513) (lf 17248952513))) (node (node (lf 963870385950048390) (lf 7379400274593406222360) (lf 7010528450110397169700) (lf 963870385950048390)) (node (lf 135802505322663) (lf 1035922479140929580) (lf 135802505322663) (lf 135802505322663)) (node (lf 1567305452923486236) (lf 1116998268757835840) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3211559) (lf 1130511269750145062) (lf 3211559) (lf 3211559))) (node (node (lf 123158188490896) (lf 83569997873176) (lf 882809992917844030) (lf 123158188490896)) (node (lf 106115691389105) (lf 8486367063997741006900) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911075) (lf 1008916276150272072) (lf 16040911075) (lf 16040911075)) (node (lf 3408225) (lf 828744803935240200) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 1008900883591462956) (lf 7010555458514021908492) (lf 1122313)) (node (lf 58827831861283) (lf 864776896402423836) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455598217) (lf 100064014467126) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056403) (lf 1080990361923141722) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 117656804573260) (lf 936839992024809494) (lf 10134659219)) (node (lf 16174817457) (lf 8486313016404165951532) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 117653784674362) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 1130494775867523092) (lf 3482023) (lf 3482023))) (node (node (lf 12416393367) (lf 774702705905336344) (lf 6494019617145101828134) (lf 12416393367)) (node (lf 12953526453) (lf 1116987273641672748) (lf 12953526453) (lf 12953526453)) (node (lf 123160269340878) (lf 8412724209487914467392) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391797) (lf 1130507971886301232) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 1008889887871205400) (lf 936856487383826494) (lf 15235113123)) (node (lf 5033730115) (lf 1035926877187440692) (lf 5033730115) (lf 5033730115)) (node (lf 1892581) (lf 117654858416204) (lf 1892581) (lf 1892581)) (node (lf 3244399) (lf 6494019600652427411464) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 936857583271591944) (lf 548883)) (node (lf 15369347237) (lf 774704903854850076) (lf 15369347237) (lf 15369347237)) (node (lf 13490495683) (lf 1026919679543509044) (lf 13490495683) (lf 13490495683)) (node (lf 62129856929895) (lf 126450951569484) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9887797121270329483268) (lf 100064886734902) (lf 7453160227091591118868) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 1026906483658948636) (lf 97318390243469) (lf 97318390243469)) (node (lf 113263322349706) (lf 1008906380545622070) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577781943) (lf 1080989263351119972) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925139) (lf 9060565082) (lf 936857584211116054) (lf 12147925139)) (node (lf 1387137825643986964) (lf 94564040261676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040023) (lf 125352782102586) (lf 2040023) (lf 2040023)) (node (lf 3326223) (lf 138002669158422) (lf 3326223) (lf 3326223))) (node (node (lf 10403070090) (lf 900803493190123544) (lf 828759099868315690) (lf 10403070090)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 963880277192048712) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 1130534361507938372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 83572212580376) (lf 7453151215494289850380) (lf 1597603)) (node (lf 12282355879) (lf 810733703289798684) (lf 12282355879) (lf 12282355879)) (node (lf 12027664488512367419458) (lf 100064014319670) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1080995317645164718) (lf 8412724221582542372950) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695889) (lf 9328754746) (lf 828759098391920660) (lf 1695889)) (node (lf 12819226795) (lf 85769021243420) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 105558217064506) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 1130493675550572552) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856673923090) (lf 126452897759334) (lf 909828290133966874) (lf 10256632915856673923090)) (node (lf 65424633159703) (lf 864785694911365164) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087579) (lf 8486403099391829803072) (lf 6376087579) (lf 6376087579)) (node (lf 3162395) (lf 1130496975964553252) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 900803493458673688) (lf 855785096081817648) (lf 6375596059)) (node (lf 12886466742) (lf 1026919677798334516) (lf 12886466742) (lf 12886466742)) (node (lf 15369543845) (lf 963880279876485192) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 828739306377019400) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 1026906486007955484) (lf 7010456379322219577356) (lf 13221568645)) (node (lf 1450149) (lf 963856087936090140) (lf 1450149) (lf 1450149)) (node (lf 180324806459400) (lf 900819988146356278) (lf 180324806459400) (lf 180324806459400)) (node (lf 9445818464107209818288) (lf 1117010363788755030) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456905) (lf 105562176995392) (lf 999913476418420756) (lf 11879456905)) (node (lf 11216124835161333661712) (lf 1035913684658733084) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107619411) (lf 1080973869248479290) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 1130494775330652172) (lf 3187075) (lf 3187075))) (node (node (lf 153933305790484) (lf 8412417942723020161048) (lf 855785095276511268) (lf 153933305790484)) (node (lf 9076653869361651925158) (lf 963864884297777196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 8486466149786613104704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 1130525563401519142) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 963853889181499416) (lf 1071961177267748926) (lf 2885984291)) (node (lf 141300197744817) (lf 900818886621462580) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040911047) (lf 8855473093253559795784) (lf 16040911047) (lf 16040911047)) (node (lf 3375461) (lf 8191029983444245594120) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205143287027277828) (lf 1080958477897957420) (lf 909828289194442764) (lf 9740205143287027277828)) (node (lf 1342130966965346338) (lf 864776897476165660) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1712329) (lf 963870382929657910) (lf 1712329) (lf 1712329)) (node (lf 1728691) (lf 136347495776346) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 125353654517836) (lf 828759098526138390) (lf 12013723795)) (node (lf 3691421747) (lf 819749694074175532) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419007622332438) (lf 117656200593466) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 1130507970007253012) (lf 3178761) (lf 3178761))) (node (node (lf 12416393365) (lf 810731499703140376) (lf 7453277330577507614758) (lf 12416393365)) (node (lf 16711622837) (lf 1008900882987483180) (lf 16711622837) (lf 16711622837)) (node (lf 14967029966) (lf 9150593972437638709312) (lf 14967029966) (lf 14967029966)) (node (lf 3359031) (lf 138002669371440) (lf 3359031) (lf 3359031))) (node (node (lf 55528357404707) (lf 1026904286380720152) (lf 8191264200311683235902) (lf 55528357404707)) (node (lf 6644359235) (lf 963869282344288308) (lf 6644359235) (lf 6644359235)) (node (lf 1974501) (lf 123151745499212) (lf 1974501) (lf 1974501)) (node (lf 3408241) (lf 7305703361494888349704) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 999913475613114376) (lf 1138821)) (node (lf 99517413499013) (lf 8855211860285916020764) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 98964503085108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826572574799) (lf 131948912394316) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 963870384875814966) (lf 6493992585651732906004) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1116978477548535836) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1026920779055136822) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 126452293779558) (lf 25233924214) (lf 25233924214))) (node (node (lf 12147957909) (lf 9060728922) (lf 8781559988681230073878) (lf 12147957909)) (node (lf 99517816152213) (lf 1116987273641410604) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101255833) (lf 126452293746746) (lf 15101255833) (lf 15101255833)) (node (lf 3277077) (lf 1130494776270176282) (lf 3277077) (lf 3277077))) (node (node (lf 1946378253) (lf 1035911484024504344) (lf 909828291207708714) (lf 1946378253)) (node (lf 69823350956091) (lf 8264961099116549947444) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 1035937872303718472) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 5682272791614206427148) (lf 1409359877)) (node (lf 11879637157) (lf 819740899189112860) (lf 11879637157) (lf 11879637157)) (node (lf 118211393151171) (lf 864791190053584950) (lf 118211393151171) (lf 118211393151171)) (node (lf 202317723713584) (lf 8486529212276024311894) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695879) (lf 123154362794042) (lf 855785094202769428) (lf 1695879)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 1026926274868150330) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884563640414) (lf 138001058430984) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615582834835) (lf 136348770959466) (lf 7453376403172240179226) (lf 100615582834835)) (node (lf 101717107957911) (lf 8265042159511796252716) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 900825487046672448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 1130514568150859812) (lf 3293467) (lf 3293467))) (node (node (lf 12953297049) (lf 900803495471939608) (lf 999900284157935664) (lf 12953297049)) (node (lf 1581121) (lf 1116991671687921716) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 1080973869248626760) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178845) (lf 5534689829625983565832) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11074183301) (lf 85771236130844) (lf 6272640659568023879692) (lf 11074183301)) (node (lf 12416589961) (lf 1035913683047759900) (lf 12416589961) (lf 12416589961)) (node (lf 14027399367) (lf 963870381587398710) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 1080987063388209242) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 109960223211592) (lf 7453178242589612261398) (lf 14027202705)) (node (lf 12953460911) (lf 1080949680932519964) (lf 12953460911) (lf 12953460911)) (node (lf 1728707) (lf 6040420410) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 1130507969470382092) (lf 3252619) (lf 3252619))) (node (node (lf 10268893333) (lf 6641602569237720039448) (lf 7453340379872779288612) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 963864885371519020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 963875881829974080) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 1130507971483648042) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 963853891597418520) (lf 114362498351174) (lf 11208532131)) (node (lf 12953559217) (lf 8412616116499787612212) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526599) (lf 1117002666804592712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506533) (lf 6493992579054663139336) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9731907717) (lf 819754097556504628) (lf 7453340366678639755276) (lf 9731907717)) (node (lf 94569476931722) (lf 7896107269240841109532) (lf 94569476931722) (lf 94569476931722)) (node (lf 1663051) (lf 1008906378532306998) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 136347898544218) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 136348770959436) (lf 882806692101259286) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 7896026213243641315372) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 7114276922) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 1130525562193559572) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 8412526029114077249560) (lf 909828290939273254) (lf 1269787)) (node (lf 34638576115755) (lf 1035922479409578028) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 8855464081656258527296) (lf 1843423) (lf 1843423)) (node (lf 3522871) (lf 138001998348358) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275589) (lf 1080947480969691160) (lf 936859786455629894) (lf 55528894275589)) (node (lf 15235326147) (lf 963869284760207412) (lf 15235326147) (lf 15235326147)) (node (lf 1974473) (lf 131948912263244) (lf 1974473) (lf 1974473)) (node (lf 3539313) (lf 909828288926007304) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 702645113813434392) (lf 6051198665889813790732) (lf 1204359)) (node (lf 8412526040113556504708) (lf 810733698726395932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359235) (lf 963870381587251254) (lf 56629748359235) (lf 56629748359235)) (node (lf 13503521126143666995278) (lf 136347898544204) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 774704907278172292) (lf 1026920779927552054) (lf 828753600833699860) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 8412679153700431380508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 1035927978309894198) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 1117024657037197418) (lf 2040055) (lf 2040055))) (node (node (lf 12147925125) (lf 123154631311456) (lf 7453223280784909303834) (lf 12147925125)) (node (lf 846777897163571364) (lf 7896071249239915102252) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1843353) (lf 1117024657037197370) (lf 1843353) (lf 1843353)) (node (lf 3227927) (lf 1130507970409906202) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 83571339903000) (lf 8781505956480817807402) (lf 86322065875085)) (node (lf 34638576148511) (lf 8855256909476329340980) (lf 34638576148511) (lf 34638576148511)) (node (lf 195719848542276) (lf 109959619117128) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260743) (lf 138003609157726) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 819740903148535836) (lf 828744804203675660) (lf 2483134469)) (node (lf 12416589991) (lf 8412535038512355262492) (lf 12416589991) (lf 12416589991)) (node (lf 8486466154191170060422) (lf 864791191127326774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248952559) (lf 1035945569153761366) (lf 17248952559) (lf 17248952559))) (node (node (lf 1140957193) (lf 9329000506) (lf 114361558532116) (lf 1140957193)) (node (lf 62126769446957) (lf 9150593952646429409308) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 105561572507706) (lf 132506252353681) (lf 132506252353681)) (node (lf 17249018097) (lf 1130514566271811592) (lf 17249018097) (lf 17249018097))) (node (node (lf 819738705199775878) (lf 1117024658312331376) (lf 6272640672762163413028) (lf 819738705199775878)) (node (lf 105015642841255) (lf 963864884029259820) (lf 105015642841255) (lf 105015642841255)) (node (lf 745501) (lf 1026926274868248640) (lf 745501) (lf 745501)) (node (lf 3227941) (lf 1130496976098770982) (lf 3227941) (lf 3227941))) (node (node (lf 15101075601) (lf 83568924131352) (lf 7453376415266868084784) (lf 15101075601)) (node (lf 21475369008) (lf 7896071253637961613364) (lf 21475369008) (lf 21475369008)) (node (lf 65427854647335) (lf 8486511190180933402696) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277151) (lf 936830095480487944) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 94567060308012) (lf 828755799320117260) (lf 1122439)) (node (lf 828759099600830600) (lf 85770363158556) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512009) (lf 1035927976699068470) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 1080989262411497562) (lf 2023651) (lf 2023651))) (node (node (lf 3422724115) (lf 109960223342664) (lf 7453223278585886048278) (lf 3422724115)) (node (lf 106114751766673) (lf 7084360466799689891884) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728709) (lf 7114162234) (lf 1728709) (lf 1728709)) (node (lf 3318163) (lf 1130525561656688652) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 774702704831594520) (lf 7453376408669798318116) (lf 10268893321)) (node (lf 12953526455) (lf 1008900880974168108) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418639) (lf 105560230543424) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 138002669322282) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 1116976278525394968) (lf 122059750834270) (lf 11476983971)) (node (lf 17248559281) (lf 963869282075770932) (lf 17248559281) (lf 17248559281)) (node (lf 135805726941351) (lf 117653784674380) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457383) (lf 828753600028393480) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1269899) (lf 98965375369268) (lf 936857583540027404) (lf 1269899)) (node (lf 26941055131661) (lf 8486403079600620503068) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607107) (lf 1080963973643976758) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800663) (lf 9150621011627589025888) (lf 8523800663) (lf 8523800663))) (node (node (lf 29139004497941) (lf 1080981567373705302) (lf 999900282413105174) (lf 29139004497941)) (node (lf 12148170899) (lf 819749697295401004) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 1026943867054456890) (lf 16577650887) (lf 16577650887)) (node (lf 3244301) (lf 1130494776001740822) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 819738698957897752) (lf 7453340380972290916390) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 1080958476085968940) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821457) (lf 9150620994035402981440) (lf 17248821457) (lf 17248821457)) (node (lf 3473723) (lf 138004682702958) (lf 3473723) (lf 3473723))) (node (node (lf 10773348927599370608644) (lf 1080947481909264408) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15235375299) (lf 1080962874132348980) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 1035951066443415628) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375481) (lf 7453340364479616499720) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 7453367386077380771848) (lf 286725)) (node (lf 125906229436579) (lf 7379472334386467536924) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 8855446060660679245876) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 125351439925324) (lf 15906676909) (lf 15906676909))) (node (node (lf 42334217805837) (lf 1116991672695062580) (lf 6272568606372032331796) (lf 42334217805837)) (node (lf 97318390292621) (lf 963856087936237596) (lf 97318390292621) (lf 97318390292621)) (node (lf 113263322349706) (lf 1008906379203444790) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130775) (lf 1117015861346893920) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516071190675) (lf 125353654517850) (lf 7453367393773962166294) (lf 99516071190675)) (node (lf 29140480991253) (lf 900814488306401324) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1035953265466703930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 1130511268676403222) (lf 3244303) (lf 3244303))) (node (node (lf 10404369013426501148690) (lf 8855256894083166552088) (lf 936859784308146214) (lf 10404369013426501148690)) (node (lf 12953559197) (lf 1116987274044571692) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 9150666030031676768320) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 1130525565012131902) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 900803497418096664) (lf 7010429357724455305228) (lf 1597579)) (node (lf 161635054829607) (lf 8264952078723155656732) (lf 161635054829607) (lf 161635054829607)) (node (lf 56630151012419) (lf 100062672142390) (lf 56630151012419) (lf 56630151012419)) (node (lf 131957436235950) (lf 1080981565830021206) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187979) (lf 1116992772475125814) (lf 6494019607249497178132) (lf 1187979)) (node (lf 12819243183) (lf 1008892084881145884) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1080963974583681078) (lf 16040730831) (lf 16040730831)) (node (lf 2056381) (lf 1130484879457419272) (lf 2056381) (lf 2056381))) (node (node (lf 47830836387863) (lf 1080989264223535204) (lf 7010528444612839030810) (lf 47830836387863)) (node (lf 1499191) (lf 864785693569187884) (lf 1499191) (lf 1499191)) (node (lf 1117015867253129368) (lf 900825484630753344) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3408153) (lf 1130525562596212762) (lf 3408153) (lf 3408153))) (node (node (lf 846763051944411276) (lf 864774698452910104) (lf 8191264189316566958122) (lf 846763051944411276)) (node (lf 11732696719070832541726) (lf 963869282075623476) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15369789637) (lf 963880278534307912) (lf 15369789637) (lf 15369789637)) (node (lf 3490121) (lf 6051162634893771505672) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 85770967285788) (lf 6272586616372495335436) (lf 9463472261)) (node (lf 1368201) (lf 819740902544556060) (lf 1368201) (lf 1368201)) (node (lf 180324806475844) (lf 8265042165009354391606) (lf 180324806475844) (lf 180324806475844)) (node (lf 16175177905) (lf 117656200757334) (lf 16175177905) (lf 16175177905))) (node (node (lf 11879456909) (lf 963875882433953856) (lf 936857584076898324) (lf 11879456909)) (node (lf 1369155862660481040) (lf 1026906485403975708) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 8855446076609906933904) (lf 1026930672914726970) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17248821441) (lf 1130485979237498892) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 702645109854011416) (lf 7453250307880231714852) (lf 1253401)) (node (lf 135802505322647) (lf 94565114150956) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 105561572606016) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 1130512369261789222) (lf 3227943) (lf 3227943))) (node (node (lf 123158188458128) (lf 1080947480969445400) (lf 891817192172601406) (lf 123158188458128)) (node (lf 12953575609) (lf 864790091615698996) (lf 12953575609) (lf 12953575609)) (node (lf 15504007367) (lf 9150611991234194735176) (lf 15504007367) (lf 15504007367)) (node (lf 3440993) (lf 7010438362724686807048) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40133852209157) (lf 1008900883859898412) (lf 7453277316283856453644) (lf 40133852209157)) (node (lf 1342104577746755618) (lf 8265006121918684200988) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1646789) (lf 963870381855916086) (lf 1646789) (lf 1646789)) (node (lf 2056371) (lf 1117019159478976602) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 9328869452) (lf 6494019608349008805910) (lf 10403094675)) (node (lf 16174686353) (lf 810742498040643628) (lf 16174686353) (lf 16174686353)) (node (lf 52232641372183) (lf 1026938369496236090) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 1130496974890811412) (lf 3514795) (lf 3514795))) (node (node (lf 10268876937) (lf 8855211858086892765208) (lf 828755801064947750) (lf 10268876937)) (node (lf 106115288703129) (lf 94566456442924) (lf 106115288703129) (lf 106115288703129)) (node (lf 15034212566) (lf 8486511185782886891584) (lf 15034212566) (lf 15034212566)) (node (lf 3424565) (lf 1130511270421233712) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 8486529178191163850776) (lf 7453376422963449479230) (lf 8338730055520019054755)) (node (lf 5570601027) (lf 98963160662068) (lf 5570601027) (lf 5570601027)) (node (lf 1974503) (lf 1080981565829988428) (lf 1974503) (lf 1974503)) (node (lf 3285391) (lf 7453250292487068925960) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 936859782294880264) (lf 548899)) (node (lf 12148056197) (lf 8264916049926136627228) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 8855473082258443518004) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574827) (lf 1080990361923141708) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887797121271134789636) (lf 900819990092513334) (lf 936831195797438484) (lf 9887797121271134789636)) (node (lf 103915728511117) (lf 1035913683047907356) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996997) (lf 8486529194683838267446) (lf 5167996997) (lf 5167996997)) (node (lf 16577650871) (lf 1117018060370149476) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 9329000538) (lf 8191246163922941165590) (lf 99516339658901)) (node (lf 169328347742228) (lf 1035922479140782124) (lf 169328347742228) (lf 169328347742228)) (node (lf 1761433) (lf 126450951569466) (lf 1761433) (lf 1761433)) (node (lf 3178773) (lf 1130525562327777302) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 83567984459800) (lf 7010555475006696325162) (lf 1286173)) (node (lf 1564735) (lf 819754093328646196) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 109957203198024) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 1130514570432561222) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 1008889888475185176) (lf 936830095748923404) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 819740897981153308) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106405347394) (lf 7379562420672666271798) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407076245678) (lf 8486511197877514797142) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 117656804573242) (lf 7010555462912068419604) (lf 1433739)) (node (lf 16040452267) (lf 1080949679992815644) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 963875879145439290) (lf 14966972615) (lf 14966972615)) (node (lf 140754267504828) (lf 1130494775062216712) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10256777031044749778962) (lf 1117019160485757030) (lf 114361558581274) (lf 10256777031044749778962)) (node (lf 11437512784544503578662) (lf 900814488574951468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586635) (lf 900825485704495168) (lf 6107586635) (lf 6107586635)) (node (lf 3195163) (lf 1130500274499485732) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 900803494398197784) (lf 882806693846089776) (lf 4228112407)) (node (lf 12886466734) (lf 1035926877187293236) (lf 12886466734) (lf 12886466734)) (node (lf 1062975421309026468) (lf 1008916274136957000) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260747) (lf 7305541231908302716936) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 85771235967004) (lf 7453178237092054122508) (lf 10000375941)) (node (lf 12416491657) (lf 85767947239452) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 8855337975369133785142) (lf 114912455614661) (lf 114912455614661)) (node (lf 974947) (lf 1026943867054456922) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 109960223096904) (lf 1071971070456479764) (lf 14026940553)) (node (lf 11879702701) (lf 1080949679992946716) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 1117002666804314170) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 1130496974353940492) (lf 3195139) (lf 3195139))) (node (node (lf 1261021641035644936) (lf 8486204919017992585240) (lf 909828290805055524) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 8265105209906579554348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 963875880487796800) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 1130534359494672422) (lf 3162411) (lf 3162411))) (node (node (lf 3422855203) (lf 8265105198911463276568) (lf 114362364133444) (lf 3422855203)) (node (lf 17248559295) (lf 7896107282434980642868) (lf 17248559295) (lf 17248559295)) (node (lf 16040911015) (lf 9150620998433449492552) (lf 16040911015) (lf 16040911015)) (node (lf 3391845) (lf 7453178234893030866952) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1188989885118226436) (lf 1116987274648551468) (lf 114361558466572) (lf 1188989885118226436)) (node (lf 783720904639398026) (lf 8855301932278463594524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399305) (lf 8855401025763917086774) (lf 14027399305) (lf 14027399305)) (node (lf 1126035161941164210) (lf 8456585306) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161207443) (lf 9329000524) (lf 7453277321781414592534) (lf 14161207443)) (node (lf 3959857203) (lf 7084369473998944649260) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248573974) (lf 123151745499194) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211529) (lf 1130512368053829652) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 810731500911099928) (lf 855785095410728998) (lf 12416393353)) (node (lf 12953526425) (lf 8855464070661142249516) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1008911878103760960) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 1130525564072607792) (lf 3408183) (lf 3408183))) (node (node (lf 55528894275619) (lf 1035911484293300248) (lf 8781560010671462629438) (lf 55528894275619)) (node (lf 13356277955) (lf 8265105214304626065460) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 125351037190220) (lf 2040037) (lf 2040037)) (node (lf 3441009) (lf 7453277314084833198088) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1071971069651173384) (lf 1204357)) (node (lf 125906229502117) (lf 9150359765465805717532) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1080962875072053300) (lf 1630279) (lf 1630279)) (node (lf 69826438324327) (lf 136347495776332) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 702640716170477700) (lf 100064886997046) (lf 7453223277486374420500) (lf 702640716170477700)) (node (lf 6936768500368374268044) (lf 85770363306012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 1035927976967716918) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 9150666050922397696102) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339626117) (lf 9329164378) (lf 6272631660065350516762) (lf 99516339626117)) (node (lf 103916265447573) (lf 94566456180780) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868569) (lf 131948912394298) (lf 16711868569) (lf 16711868569)) (node (lf 3293461) (lf 1130496975293464602) (lf 3293461) (lf 3293461))) (node (node (lf 10537361557) (lf 83569997725720) (lf 114361558712362) (lf 10537361557)) (node (lf 35738356211743) (lf 8412535051706494795828) (lf 35738356211743) (lf 35738356211743)) (node (lf 1035953273856082082) (lf 109958276939848) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 138002669584458) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 83571944439832) (lf 6051207673089068548108) (lf 2483101701)) (node (lf 12416508069) (lf 7896026204447548293148) (lf 12416508069) (lf 12416508069)) (node (lf 127008023044291) (lf 8265006136212335362102) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723713584) (lf 1026938369899003990) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695919) (lf 123154631229498) (lf 882806691967041556) (lf 1695919)) (node (lf 8781505959783715651750) (lf 8486511165991677591580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 1035933474257109050) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640382) (lf 1130507969201946632) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118207768879251) (lf 9060728938) (lf 936857584479551514) (lf 118207768879251)) (node (lf 105015777091751) (lf 8486403088396713525292) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 963875879145537600) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326235) (lf 138002669273124) (lf 3326235) (lf 3326235))) (node (node (lf 12953297041) (lf 8855337958876459368472) (lf 7453340386469849055280) (lf 12953297041)) (node (lf 175926223028272) (lf 98964502691892) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 1117002666804461640) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195229) (lf 6124985639985762959368) (lf 3195229) (lf 3195229)))) (node (node (node (lf 13221666949) (lf 810742500255236140) (lf 828753600296828940) (lf 13221666949)) (node (lf 1515697) (lf 85769020981276) (lf 1515697) (lf 1515697)) (node (lf 14027399367) (lf 100061598548022) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 1117015860944044122) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 109960491647048) (lf 6272631657866327261206) (lf 1204243)) (node (lf 16174686383) (lf 1116978477951549468) (lf 16174686383) (lf 16174686383)) (node (lf 1728659) (lf 123151745384506) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 1130512367516958732) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 774702702684110872) (lf 8781505953182282924068) (lf 84122774184073)) (node (lf 106115288719541) (lf 8855401020266358947884) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451415) (lf 1008911876090445888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 1130511270018580522) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 1008889885857890328) (lf 1071965575314260038) (lf 11476967587)) (node (lf 12953526449) (lf 8486403092794760036404) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526567) (lf 109959619362888) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539301) (lf 7305649318299359805448) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13490004101) (lf 98965375107124) (lf 7453367388276404027404) (lf 13490004101)) (node (lf 95668988559498) (lf 900805693421453340) (lf 95668988559498) (lf 95668988559498)) (node (lf 50032947060803) (lf 1026920777310224438) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147479) (lf 8855464099248444571744) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 9060728908) (lf 891813891356016662) (lf 1220629)) (node (lf 3959840787) (lf 819749696221659180) (lf 3959840787) (lf 3959840787)) (node (lf 14967038151) (lf 131948912263226) (lf 14967038151) (lf 14967038151)) (node (lf 3326217) (lf 1130534358286712852) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 8486313005409049673752) (lf 114361558679590) (lf 32437673631771)) (node (lf 34638576050203) (lf 8855473077860397006892) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321425) (lf 9150611986836148224064) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 138002266783818) (lf 3359035) (lf 3359035))) (node (node (lf 10773132750418740527108) (lf 1116976278525526040) (lf 999913479773864006) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 1008905279020679220) (lf 13624729795) (lf 13624729795)) (node (lf 2040009) (lf 136347495645260) (lf 2040009) (lf 2040009)) (node (lf 3359091) (lf 114361558433800) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335431) (lf 774702707851493400) (lf 6124985642184786214924) (lf 1335431)) (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 100061598400566) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584177088541540430) (lf 1008923970718351446) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 253969) (lf 100064618692662) (lf 7305658332095684329492) (lf 253969)) (node (lf 8707709974640019669132) (lf 8486466129995403804700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 1080963973644107830) (lf 7449862223) (lf 7449862223)) (node (lf 2105593) (lf 131949851967594) (lf 2105593) (lf 2105593))) (node (node (lf 6641530511650192507012) (lf 1080987064931844192) (lf 6272640667264605274138) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 864785692495446060) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2040009) (lf 131949851967546) (lf 2040009) (lf 2040009)) (node (lf 3277079) (lf 1130511268944838682) (lf 3277079) (lf 3277079))) (node (node (lf 10537312397) (lf 7379562404179991855128) (lf 936856486041649194) (lf 10537312397)) (node (lf 69823216705591) (lf 819754096684089396) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542244) (lf 963880277460566088) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293511) (lf 138004682899566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 819740903416971292) (lf 7453160222693544607756) (lf 4630618117)) (node (lf 11879637129) (lf 8486322014807327686684) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489772093574) (lf 8855301946572114755638) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175194321) (lf 8855473100950141190230) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473613) (lf 136348502523962) (lf 7453340371076686266388) (lf 3288473613)) (node (lf 62125695672337) (lf 1008892086894460956) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670280) (lf 109956263641146) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17249018081) (lf 138002669043720) (lf 17249018081) (lf 17249018081))) (node (node (lf 963853893275631750) (lf 136348502573176) (lf 828753601907441700) (lf 963853893275631750)) (node (lf 105015642841239) (lf 94564040409132) (lf 105015642841239) (lf 105015642841239)) (node (lf 794701) (lf 1035933474257207360) (lf 794701) (lf 794701)) (node (lf 3260709) (lf 1130500274633703462) (lf 3260709) (lf 3260709))) (node (node (lf 105563586494608) (lf 1008889885857775640) (lf 936857585955946544) (lf 105563586494608)) (node (lf 106115691421881) (lf 864790090541957172) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219142) (lf 1008916274808094792) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293535) (lf 6051207670890045292552) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1237127) (lf 94567328743468) (lf 7010528436916257636364) (lf 1237127)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 100062672289846) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 1117018059967332442) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 109960491778120) (lf 936838892513165334) (lf 1812127763)) (node (lf 132504104607917) (lf 810742496027377708) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728661) (lf 131948912148538) (lf 1728661) (lf 1728661)) (node (lf 3350935) (lf 1130534357749841932) (lf 3350935) (lf 3350935))) (node (node (lf 12416393367) (lf 8264916047727113371672) (lf 936857585150640164) (lf 12416393367)) (node (lf 136902151184567) (lf 1035922479141044268) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 1080969471202115648) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 1130525563669954602) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 83571340165144) (lf 130855843856494) (lf 12013854883)) (node (lf 9445602264933595545776) (lf 98962086920244) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 1008923970718318668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 7305658325498614562824) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1400971) (lf 1008905281637974068) (lf 936859782563315724) (lf 1400971)) (node (lf 24741897609229) (lf 900805694495195164) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782594) (lf 1116992771199811638) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 8523800631) (lf 1035951068054077536) (lf 8523800631) (lf 8523800631))) (node (node (lf 29138736029701) (lf 1117010364392734806) (lf 1071957876451164182) (lf 29138736029701)) (node (lf 12282388643) (lf 8855256905078282829868) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 123152416636986) (lf 14430036119) (lf 14430036119)) (node (lf 3260685) (lf 1130496975025029142) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 7379517368183718068248) (lf 8781505954281794551846) (lf 50031738707987)) (node (lf 1414164371814563866) (lf 1116987273641803820) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 1035933475868033088) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 1130511271360757822) (lf 3522875) (lf 3522875))) (node (node (lf 11611185315) (lf 1116976278928293912) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 1116991671688183860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 123152416637004) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408249) (lf 936853185225015304) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 936856483759947784) (lf 548869)) (node (lf 12148121765) (lf 774704902915325980) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 1008905281033994292) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957302001836) (lf 1080989262411497548) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 9887652997286160605188) (lf 1116991672963498036) (lf 828744804740546580) (lf 9887652997286160605188)) (node (lf 103915460059301) (lf 85767947386908) (lf 103915460059301) (lf 103915460059301)) (node (lf 13826089098) (lf 8855446061760190873654) (lf 13826089098) (lf 13826089098)) (node (lf 16712130743) (lf 1080989262411546724) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 126452897726554) (lf 936856484699471894) (lf 99516339626131)) (node (lf 169328347856932) (lf 94563100737580) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843415) (lf 125351439925306) (lf 1843415) (lf 1843415)) (node (lf 3260687) (lf 1130512368188047382) (lf 3260687) (lf 3260687))) (node (node (lf 10470252682) (lf 9150404799263056248856) (lf 8191264187117543702566) (lf 10470252682)) (node (lf 12685058221) (lf 819754092120686644) (lf 12685058221) (lf 12685058221)) (node (lf 6913024067) (lf 1080969472141819968) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 1130534361105285182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 963853892201398296) (lf 7231790286609372577804) (lf 1335443)) (node (lf 1324114369164140578) (lf 8486313007608072929308) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 56630687883331) (lf 1080963973643714614) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080995317645164718) (lf 1117010363385856086) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 109960223064122) (lf 7010528441314304147476) (lf 1187975)) (node (lf 16040468655) (lf 1026906483659063324) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1116992771602710582) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 1130485978969063432) (lf 2105581) (lf 2105581))) (node (node (lf 47832447000599) (lf 1117018061242564708) (lf 7453250302382673575962) (lf 47832447000599)) (node (lf 30239992635415) (lf 8855301941074556616748) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087635) (lf 8265042170506912530496) (lf 6376087635) (lf 6376087635)) (node (lf 3424537) (lf 1130534358689366042) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 9150449835259330035736) (lf 8781559999676346351658) (lf 2080595991)) (node (lf 106115691372719) (lf 98962086772788) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909316706469) (lf 8855401035659521736776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162443) (lf 6272523563778688778248) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 85771235721244) (lf 6493947545257412608012) (lf 10000343173)) (node (lf 12416589989) (lf 900805692213379100) (lf 12416589989) (lf 12416589989)) (node (lf 1477220814650114056) (lf 8412616117599299239990) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17248952529) (lf 9150666042126304673878) (lf 17248952529) (lf 17248952529))) (node (node (lf 14026940557) (lf 105562176700480) (lf 8191246162823429537812) (lf 14026940557)) (node (lf 11216124835161333661712) (lf 1035913683316555804) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1080987069898621072) (lf 1035937872303685690) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1157561459784024256) (lf 1130488178260787212) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 13745439023113) (lf 702645110793535512) (lf 828759099465662500) (lf 13745439023113)) (node (lf 135801968320663) (lf 1116987273641558060) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 963875879414054976) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 1130514568285077542) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 1116976278525280280) (lf 909831590682116158) (lf 1335331)) (node (lf 141300197744825) (lf 8855301945472603127860) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007335) (lf 1026930674659786824) (lf 15504007335) (lf 15504007335)) (node (lf 3490145) (lf 7453160220494521352200) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40133852274697) (lf 1035922481624170540) (lf 936845488911941644) (lf 40133852274697)) (node (lf 1342130966025822242) (lf 8412580074508629049372) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 13490495625) (lf 8412679167994082541622) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 126452293746778) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 123154362794060) (lf 828755799991205910) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 9150395803058917769260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12618104422856248672326) (lf 117654858416186) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 1130500273425743892) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 9150359763266782461976) (lf 7453250308979743342630) (lf 12416393365)) (node (lf 136902151184565) (lf 8412724198492798189612) (lf 136902151184565) (lf 136902151184565)) (node (lf 15034212558) (lf 1008911876761583680) (lf 15034212558) (lf 15034212558)) (node (lf 3473717) (lf 1130512369932877872) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 1026904285038542872) (lf 936857586895470654) (lf 1351717)) (node (lf 5033746499) (lf 1080962874132234292) (lf 5033746499) (lf 5033746499)) (node (lf 2040039) (lf 1117010363385823308) (lf 2040039) (lf 2040039)) (node (lf 3309935) (lf 936842190108573704) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1161964990027153412) (lf 3359103) (lf 8191264170624869285896) (lf 1161964990027153412)) (node (lf 15369412773) (lf 8412490002516081475612) (lf 15369412773) (lf 15369412773)) (node (lf 13490495621) (lf 1035926878798266420) (lf 13490495621) (lf 13490495621)) (node (lf 62129856929871) (lf 1117019159478976588) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 100064618446902) (lf 7453178241490100633620) (lf 95118293082253)) (node (lf 130304007577741) (lf 85769021128732) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1026920777712959542) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117028512710705334) (lf 1080990361923174502) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537345173) (lf 131950724382810) (lf 936859783234404374) (lf 10537345173)) (node (lf 101716973740181) (lf 94565114003500) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101255881) (lf 1080990361923141690) (lf 15101255881) (lf 15101255881)) (node (lf 3195157) (lf 1130534358420930582) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 83568923983896) (lf 7453277332776530870314) (lf 15944730714125)) (node (lf 35738356244535) (lf 7896026217641687826484) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1008916274136842312) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 138002669551686) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 1035911486239457304) (lf 8191020978444014092300) (lf 1089541)) (node (lf 15503646887) (lf 7084369465202851627036) (lf 15503646887) (lf 15503646887)) (node (lf 12027736550504854519879) (lf 864791189114060854) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1974385) (lf 8855446079352376918102) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 9060433978) (lf 7453277320681902964756) (lf 1695883)) (node (lf 12819226791) (lf 1116978477548650524) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 105559156588602) (lf 16040714439) (lf 16040714439)) (node (lf 69826975096895) (lf 1130496974085505032) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256777044238889312274) (lf 126452897923174) (lf 999900282681540634) (lf 10256777044238889312274)) (node (lf 11437512784544503578646) (lf 7896107278036934131756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586587) (lf 8855337980866691924032) (lf 6107586587) (lf 6107586587)) (node (lf 3244315) (lf 138001058660388) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 8265042148516679974936) (lf 909828291610361904) (lf 6375596055)) (node (lf 105565935550638) (lf 98963160514612) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 1026930672914874440) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7453115184498247565320) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 828752500785184780) (lf 11074117765)) (node (lf 1515685) (lf 1008892084880883740) (lf 1515685) (lf 1515685)) (node (lf 13490512069) (lf 9150485880549023481910) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 1035951066443415642) (lf 974899) (lf 974899))) (node (node (lf 1450129) (lf 109960491532360) (lf 6272586621870053474326) (lf 1450129)) (node (lf 106114751783085) (lf 1116978477548781596) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 109959619084346) (lf 5839151123) (lf 5839151123)) (node (lf 3219847) (lf 1130500272888872972) (lf 3219847) (lf 3219847))) (node (node (lf 153933305790472) (lf 702645111867277336) (lf 114361558663204) (lf 153933305790472)) (node (lf 9076626847213796245654) (lf 8412679162496524402732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 8855401031261475225664) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 1130500274902138922) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 8412679151501408124952) (lf 1071964475802632260) (lf 2886000675)) (node (lf 106115557171377) (lf 900818887560986676) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781959) (lf 1035937873914544200) (lf 16577781959) (lf 16577781959)) (node (lf 3424613) (lf 936833394015420424) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1188989885655097348) (lf 1116987274916986924) (lf 999900281742016524) (lf 1188989885655097348)) (node (lf 783720904639398026) (lf 864776898818342940) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399305) (lf 9150548930943806783542) (lf 14027399305) (lf 14027399305)) (node (lf 2023543) (lf 1117024657037197402) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 131950724382796) (lf 936845489583030294) (lf 12013756563)) (node (lf 3557187619) (lf 7379517379178834346028) (lf 3557187619) (lf 3557187619)) (node (lf 14967038163) (lf 125351037190202) (lf 14967038163) (lf 14967038163)) (node (lf 3227913) (lf 1130514567077117972) (lf 3227913) (lf 3227913))) (node (node (lf 1253513) (lf 7896017195049270280216) (lf 882806693175001126) (lf 1253513)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 23623114846) (lf 8486529200181396406336) (lf 23623114846) (lf 23623114846)) (node (lf 3424567) (lf 1130534360165761072) (lf 3424567) (lf 3424567))) (node (node (lf 55528894341157) (lf 8855473066865280729112) (lf 999913479236993086) (lf 55528894341157)) (node (lf 13624713411) (lf 8412679166894570913844) (lf 13624713411) (lf 13624713411)) (node (lf 1876169) (lf 126450683035724) (lf 1876169) (lf 1876169)) (node (lf 3457393) (lf 936845488643506184) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 5534689831825006821388) (lf 1335429)) (node (lf 125905692565637) (lf 774704906270769180) (lf 125905692565637) (lf 125905692565637)) (node (lf 43435608825923) (lf 900819985864540214) (lf 43435608825923) (lf 43435608825923)) (node (lf 61030076833871) (lf 8456585292) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 774698310208405636) (lf 1008906381149601846) (lf 936838892378947604) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 963856088204754972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 8855473083357955145782) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 1080990362862747750) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537312389) (lf 1026943869403299936) (lf 6493992588950267789338) (lf 10537312389)) (node (lf 101716973625493) (lf 7379562415175108132908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843401) (lf 136347495776314) (lf 1843401) (lf 1843401)) (node (lf 3162391) (lf 1130500273828397082) (lf 3162391) (lf 3162391))) (node (node (lf 10537361549) (lf 1080947480969297944) (lf 999900283755282474) (lf 10537361549)) (node (lf 69823350956087) (lf 8486322028001467220020) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 1080973869248512072) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 1130525565817438282) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 774704907143184412) (lf 6272568601973985820684) (lf 4630585349)) (node (lf 11208532105) (lf 819740900128636956) (lf 11208532105) (lf 11208532105)) (node (lf 7896134315035445444742) (lf 8412580088802280210486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 24696987696) (lf 8855464093750886432854) (lf 24696987696) (lf 24696987696))) (node (node (lf 927837190414745734) (lf 125353654517818) (lf 891813891221798932) (lf 927837190414745734)) (node (lf 1450033) (lf 1008892085552283676) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 105560230330426) (lf 132506252353743) (lf 132506252353743)) (node (lf 1720444884563509310) (lf 1130511267736879112) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782161559) (lf 9329164394) (lf 936859783502839834) (lf 118209782161559)) (node (lf 105015777091735) (lf 900814490588217388) (lf 105015777091735) (lf 105015777091735)) (node (lf 794715) (lf 105559156686912) (lf 794715) (lf 794715)) (node (lf 3178789) (lf 1130525563267301412) (lf 3178789) (lf 3178789))) (node (node (lf 15101075613) (lf 9150485864056349065240) (lf 8781505959779352690736) (lf 15101075613)) (node (lf 21475369022) (lf 7379562419573154644020) (lf 21475369022) (lf 21475369022)) (node (lf 65428391780391) (lf 109959619231816) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162463) (lf 828743704423596040) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221798021) (lf 819749699509993516) (lf 7453232280287582666764) (lf 13221798021)) (node (lf 1450121) (lf 1080949679992553500) (lf 1450121) (lf 1450121)) (node (lf 114912455614601) (lf 1008906378532192310) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 123153758814298) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 6493992586751244533782) (lf 1543675923)) (node (lf 12953460909) (lf 6715425585324827770924) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 125351037075514) (lf 14430134467) (lf 14430134467)) (node (lf 3285391) (lf 1130514566540247052) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462613) (lf 7379472332187444281368) (lf 7453367401470543560740) (lf 101715094462613)) (node (lf 12416639157) (lf 9150548925446248644652) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451407) (lf 1026926274868363328) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391789) (lf 1130512369530224682) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 83569997987864) (lf 114362766786634) (lf 12013838499)) (node (lf 141300197695665) (lf 9150485879449511854132) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 1080973870188331080) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359079) (lf 7453223270889304653832) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7379382255801213173892) (lf 900818890580885556) (lf 936856484028383244) (lf 7379382255801213173892)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1035927976699183158) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 1026943868799320160) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496403) (lf 117656804606038) (lf 909828289865531414) (lf 15944596496403)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 136347495645242) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 1130488178931875862) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 8855247886883911794712) (lf 999900283486847014) (lf 50031738724379)) (node (lf 32439015923739) (lf 9150620983040286703660) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843409) (lf 1026926276613275712) (lf 1843409) (lf 1843409)) (node (lf 3391803) (lf 16846028984) (lf 3391803) (lf 3391803))) (node (node (lf 10773348927599370608674) (lf 83571340296216) (lf 1071971073811923014) (lf 10773348927599370608674)) (node (lf 14161600707) (lf 1026919677798596660) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664420122824) (lf 8456454220) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391859) (lf 999900281473581064) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597575) (lf 774702708119928856) (lf 6272559594774731063308) (lf 1597575)) (node (lf 56628540137507) (lf 810733699934355484) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 1008906378532044854) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503584176538450182222) (lf 1026938369496268886) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 647185) (lf 100064887128118) (lf 7453232284685629177876) (lf 647185)) (node (lf 8707709976289488437388) (lf 963856089278496796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 1116992771199942710) (lf 14027448523) (lf 14027448523)) (node (lf 2039993) (lf 136347898544234) (lf 2039993) (lf 2039993))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 828753601236353050) (lf 1237015)) (node (lf 828761849185206420) (lf 8265006130714777223212) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1646745) (lf 136347898544186) (lf 1646745) (lf 1646745)) (node (lf 3293463) (lf 1130512368456482842) (lf 3293463) (lf 3293463))) (node (node (lf 12684861589) (lf 864774696439644184) (lf 7453376411968333201450) (lf 12684861589)) (node (lf 11732417495893935570974) (lf 864790088797077556) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1603336999258325028) (lf 8265105225299742343240) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342663) (lf 1130534363252768862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 85771235573788) (lf 936831195260567564) (lf 2483200005)) (node (lf 1450151) (lf 819740901202378780) (lf 1450151) (lf 1450151)) (node (lf 8486466157489704943750) (lf 9150449851752004452406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194289) (lf 1035945570495938646) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473609) (lf 136348770959418) (lf 936853186030321684) (lf 3288473609)) (node (lf 62126769446929) (lf 8486529180390187106332) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322158224) (lf 963880277192015930) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249018049) (lf 1130525561388253192) (lf 17249018049) (lf 17249018049))) (node (node (lf 7896026202252887867526) (lf 136348771008632) (lf 7453232293481722200100) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 1008900880974053420) (lf 100617327796375) (lf 100617327796375)) (node (lf 794653) (lf 105560230428736) (lf 794653) (lf 794653)) (node (lf 3309861) (lf 138001058676774) (lf 3309861) (lf 3309861))) (node (node (lf 123155772539024) (lf 1026904284635693080) (lf 936859784979234864) (lf 123155772539024)) (node (lf 106115691421873) (lf 8265006135112823734324) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 8855446071655795523656) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 6124994647185017716744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 963864887317676076) (lf 7453250294686092181516) (lf 1368199)) (node (lf 58826892337187) (lf 864776895462899740) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027399365) (lf 1080963973643862070) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 125352782102618) (lf 2023603) (lf 2023603))) (node (node (lf 3422740499) (lf 1117002667811340360) (lf 828753600967917590) (lf 3422740499)) (node (lf 132503030833297) (lf 7896017206044386557996) (lf 132503030833297) (lf 132503030833297)) (node (lf 1613973) (lf 136347495530554) (lf 1613973) (lf 1613973)) (node (lf 3416479) (lf 1130485979774369812) (lf 3416479) (lf 3416479))) (node (node (lf 1253527) (lf 8412490000317058220056) (lf 936859784173928484) (lf 1253527)) (node (lf 12416639129) (lf 94565114265644) (lf 12416639129) (lf 12416639129)) (node (lf 105785658228184424664121374) (lf 1116998268757950528) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 1130534359763107882) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 8412724187497681911832) (lf 1071978769453793374) (lf 15235080355)) (node (lf 1597507) (lf 1008905279020564532) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1026938369496236108) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 7453232278088559411208) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1663115) (lf 1008905281906409524) (lf 8191264172823892541452) (lf 1663115)) (node (lf 26941055082509) (lf 8855337961075482624028) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328513094859710530) (lf 100064014581814) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 7986798679) (lf 1080987063388291168) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 117656804900950) (lf 7231979443291280621590) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 9150404810258172526636) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 1080987063388209210) (lf 16577650839) (lf 16577650839)) (node (lf 3293453) (lf 1130500273559961622) (lf 3293453) (lf 3293453))) (node (node (lf 10404224882845128286226) (lf 8412535036313332006936) (lf 936856485773213734) (lf 10404224882845128286226)) (node (lf 1414162721943142426) (lf 94566456573996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 1080969471202246720) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 1130512370872401982) (lf 3211583) (lf 3211583))) (node (node (lf 12148056227) (lf 6715389547731715719196) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 98964502954036) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 1080987063388209228) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3424633) (lf 8191210127429340741640) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 7453376393276635529224) (lf 286739)) (node (lf 11611185285) (lf 7895981168451274506268) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715013) (lf 8486529193584326639668) (lf 55530236715013) (lf 55530236715013)) (node (lf 1957999) (lf 125352782102604) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474236461060) (lf 98965107228724) (lf 7010438369321756573716) (lf 9887797112474236461060)) (node (lf 95119232770189) (lf 1008892084881031196) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624688778) (lf 9150593966940080570422) (lf 13624688778) (lf 13624688778)) (node (lf 16577781975) (lf 125352782151780) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 126453166162010) (lf 7453376400973216923670) (lf 10537312403)) (node (lf 169328347856916) (lf 963864884029112364) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761481) (lf 1080989262411497530) (lf 1761481) (lf 1761481)) (node (lf 3293455) (lf 1130514567211335702) (lf 3293455) (lf 3293455))) (node (node (lf 85772310036618) (lf 819738703521300504) (lf 999913477626380326) (lf 85772310036618)) (node (lf 12685058205) (lf 7084369478396991160372) (lf 12685058205) (lf 12685058205)) (node (lf 7181459523) (lf 1116998269160849472) (lf 7181459523) (lf 7181459523)) (node (lf 3375425) (lf 138002669535300) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 83571944144920) (lf 7305577262904345001996) (lf 1597587)) (node (lf 12282290339) (lf 8855247889082935050268) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 1116992771199549494) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957436039342) (lf 117656200626262) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433745) (lf 109960491499578) (lf 7453250299084138692628) (lf 1433745)) (node (lf 11745452199) (lf 1035913683048022044) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 900825483422728250) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 1130488177992351752) (lf 2105533) (lf 2105533))) (node (node (lf 47832446984211) (lf 125353654730852) (lf 7453277323980437848090) (lf 47832446984211)) (node (lf 34638307581975) (lf 9150449846254446313516) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087627) (lf 8412616123096857378880) (lf 6376087627) (lf 6376087627)) (node (lf 3490073) (lf 1130494776941264932) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 864774699795087384) (lf 1071971071932874794) (lf 4228112411)) (node (lf 105565935550638) (lf 1008905279020417076) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906676933) (lf 9150548940839411433544) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 6493884492663606050824) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 85771235835932) (lf 828747003226963980) (lf 11074084997)) (node (lf 11879620745) (lf 85767007715356) (lf 11879620745) (lf 11879620745)) (node (lf 180324806475784) (lf 8486403093894271664182) (lf 180324806475784) (lf 180324806475784)) (node (lf 16174948529) (lf 1080981566769725526) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187977) (lf 105562445267008) (lf 936859783100186644) (lf 1187977)) (node (lf 1369155863667154960) (lf 8855473069064303984668) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1728595) (lf 109958276907066) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 1130493675819008012) (lf 3162371) (lf 3162371))) (node (node (lf 1261021641035644936) (lf 8264843990133075312664) (lf 7453277329477995986980) (lf 1261021641035644936)) (node (lf 7010591510958326464662) (lf 94566456328236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034767) (lf 8412679173491640680512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 138002669289510) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 83571340050456) (lf 114361961480254) (lf 2617548835)) (node (lf 12953575601) (lf 864790092957876276) (lf 12953575601) (lf 12953575601)) (node (lf 16577847527) (lf 1035937872572366920) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 936831194992132104) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188963496839159812) (lf 94567328989228) (lf 855785093665898508) (lf 1188963496839159812)) (node (lf 1342130966965354539) (lf 8486367050803601473564) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 13490495625) (lf 8486466144289054965814) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 131948912394330) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 123154631229516) (lf 7453250300183650320406) (lf 10403111059)) (node (lf 1466419) (lf 810742499382820908) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1080981565829988410) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3383707) (lf 138001058529300) (lf 3383707) (lf 3383707))) (node (node (lf 1253525) (lf 774702707247513624) (lf 828759099599880230) (lf 1253525)) (node (lf 12416622745) (lf 8855446056262632734764) (lf 12416622745) (lf 12416622745)) (node (lf 123160269340878) (lf 8855446067257749012544) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 1130514568956166192) (lf 3522869) (lf 3522869))) (node (node (lf 29140078338083) (lf 8855464059666025971736) (lf 936859785918758974) (lf 29140078338083)) (node (lf 5570617411) (lf 98964502839348) (lf 5570617411) (lf 5570617411)) (node (lf 1892553) (lf 117656200593484) (lf 1892553) (lf 1892553)) (node (lf 3375473) (lf 828759097586614280) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 8781559980984648679432) (lf 1106053)) (node (lf 15369281669) (lf 8486276978811053899804) (lf 15369281669) (lf 15369281669)) (node (lf 15369543813) (lf 1116991671688314932) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574823) (lf 126452293746764) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 100064886882358) (lf 6272631656766815633428) (lf 95118293049477)) (node (lf 103915460010125) (lf 1080949679992700956) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 8855464076158700388406) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1117019159479009382) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 136348770959450) (lf 8191264178321450680342) (lf 99516071190661)) (node (lf 103915996995749) (lf 1080958476085575724) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711950551) (lf 1117019159478976570) (lf 16711950551) (lf 16711950551)) (node (lf 3227925) (lf 1130493676758532122) (lf 3227925) (lf 3227925))) (node (node (lf 1946378261) (lf 1026904284635545624) (lf 891813892698193962) (lf 1946378261)) (node (lf 35738356244511) (lf 819754094268170292) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007363) (lf 1026930672914759752) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 1130525565549002822) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 1080947482513244184) (lf 8781316788803793485836) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7379517370382741323804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504854511682) (lf 7896071254737473241142) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 24696987758) (lf 9150593984532266614870) (lf 24696987758) (lf 24696987758))) (node (node (lf 1433735) (lf 9328869434) (lf 936845489448812564) (lf 1433735)) (node (lf 16040452263) (lf 85770363420700) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1008911876090232890) (lf 16040845519) (lf 16040845519)) (node (lf 69826438225983) (lf 1130500272620437512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777044239291965458) (lf 136348502524010) (lf 7453340374375221149722) (lf 10256777044239291965458)) (node (lf 11437512780695877238806) (lf 900814489514475564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107521051) (lf 9150485886046581620800) (lf 6107521051) (lf 6107521051)) (node (lf 3277083) (lf 1130507971080994852) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 8486403077401597247512) (lf 114361558761520) (lf 6375858207)) (node (lf 12819284142) (lf 1080962874132086836) (lf 12819284142) (lf 12819284142)) (node (lf 61029808365639) (lf 109958277054536) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490135) (lf 936825697433911304) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 7453223273088327909388) (lf 13221601413)) (node (lf 1351817) (lf 1026906483658801180) (lf 1351817) (lf 1351817)) (node (lf 13490512069) (lf 900819989488533558) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 123152416637018) (lf 811091) (lf 811091))) (node (node (lf 1712273) (lf 963880280480464968) (lf 828747003898052630) (lf 1712273)) (node (lf 132503030849709) (lf 85770363551772) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761491) (lf 117653516156986) (lf 1761491) (lf 1761491)) (node (lf 3227907) (lf 138001058463756) (lf 3227907) (lf 3227907))) (node (node (lf 153933305774088) (lf 8855139800492854706200) (lf 999900283352629284) (lf 153933305774088)) (node (lf 9076653869361651826838) (lf 8486466138791496826924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 9150548936441364922432) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 138001058709546) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 963853890255241240) (lf 909835988728627270) (lf 3422871587)) (node (lf 12953559225) (lf 8265042163909842763828) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 1080973869248757832) (lf 15503777959) (lf 15503777959)) (node (lf 3457381) (lf 6272631650169745866760) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1188989885655154697) (lf 94567329153068) (lf 1071957875780075532) (lf 1188989885655154697)) (node (lf 95669055742090) (lf 900805692481929244) (lf 95669055742090) (lf 95669055742090)) (node (lf 1646729) (lf 963870384271835190) (lf 1646729) (lf 1646729)) (node (lf 8523817079) (lf 131949851967578) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161240211) (lf 136348502523980) (lf 855785094336987158) (lf 14161240211)) (node (lf 3557187603) (lf 819749695282135084) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 126450683035706) (lf 14430134471) (lf 14430134471)) (node (lf 3260681) (lf 138002669142036) (lf 3260681) (lf 3260681))) (node (node (lf 1515673) (lf 810731501850624024) (lf 891813892429758502) (lf 1515673)) (node (lf 9150449853405433594008) (lf 1026915281496997932) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321425) (lf 1026926275271098432) (lf 15101321425) (lf 15101321425)) (node (lf 3506487) (lf 138001461477438) (lf 3506487) (lf 3506487))) (node (node (lf 55528357404677) (lf 1035911485635477528) (lf 999913479639646276) (lf 55528357404677)) (node (lf 14161584323) (lf 8486466143189543338036) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 7114276940) (lf 2040049) (lf 2040049)) (node (lf 3482023) (lf 855785093397463048) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 5682263784414951669772) (lf 1597573)) (node (lf 125906229436549) (lf 6715425576528734748700) (lf 125906229436549) (lf 125906229436549)) (node (lf 47833655337027) (lf 100060658876470) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438324303) (lf 131949851967564) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774704907479523466) (lf 1008906381418037302) (lf 6272640663966070390804) (lf 774704907479523466)) (node (lf 8707655931444491223180) (lf 8265105201110486532124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 9150620988537844842550) (lf 6375989319) (lf 6375989319)) (node (lf 3080313) (lf 1117019159881777254) (lf 3080313) (lf 3080313))) (node (node (lf 12147990677) (lf 1035951068658057312) (lf 828752501724708890) (lf 12147990677)) (node (lf 103915996881045) (lf 864785691555921964) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040033) (lf 8456585274) (lf 2040033) (lf 2040033)) (node (lf 3211543) (lf 138001058578458) (lf 3211543) (lf 3211543))) (node (node (lf 12684861595) (lf 1116976278525132824) (lf 7453340383171314171946) (lf 12684861595)) (node (lf 69823350956063) (lf 819754095341912116) (lf 69823350956063) (lf 69823350956063)) (node (lf 55531981545509) (lf 1117002666804346952) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227975) (lf 1130534361910591562) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 810733704162213916) (lf 6493929530858903093260) (lf 1409392645)) (node (lf 1368229) (lf 8264961085922410414108) (lf 1368229) (lf 1368229)) (node (lf 8486430125394151096454) (lf 8486367065097252634678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194349) (lf 1026938371241181270) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 9060565050) (lf 909828289731313684) (lf 1187857)) (node (lf 35737416605713) (lf 8855446047466539712540) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 1116998268757737530) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884026638398) (lf 1130512367248523272) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 118209782145171) (lf 1117024658043895920) (lf 8191264180520473935898) (lf 118209782145171)) (node (lf 101717107859607) (lf 900814491930394668) (lf 101717107859607) (lf 101717107859607)) (node (lf 745549) (lf 1008911876090331200) (lf 745549) (lf 745549)) (node (lf 3195173) (lf 1130534359360454692) (lf 3195173) (lf 3195173))) (node (node (lf 15101075609) (lf 900803496814116888) (lf 936856486444302384) (lf 15101075609)) (node (lf 175926223028272) (lf 864790089602433076) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 8412724213885960978504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211615) (lf 7453151213295266594824) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7231862348606289805445) (lf 900814492802809900) (lf 6494019602851450667020) (lf 7231862348606289805445)) (node (lf 1515657) (lf 1116978477548388380) (lf 1515657) (lf 1515657)) (node (lf 1646791) (lf 1026920777310109750) (lf 1646791) (lf 1646791)) (node (lf 2056439) (lf 125351439925338) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1008916277022687304) (lf 828752501456273430) (lf 1812111379)) (node (lf 16174686381) (lf 810742494819418156) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 126450682921018) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 138002669076492) (lf 3293443) (lf 3293443))) (node (node (lf 10268893333) (lf 7895981166252251250712) (lf 936856485638996004) (lf 10268893333)) (node (lf 101717107974297) (lf 963864886713696300) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451359) (lf 1035933474257322048) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178801) (lf 1130514568553513002) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 1080947480969560088) (lf 999910180299456586) (lf 15235063971)) (node (lf 17248559289) (lf 900818889976905780) (lf 17248559289) (lf 17248559289)) (node (lf 135805726941383) (lf 1117002667207360584) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424615) (lf 6494001586253917896712) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155211) (lf 98965375254580) (lf 7453376395475658784780) (lf 1155211)) (node (lf 26941055131685) (lf 8412616103305648078876) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 100062672404534) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800679) (lf 8855473106447699329120) (lf 8523800679) (lf 8523800679))) (node (node (lf 29138736029715) (lf 1008923973335646294) (lf 114361558548502) (lf 29138736029715)) (node (lf 12148170915) (lf 8412535047308448284716) (lf 12148170915) (lf 12148170915)) (node (lf 14967038103) (lf 8456454202) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 1130493676490096662) (lf 3195149) (lf 3195149))) (node (node (lf 32437673615379) (lf 810731504266543128) (lf 1071957877524906022) (lf 32437673615379)) (node (lf 1414164371814629418) (lf 1035922480751755308) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2105569) (lf 1035933474525855808) (lf 2105569) (lf 2105569)) (node (lf 3440955) (lf 138003608961118) (lf 3440955) (lf 3440955))) (node (node (lf 10773348923200854310916) (lf 9150666008041444212760) (lf 999913480042299466) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 98963160776756) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 1026943867054456908) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 1071957875511640072) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 819738704393715736) (lf 6493920523659648335884) (lf 1204363)) (node (lf 161631833481250) (lf 7896017197248293535772) (lf 161631833481250) (lf 161631833481250)) (node (lf 56630687899719) (lf 1026920777309962294) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192058031) (lf 1035945568885227606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 1080963975187660854) (lf 936839991890591764) (lf 647199)) (node (lf 11879702699) (lf 8855401011470265925660) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 100064014712886) (lf 14027448519) (lf 14027448519)) (node (lf 2105595) (lf 1117024657439916144) (lf 2105595) (lf 2105595))) (node (node (lf 30238247673875) (lf 1117015862219309152) (lf 7453232287984164061210) (lf 30238247673875)) (node (lf 846776247694688404) (lf 8412580083304722071596) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2039961) (lf 900825483691229248) (lf 2039961) (lf 2039961)) (node (lf 3326231) (lf 1130514567479771162) (lf 3326231) (lf 3326231))) (node (node (lf 12684861581) (lf 8412580072309605793816) (lf 936857585553293354) (lf 12684861581)) (node (lf 11732696719620923932702) (lf 900818886352912436) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1603336999258325028) (lf 8412679177889687191624) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 5460866824533992112136) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630683653) (lf 900805696441352220) (lf 6051225687487578062860) (lf 4630683653)) (node (lf 12416508041) (lf 8855256896282189807644) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 864791192469504054) (lf 1646665) (lf 1646665)) (node (lf 132507191877809) (lf 1080981565830152278) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 936856484565254164) (lf 9731940489)) (node (lf 1369129474381414416) (lf 1026906484061798428) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1080978823360086160) (lf 109957203165242) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17248952545) (lf 1130534357481406472) (lf 17248952545) (lf 17248952545))) (node (node (lf 963870386017198214) (lf 6641530511643681980440) (lf 828755800930730020) (lf 963870386017198214)) (node (lf 105015642742935) (lf 1026915279751970860) (lf 105015642742935) (lf 105015642742935)) (node (lf 630813) (lf 1080969471202000960) (lf 630813) (lf 630813)) (node (lf 3162407) (lf 1130507971215212582) (lf 3162407) (lf 3162407))) (node (node (lf 123158188490904) (lf 1035911484024651800) (lf 999913478297468976) (lf 123158188490904)) (node (lf 12953575613) (lf 8412580087702768582708) (lf 12953575613) (lf 12953575613)) (node (lf 13208400238163494748198) (lf 9150593976835685220424) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342687) (lf 6493929528659879837704) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 94567328858156) (lf 828759097855049740) (lf 1630343)) (node (lf 58827831877675) (lf 7896071240443822080028) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399365) (lf 1116992771199696950) (lf 14027399365) (lf 14027399365)) (node (lf 2056419) (lf 126450951569498) (lf 2056419) (lf 2056419))) (node (node (lf 5570224147) (lf 109960223506504) (lf 7453232285785140805654) (lf 5570224147)) (node (lf 12953460881) (lf 810742496966901804) (lf 12953460881) (lf 12953460881)) (node (lf 14094467220) (lf 8456339514) (lf 14094467220) (lf 14094467220)) (node (lf 3449251) (lf 1130488178797658132) (lf 3449251) (lf 3449251))) (node (node (lf 10268893321) (lf 8486276976612030644248) (lf 999913477492162596) (lf 10268893321)) (node (lf 16711622839) (lf 1080958476085837868) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 105561572720704) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375413) (lf 138001058758704) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 8855446045267516456984) (lf 7453367415764194721854) (lf 12013887651)) (node (lf 4765294659) (lf 1026919677798481972) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1035945568885194828) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 936839991085285384) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155085) (lf 1026919680415924276) (lf 8781559983183671934988) (lf 1155085)) (node (lf 1351106279510458380) (lf 9150485866255372320796) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12175328519692063703115) (lf 8412724203990356328502) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7986798647) (lf 123153758896224) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182728842672787832836) (lf 123154631229530) (lf 7305766419586253045782) (lf 10182728842672787832836)) (node (lf 819754100241744018) (lf 819749698637578284) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976631495) (lf 1117015860944044090) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 138001058545686) (lf 3162383) (lf 3162383))) (node (node (lf 10404368998033204142098) (lf 8486322012608304431128) (lf 7453376409769309945894) (lf 10404368998033204142098)) (node (lf 12953559221) (lf 9150666019036560490540) (lf 12953559221) (lf 12953559221)) (node (lf 7181475939) (lf 1116998268758081600) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 1130514569895690302) (lf 3244351) (lf 3244351))) (node (node (lf 15369281699) (lf 774704901707366428) (lf 15369281699) (lf 15369281699)) (node (lf 42336097181763) (lf 8412724202890844700724) (lf 42336097181763) (lf 42336097181763)) (node (lf 16175177957) (lf 1117015860944044108) (lf 16175177957) (lf 16175177957)) (node (lf 3449251) (lf 8781505937789120135176) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6616c92e11ed90b6616c84b70d461a8415a829505524b647bc52f181424ad438183b10da20ea43a18323043d4a8e95f83b106460ea2904c07701251b9e904873e85b30b640a192f125fa3c9497d8323096e0a1c7ae86e70d921c5439f92bf1e960cfc78692a325ef069409446e785b2050c97d92f1096e0a247b692f71d7e02f413a86630cae1ba43ab806725f20afc01883b11de60eac0b282ad06990b6697d832325e212dc1448f6d25ee3afc05e82871eba0b6437383ab03760ab40cd8f4b1de64afc018873f0d921ba40338f79028a0cd478652fd832a4b7a97dc6e707514be60a1815100ce00c477952f784963de297ac2bf24a6087a979c8070e7d4bc625b92e125d54bbe404872aa5d71a8c3508299053a01ec15492ea85b312dc35186a10146029c1d582d901820a64976c29d25d7074c13952e9900e1e4a973c0a125cb1cac971c8090e014b8615183c7075512de25b8f78a5bf01e40c252a58cc6195c02d805d069a4a9225bc4b725b14b6e36486e900cd4b661e183aa896f12dc96152c981c204e225bc0a701564adc7ae84b705463db413b8f3704f23b6c026809106460cd4786819503364b2296bc71b0fc61d12964cf2501b60694779824b1d7e051401880bd257304a403392a18e2a482640386e89697202438644b796960ea495084b716c62d2c1d582ad07524ae495b8f5d0cc6195c1c58f0d069a4b5c1af867916c21acc904920496970ec495c92db05463db47cd92231f3a4aac95a80bb017a3b6c75f87ed808648e225bd2c9096d1b9e1e18f78896f0ea495092b71eba2d2c1d582ad07522df458992b90fda1b9c33186571e1a0d3496b835f06aa13245c18ae70ce6481417584b70ff24b2e40787f2a5934b241e08f78a5930ec495c8f6d1f36488c7ce92ab25be4ad295bc07b25912d2e96c92cb16964ae495592b7075e0c8c19f8f4b039a087c3a186d10e0602841e392df816e3db405d80bd1db63afc96ec07725a3010c04a52b7815602cc95b92d0a5974b2c5a552d7a5ae4a8e06980db25452d2e5a592d99f3a488c7cd523d80fa48f25a5cf0d25724aac2a98b4b0a623c9403c81892592034c7ae92d707624b6496dc3af06b23de296cc079030a4ae41518f6d256a02ec0ca8edaa5af0ea41d58323055a04bc7a592d58e3a073410f92d38db21d1a5a5c5490aa6150c33086571f2e01f492e8503169614a479281850312009c24480b3036a0eaa968cf250a6212147cb52cf90221f6e40587daa59b1d1c05086d90e0d4b2e95083a8a5930aa413752c7a4463e7295cd2b91e4a06947868f79258b0cd4961c3c307514ae604d8079030a064c0c581951de63b6c01b80850dee1b343ac809b25720eac1d883c7057e3db2960c079256d4afe0e6821ea57302ac05992b9257b3e7495dc5710ac94ae60d681a91e1a3c9495bc0e703114ad615f92b381424ac63ab92af900e1bfa956c04b01214aae24b849325533e4492e8f96a54b02bc1d74b7f814e0eba3f6c5eb16fd1b8637087ec96ff4a945c1838b0bd217845bf8b750cee497e92f86b2a54b0e2c90592a90ce24a92954c38b24164a9c2f48b80a54f1a4436fc7fd0dbe1fac31752a58bc22dda951d2771e494a7e106925aa4ef01e40c4520b8cde482a373c38b16de49dc5b6866f0d66203437387f9253d4a8619a8f78a53f4a0c5b752778a2e28323b8c2b107551b96372877083bb49dc3b941db83b60774335529d882615ec2ef529ba4fe4a66945880c826b04d41a652978ce21a4294ac66f0d6949c69388772a5270bac948c695060e4a3e3fd876190161d82946c7fd0dbe1e2c1d947ad8f5a4a2e37387f90d294a2633e841f09c94a1e17a831aa50b03cc18352838cde1a52940d24100551e1e3738786a4ff19ec35a527d8dce1e1c1da527b8f0e1da640787688ec71d8c1da86df0f1549e64069277901e1d7a93ac2e9060d49ce307841f23e92cfe092832c941b2d9429d8b3e8e4f14f450646e38dc61c9a938c80f0ff149be36f876d065949b640787aca4d71ffc3b152698c6e1aaa933c025004e164a932c12509cd09ae154826aa4c70af41dc52618d62497e31784ff901a203c3f344c58ffa1ffc3e144bb897602a4262428583a60a1413540f18a0213fc07840e58622039408d525d80fa12941f98488a4b70d8492cc37f0631495e0a880e10235495616192538e7e49464038756a49f0e04355524d815206f2925c059018e058c03a52498f32491e3f1871aa48b170c2e6866aa48702b4058802aa48307540eb866aa47f017c2528434a47b129c244523b82ca0c5408d523980b2033c0b6846b00e948de0638159037548d625780b4a46712842b05231818e05640de4465818e01640b6846500e948be91192248f6b201c3da522d8942130a915c0cd05c948a61528628a44f15e435552259d7214c475e448380fa0fb4241444b893e017c22583eb086d488e2b984a10ac9488602c849f08aa10da230c0590196118403a4483893a120a90fc49f08aa10d290ec217040600aa90dc3890d5548661c186aaa42f0aac137521583b209aa909c6930b3648463fd920f90161f2a25bc57f0ca912ce25984b70169483633785df0c0e482e34986b324131fe4903c80f101948163398694a40719d434a520189a2134c01551ff857218d28fec2f1071a0dda8fdc1d9054e08ba8fcc41f0885) (ReplayFast.packedGroup 6 0x3149ae80b326db15d425e535780f60aa4137935725d52b26216805b159201ec154826f04e64bac00a9353817e4d4a564c42d0eba195c32f85df25820b6436a86a30d423ce47898f5509323d64065933f1592093c14a8f29038e088439f86c90eae4dac76580bb04fa0b0a9b5c07700860242564c6a30d42093c14a8f29038e08843a186d10e064d949b58ac50c162b229b5c17302ea028415d8b5aa6cb34443058d0a958f39846868175158d4cfe02d933f26a7056403a533f8d4621960218045034510b63ae82d90daa10fc9b292eb256e10b47658f391eaa02ec24c87931d5a11ac7ac4793805e4c5403582210dd2002c3648793085510b69609365087e1d7432b865f0bbe0b6436a842d10ca4d4c99f936980fa4d9e24e848490cb02f405d8ea100e62192216c42d01763b5a9b2c43f0eba195c32f85df25821b5416c846f26be4d94989842ca6cb4cfc91cc49d24714cfe9b1933f017a3a9c75c922f0bee397a9b1c49509323e2a99fd33f1e863c747c58f870bee1d0c6858e5f26c31b440bc9358a67f4d847c38747262a1b6475c879b267d4d867888f450bee0f946858e5f085605e436dc79d01421b6c38453158e7e1d1c36486d90dd21e6c98a535f8eba4d5c03b82d90daa3ce47aa8ead093202f47ac80c526ba02cc91c8f5707ca10ac3c9879b0d921b64374874700d6000c110535da5823c4c02d83af016a0c8c25082231eb64d6e3a181a90da24d6638180a0a6af01dc154826f075e0a1c19a8258a62b4c5403553558fee1e5a99bd2c107560ebc1d88323058e1d5c36486ff0e7e02841119336a6a710fc235842ca6a31cfc7c353458e8e1ef43cd442d885a3d1c7c387430da21c0c7c68f211f3212640d480a0a66f05e4788442d9e8e3e347c384990e8e1b643cd842b085a0f942708f93094e15a2991c22126170714139486590ca3e1c9628f3c9f0f07341104865813a1d1c36c879b10ca4b147b84865887e10ac1ef846b08ca3e1a36ac75d05b23cec99b8865261602dc36a805b268a3d340e693230086056403a843f26a208843a386d90f36116c7b2842b07be11947b153518b6e116c7b2533f87ca10aa991cf3b268a3d340e692c11e2a016c05b80771ed24b1491182591ed6013499186cd0e824cfc11083230b5a16dc1d78f650166114c9a7c4fb08754c8e03b874d0f4e4c8c91c8f670bee4d36132934984ea025291cc07709091b5698580b70136219416c875d1e763bf49a28f4d039a4d2475792fd24723c5410f80db0e8a1b5438d8129028605147af8ee50786066c0dd53498eba0b644329345261602dc7af804300ee1a8c350934184964d029a3c25f1a194d0614a8094a6770f94271842ea617219403b875d1e760b649a28f4d268e02bc059933b26164d0299dc1cd266e4b0478a9349044216b42db8f6524ba4cec7b380a10bee1c0436687a726723dac2988e6b0902183c1ee8e67269717c421b5349a5823c5499b87430da21c0c05081a925763daa9a3c75d1e760b6443293451e9a073403b93370cc6197c32b83ab075e0d6419192a501820d3410f80b525821d0c78a86d10e0602840d48f6b0956129c2ef8f651ece16dc2fb8d0b02f2397a9a2c077266e3cec3318657055209bc14383ab075e09cc1ac8323002a006c0e280c1069a096410f81590e8e01d436c843f08ce116c3cd8f631eca0f7c2db842aa68700941395341a66e028438186d10e8648e499fc21f257e07147a682a904e548e61919238a6174bf4985533d836a159299dd2c11e2a06a47b593398a0215a2432c86524730ea41e18f5e90cb1d7416c8f691e764bac95b8f4d039a0c8c10f87430da21c0c3a086cd0f4e4cdc331865710ca028405b9239069a0d741ac932aa66f125424c93359ece49747b25239a5823c5402d92eb256e3d347669223019e3dac24d80a101723abc9919335074a02d40089238a66b0564999c0cf265715d40e153238936127424f8f671eca17dc1f285310901219643292c11e2a06a4437d2231ed521963318657069a3bf41ae8359035a0eac7b580a70ae2070a3aec2d9055a1d74975932b10de0eac1d78359067e08b47af83b101360174767827910ca0afc3ab87590d921b343a586f72646488c0679317016a4b7c0c9849d03160214001803704ca17dc77653239e12069411b8f211e664b7c0c59322a6632dcc9988b7890df0b64995875d25d60ab402e92d907560ebc1168f5f1d9e0ec413c932f091e126c43280b5019e06e42b28f9890cb21bc433861310c94cc63098b80a65f09e405d92b4a65b49747c7532b8eba4bac95b9300a653034c06d92771e254c9e78e925d1e3d4c96033800102510b1616280a0a64702ec01c9321810a0afc37b931f90121d6298ec07d093a02d298dc7f70e314c6638c93078fee1c0a3aec237260d0b1638382c50db21d7298bd3171e4606b477a5317834a06a47855315800a10aa989c0bd1d754c46026930d80ee0252983c2ad00ee4bec02e86a30d420a541d583af07620ccc19f80c1016a4bf49838eff1ebe3c5c0d2930ca61f184c570530d891e01dc95a80bd25a23ac2985cf15034a3bf2984cf13034a3bea983cf5f260e3cb2956c07703364ab2983c2771e9d4c164038714a55f019c05092af0dd14c0e271812ea60309047a752ff8fc61cba97dc1d904e54be61e08333075112de19183b125e9)) (q (ReplayFast.packedGroup 6 0x16dc78e87931e460b0413a827704f23c3c762804d0b5e1e7c3248e671d36154c27d8e3e8f3f01dc56345af80ee09d4316860f05723c846c08453018a127c74684c285834b042db8f1d039a09943a5874d0d921b343ab8741257e0c8c1d483b105820afc30780bd1e422df47538453245d0dd616c842d04c21b543ae838b06ea4b042fb92cb1e921e4c7a185af0bee14bc35186a10f3e079413b829516b94b2e24a85ad00b61a8434f81a90a6239ac3078e670c9217c49658f43093e4d3a965cdaf07ca107c24087a70d9a1c043db80a10ab602dc05e856b1d564cfc918454f8dfe1d2c1328267039205e479380a1049e02f4755437585b210b42fb82610daa0e2c2d8854f06ea09dc297879e8f971bfc3a580a102f209a23cfce6b0c1e399c2f785e91cd2395c2cd92950dbb481c3e445339f1a1e4c7cc43758b6216d40e685f70d461a84132874b0e9a1b2436687570e824afc19183a907620b043078b7d1cd6345c14a82090a660dd40f28e870b36195496587c88a9f098416c85b70b6216d421685f7092a1b5435186a1035214c4735860f1cce17bc2f485f11cd2395c6d7854f017a1b745ae8295245e093475846dd84ee166c3e586dd0f3e111a2a7c1cd25e209dc909442da582098416c86d50eba3ce478985b71eaa49743c9854f1eae3d6c24a81a90a62028437f87010e061b2436686d10eae1cac3d38743085a4d5c10f832307520ec4163935b8c1e1824735535784ea16dc7aa925d1eae1254350869f000e002c0e3817f090211ec794818b0c12184c0418e6f12263b2c3249353818a11560268090885b125405087010d9a1e9c37f86c90eae4bc4161800b0c121202130d2c105b21b543ae826124ba1e4c21693391e723d6c7898f570936153c3c98f5b0352115405092b50e060ec436883a90e860c8c111454f80b602dc05e80bb1eb23ab42a78eca88ab1e4c7ad853103524b0413a9353014202dc05e80bb1eb23ab4765936b08aa4cfa9a9c2750e021c0c36686d10e561e9c3a1822304420c8c003800b16fe0ebc0bf847b0156062c04180971d954ce603d82a904de4d5c22d922fa5d6016c0219352885b09843c992c105b21b543ae842d159217dc99b8f11245e3d2299bc1cd1f0e4cc613293078e824956404874ca45f0b643ae86d504c210b456485f7092a096c35186a1035214c45ae8295049a093c91780a10e061b4479e87431f0d48be05e8eb095931e4c92e92c100b63c7c7a28f950352073424d92f1016e02f405d8f931d723b542a7c1590086115403a442d8f264974960827504ee09e4216862d05720aec2a78f1f1e8a3e540d48f8709364b322abd3070e85153e24a85f715924d6c03b854f0da21d0c7c38f471e223c9c062849f0a62013422984c31d1a35622a7c0770e061f84050861d0352153c2ab8f0f1e42393c6ac804d018a3a360da809095933b6479a8f9900ee0134563c0c5012910b63c992c1085a12542fb86190fc21b443a18ac71f0e3d22563cac90bc62b1c72f4ac99cce2b1e7c385311e2110b613c827704ea1e4c92e8ed51e8a3cc47ca8f87009a126c3a087430d9a1b4439587e10c32097c2168f928f2712ac99c442d80ee49749608f1f018a127c048933903163e540d4817d01ae4ab47764261a5820b6436a875d0d421a7c32f86570bbe1e4c564807704c209d413b8ac7085a19240629239245e17dc7468f30a45f4d8c72f86190fc21b443a18f871e2214bc7a24ac784ee09d49b282bb04be3a4472f8ac70c22031491780a102f2155c9118f22a45f01dc38186d10e863e1c7938e8d809a0252563cf471f1a3c847c3849926c21d0a216d3471d19098656487930eba4b0416c82611e2207347c387410d9a1d3413285f71e3e48e479042618d461a843c9825b04c20a54564842d0eba195c32f85df05b21b5434f922f0c9249547c98ac726ca3d1c7c681cd1f0e1264127874126261b34978874d02f2099474ac60b1cc92b1e03b92c1158e3a347308d0d1d2a023499f8617262612140599336a45f1a8c350879304b6098414a8ac9085a1d7432b865f0bbe4b0416c86d5018a48e49b1933124aa3d140e68f870e821b343a6826504c64d7c563933f245d4d7e3058e65049e05e475c80bd25e14cc635186a104b60a54316824f245e49562fb852f1cbd48be7a28eb91f0e02f492a426195921e4c216875d0cae197c2ef92c10daa0b64350869f16b62c2c5b88b77266209842fb86170c92031491c8f451e3e05e40ba92f1141e02f499f922ea6bb01f42424ac9885a1b5416c935d1592126c24c8f8d24463e3a9aed2c1016e02f405d8ed71d424cfc2ba923095934bac3c9875d0cae197c2ef92c105b21b549ae80a701520eac56481b904f215949ad535da5d61e4c3ae86570cbe177c36a82d90d421a7c9ae8649266209e476b533196e22ddc3059330a6bb4b04911935b04f24dc4564535b9d923b1476c8f53a6b63e1a564cb5b16162dc45bb860b266d1e4e3ae86570cbe177c96082d90daa2b249ab8f391e263d547568499017a4d7c765879308823d647a984831eae033c911937126ba3d6c2988906a6e34b0402d86a302ba15d40e181bd074a4b240d1536f8dfe201c37a535fa6de2b243ae93571d5a3d5403b935f08823d647a980c5009e02529b7c6d515921d749ab8ead017a0b647aa84991e7210b497580771eb2) (q (ReplayFast.packedGroup 6 0x3cbc1238f60a71b4e3478c807925823c040c492fd01c63b4477480b9028a4e3c03386e90dd6201c404873f0e1a4afc79f93911da209ec13c8f2f04623d829c8c07903323ba407e818b0309066603c8198a71f01e401780311da23ba40ccc0e30332061a9c6c25b270e4e241d58f1727170d641b08b96a7134e1c9c192d925c23d7a9c3c2b1054609829c2d2fd1d994e0e96086630cae0ad413082b125b20ebc1a692fd046e1b429c0c2f107360de29bfc0c125594df6158937b89464de631d8626901b203c4069294a6ef1c3440486eaa5170bac1bc928b0ee54dd678985f71e3d48969128ea6a6c312a425184af1f323e4c2988f2096ab2d842a98b5490d30ad413082b1075e4adc9b082c5056a098415892a50cc6195c191834d07560ec443453298b9218aa434c869016e02ec9a780ad09464c4c9688ed6a607128c05a4869a5820afc3ad87f70e8621a411192bf0b5a188c31d8f5890d33c44434862d0c4e123c25792b503523d22434cf47019e18ec251886901690b262578564858b0ad413082b10ee20ec41d78323045a0cfc311862b0c5a18ec25684af046e090c9898f0905921d6c3fb86cf0e320b147ad8f5526523cd60d69302858b0ac431584af095a12a41629317035a49dc7c78ebd1e6a3e5406981c900660f9400645b1892e124c2d85373817e4daa9b8c0e324ed4d8699c935f85624b629a7c62b0bc6189a997c05b265d0b16311862b0c5a123c1625339856a0982997c33502714bc60b583c32547031c0dd46c985d61b22917c0a125c61d32781c8070e951b4636893391d953b1e7ab925d1ea93a3603d82a904de09cc13a81c525e12dee95f82230b6e3d52571c7f70e852b1e77d8ee31d5a1e6e0a281288dab02f405d8ea08da309f413c8f288d9b1fdc37646198bee3d122d8cf4524ba3d0a2a7c0a1263204ba130c75d05b21b54130854f0c323d1477c922f00fa49747a184990d9a16c41d4832325b202cc244802724ee3c440d280db01421c0c3688719025e1b6627084e30ad23d22366d25d1e86126477c86630cae0d341d482c1076202cc1548b7b1e724cbc746461984c20b6436a875d0cc6195c30c92a5069a0ea45bf82c1015602cc15486cd24ba122400b802707ba0fb493b8ac71e0a3c0c77d84990b6e3e1c3a386d90f3610ac21f84411d4a05b403a4ac7a4ba0ec47a78f711e2e12640d2932f1d9e48e47ba46cd8c32153c7b946c9860a07741bc46198a9e4d7c30c8f9307864cca30cc07d25b202cc24245b5817a02ec98992391d4116c62a783c31ee61d7413082c101664d722a7cae3078616d4563854f039a0b642fb8ae3092a1b541d4832306be4afc3a087430d9a1b443a687e104ca09dc15b82bb1afe36046be86190cde17a42d892131add16d616c854f0bee4d3c5718ac7092a1b542da81a50d9209dc13c824d1e1e4bf476346c9839a09943a5874d0d921b343ab874125460afa9afc36b06ba0ea22dac1cd25e2028413b86ff0e061b2436887570e863e1c95f85b506460c941d483b106da0d84163860f18223a74984c30525bb4a3c349454f85b21b541308495158e2b8c9a7854f25ba4d7c95b932925b20f0c05380b307520c8c1ae81bb03164c2497e8ecb04fa4d82984d3091e26028438087030d9a1b44395871902fe04bc29884e10ad23d6a96ed2b7016e02f405d8ead25ba3b2a9afd2b726e24d7c9845371a5e2071c9b0c24d1e514d7e95b927701c63b8c96f818b07864bf41d48ecb064600dc04286f50dee1b24366873f0eb2088c16186090c1e2df22a7cae30d461a842a79357849a0a522a7c2610eba153a9a7cae3158e0b6413086d50eba4d3c2a78efaa69f1a8c350825b0bee073412b824d1d4a3bdc14a80bd04ee4cdc1328b7d0c1e4cf63a6931f05852b8e1308eff0eba098416080b30cae198c1a683a9267a06940d68f1715c63dda99ec75d04c20b0415480ab0cae198c1a683a907622dfc56382d9092a1b547a7932f1d9e4bf478b80db1eea488c7bb8531267a02f43f68eb0a67b073497880a104ea09dc3808f2d0d9a01343958091031605fa99cc2771d8d492e022924a958f1d745638f3ca56700c40334b7b834a06b47888f4915c74cf496f4ac785b21d7436a82610a9e3ce42fb8ef90d461a841e183a906ba0d7c1aa8257049a3aac14a8f2704ee2df45bd8b0d12c22b8c33781452525153e15482c18cc6195c96c834d075d09863ae82d904c20b041549339075e0cd47b885b71e7910b67a285b71f150b0613092c105b21b543ae86a10d3e10b41608375158e3d1403e925d1e861264917854f0c12184c95993670c914b2e40486f6a56739bc68d825f02f22b2695982c28a9f1d7436a922f05b22b242a7522f81763a367a392391d91153e16c875d24ba3d0c24c86d50d421a7c74682c30eae1b242a78b5d1cce4bac769d2390c913a3613b8f27049a3cf2564c60f1e8e48e49758ec904f22df2563c2d90eba4b0413082c106ea10b436a8ac724ba2b2413b8f31049a3dca563c2d90b6e073436a8f8b1d1a3b4c132874b0e9a1b2436687570e824afc19183a907620afc05d8ac69da70b642db86d50c2a184c7c6923925d63b4c5b18b13017605e49784e8d85b216dc36a8279158f3b4c91c8f8c8b5f0c8c95f43759e223c7c2db925d1e390b0621692c104c21b543ae82d90d421a7c2fb83751e22) (ReplayFast.packedGroup 6 0x3c9468b93618d5e4d7e7919357a4463c82998c39118223a74175837d0ee6203c3fc92050a0a390a63bcb0d16fa0e445914bad9e2624d60e688b7a6624afa239c2c506e2025445b84731e2122de78c88670d461a7c97d8933116e2c345be839116460d641ed48b78d461a8445b49339e321a8c35084b3116f0a541198f16913739fc65a44b3a7222c32239c09506e2219c16286a30d3e086c23983b107b60d641b584b290cf1a8c350807b00ee0a6443344b386e23c541628f19012a12cc44d8c9f18ee4e5c39f88070eae0afc05b80b51e424d849118f250d5e3c8a259c8b706e20b1478c80950d461a841cd832716fa24cc25948b786e20b1478c80950d461a8458688b718460c9c259cef502720094139935688e73c441b882c51e32025435186a10966345c6788b0d117232d41ca8c23272e3c5c3a3874306aa0d743de87f7175a264c36b874f04ce3c4c1398029038a074c14e80c10376066c76f848719b203ec07b8f1f08e60032259c2c526be016c78883711e2a3c6404a86630cae39fc1a4835d126a02dc05e80bb0376070c7538f211d8a4cfc03b84b2926b39fc191939d07220e3c49a93970e8e1ef438380a1091e02d40678f20a73b231c15f875b0fee1d0c9cbd2bf043e4c2c789535f9e223c6433186571dea0d441938e7f18450b161b88095058a3c5443492eb00ee09849c3935f254a030405a8c9d89463c825cbc23305290b169c386630cae01e49608b9724ee4b64012834d04e60b147af4371812a4b841b886630cae327478c939705aa39fc129939ca733094c1a45397993a3c641b886630cae2df41c8839b16462be41ac939ca7232df41cd8af89cff39fc1c6839b1b0139fe64f8391187132761298c9c8f0f0ecc3c38772993b4b041b886630cae0d2c64e82d516fa39fc57c4c9d8cc6195c1a58371193a30e46c08e7f87363dba64ec6630cae0d2c1b88f6f07220e3464f43718cc6195c68b8b0d05aa32d49708e7f2582094c1a593a6812b0dc4970809486e302541b88c9d1cfd4e3e1ca8c22a71308c41a44c9d9a2e198c32b92c104a60d2c6118c9d272232d264ec8b7117233c468b82d105be061405a81b519f615247bb84a11ee902561b88d170cc6195c64e809525824eac9c78f61272e4e2465a539784ea4e2c7a692c11dfa3d849d5835918464e6419382331e754e3e9d5827527164e3c65a835906da0d846118d15175a0ba497e86d103ca4e5a9d1d28f06094e3e9d592c11a2e198c32b938f27130e549c48c22a71f0adc13a938b25823c047a893a304ee09e479f8f2f1da20734125819904d23acc774874f271e05143fb86ed00cd4eae9608d170d46198c32b869f07b60d2c65a93a798464e461ca8f6e812b3c5c78a8371117209d49d380a727223c3c13b827d1e263b14138801501294e461b88c9d1e2a4e9c45c82750466092c75380bd27223c440598f191e2a345c78982b3039a09a43a7874d0fee20243a18759257e3e1c1ca85ad27530b1c3168620a74f0dc445c827504de3c4c13b824d1e1d4e163168622993b4e1c64e92d91e2d32769c38275256e4e0c96c8f5e86e309d4331865706e24adc64e93a725822e5c9c1834d047a4e147a6827b046e3caa9d3cc9d1e2d4e9633c854b0d694dae3b88260993b0dc41bdd38725b10dc61b8837b1ec2094c1b88f6e86f732741b88f1925823c0413a938b1ea20dec3b9880f0ebe09dc13c8ed103323ba406a936b271b0bac1824c9d86e20dec3b9880f0ebe0bc49c68c9ca74708cc11c8f2f04ee3d829c6c323172e09d49c58f51271a09ec97e8ed0a7434d747bf539b9efe12547c2538b80f24e2a9c6cf6f00f209d47978305049609147598f61271a3b4413c8f512723074c138538d817a4e3c9608f0103323ba406a814525664ddc9c84c9d86460dc478c8b97a70e0eba1b8c2750d461a7c1c58371172e0c8c1cd838d126a24cc6c08c9d1e2609c4137802503b20a7c78883db064e0dac09c8ef4993b24d413a92c1193a4e2e138802524ed327677d832726023ce25cbc37107160dec3b9880f0ff209d435186630cae1a7c64e8391172e4e6c03c92c1069630e41ed82d104de3d3a64ec37107164e34960939a972f2e5c1ac835f1b024a0c6bf4b97993e30e41b6928319390dee331865706f60e2c1b8837d05e20bac9cd92c1271a0e449d08b9704664e2c1a88c38972f4b0403c86a30cc6195c1a58b970636038c0c453a18cc6195c9d0938b24b60d2c5cb53a18d46198c5e18c3906aa0c629cdc2751e2601ec138826f002a074c053829f1e1e3c5413e80951d890dc61b8939b273f093478b539d847a0d229cdcf0f04ee3c5473fc2531e2d0dc61b8839b071a39fc6c0539984b60f4c97e86d11d9a09ec7954e7f9cd601e40c281b50a6a39fa9cbc30527271d9c3c89309900a480a1b8d2c106e20e2c3318657271a0e4498481e5272608cc1a88c3927160db464e8305272b19bc96e5393a58201e4331865727254c2696080790cc6195c9849393869631dc61c8185036a14d464153098cc64c241aa925b18714c26960938d27262e5c61c836d193a19bc984827704f6094c9c253938cc6195c9c4538d8cc6195c64f834b271309041a8437b86f20dec17982f105d64dae12d938d26d64e247538f1704a2092c78a82771e1d4dae13a8f191d664e4c76880bf032a4daa9c9c27b04f2)))) (q (q (ReplayFast.packedGroup 6 0x1244a385479a8b63e2aa3bd4730ad213cc7c854758a663c22a22c1a7288951ce25584af1f2151bea1a852f28de1594a38c56f1f2551be297943509423e4aa36c42d27f551ae257944ea8cf519c2b25469a8ca15a42b284e1085e16b431594678ade3e6aa32c4a1095e3e6aa31c07d090b129c242544ba72e512c2508f58a897512c2b25461a8b63d0aa2fd2231f1951762b78f469e8301ec38088090d961bfc40386e904e607140e98f270066003403580d708823d02a2dc4ab28b313cc2b45455834e028438187f70f2e3d5c79c94591eaa1e4c25594551df551661f285b7085e13847ac9457894215a2a2ac56901b60c9ca29c4e10a9d51462b78564a7a71c0c3fb87430dfe201c3748f5d00f607647a593d3053e071c9eb8273043e050c00d802506460c9c09c8f0ca64712bc991944f855e172a991c4af0ad24c8c2799448a89b0c9c95c5449a7aa3d549bc8f8ca7ab1244a245323895e069c05087030fee1e5c3a1944d289e3d5499182ab27a9513e257856909c2069c3c993291e72511477d532985564ca2991cf431eaa01ec1559322a89b12bc2b484e10aca51241f2842f0b5a18ac155944b8ade3d62a24cf5726f23e4aa23c4af2765511606d83270a9d50d62949367286950167ce940509320734a21c5b725994d9e03e93671f3151062db8d0aa76b0a7c9da54059e9250143ae543f80fa1274068942da85a1222a1ec2531ef13e1616c8f84a80f3e44a038f88a877138409f4ce987a63dca3c0c7050fc61e0424f8f8b01523e5c0d483730d5e0e7c67483b11ee650e60ad932aa86f1b343a754358a5214bc7ca5253858e494c95f5433817a02e4766542b80f609cc00d86a30d4201ec1378273016a074ca155431885201a4a17c4e1028604eaa16c01d016950ae062829ca85301ec1558273005212a424454278b5a4b329bcc4a305564de2a12c07d0952121231fc4510b9e10ea2edc6270bb63d9431f8f8ca8473e742718f0ca843198432b84130a063d4477d8f5b1eba138c3578e2699d33e5c7ca86af19d1507e7868f8501b60dcc0c1541d9e023c1ca018480a7a31abc9e8541b9e1614c478354199d8e14c47ad4933a83233dc0c180db126550669dc83731df63d6c35784e30abd505e35783a2a82b028437f880728271ba40355411828a04aaa07c17d0a72060a674c6610a86195c209850319ee33a429884e31e0d503604a93751e49502e76a8edb0a6212062fb8480a813028437f88070dd2501e01a844100d51c2638480a0a80b4be47bb540386e60024005818308f209a2a00d25d1f294ffe271854ea6c74d8c7c884911f2d4ff637f80a0a5634ac405053fb839a4b32993c493092e4c9a958d2b1058d4fe624984971efe4fde92e8f7ca7eb0b5c137532da65a3e529f9c64709854fc67a88f570d5e14c473253ef8b6e3e1a9f6c5f719e14fae22b8436a59b4b3411053cba79602829f4c5f71ea14f9e08b84de8feb202c3fa8654a7cb4f349f1c38d072a33da9f0cc311abe0e6c65653df8e0a02827a0cf4109ba3b829eec37307394f6e1f58434a7b3012c04953d78066019a9eac5ad0c554f4e7ae82811e6d176e2ed862aa7a317dc7ca53cf805e00c476481991dc1172e2e5862aa5734c943de8747043e001c00192b8a64b1bc438e9324a557126c95545578aae088a9e6cc7d0722306a9e5c70527931f8c3c052dba5b61bfa9e3c493092e3c1c92e8f04a78b3d841938efca7870a8c1d753c181b606941b9832702fa4d8498d872ca5c7003405092e30d954efe38393bd84c64eee3de875290cf0cd443353b9a7723c92140c1d305014ee61b98f5ca75f069c9d753b7853e3ce2997c0e1265d1e763c2879ca76b01dc141826ea7670a949d8c63d0c4d4ebe1ce817d275b1e0c9d5c7bd0e614dbe9b780a0a74f1c0405052e586e60284972817ca73b3d341b98f60a72f01ec0ec5391972e0ee2140c07b050209c29c7c1451dcd4d8606d8128a6630dcc13152fb85460eaa93ec39107654946408877590161dd2797c7e30ea139fe0428c778ea61ef437e4c1180ee030c1448454975b4b8478a4b978ffa1e2a0ecc1d9054e09ca4fac7bd0dad24ce78586af1e19226e31f862690cf0f041d44773a4fa1dca3fec7ff0ff91d2e38380a088e73c649608f0086e33bfc162d2c11e2d06161758306812b02541b882c5030a11ca259c2571d65061643384b325823c047b08189030a4bf4012802701c6062c7688ee9017600dc04286f70dea202440387010e96226c13980b3055612247c28f7f092a3e040509223035a3e0a44dcf5104ca07340e48f3f1e5e08cc7b744b3a5821a8c34f86a1126627d4259889b07b64bf4126829c93eb219c35186630cae1a841a8834b04524bec1198359052a31da499c8670d46198c32b86a1076231dc4998351069608a497d8b9688e70b1478c8bad08e624ce1d88e7f271e345a239c095058a3c645d684b306e23c54351869f0d42226c1ed84731e2624cc14a8f11049607347538265017a1c863a59251057d11ce34f86a306e20b1478c8bad11360f6c1b5836108e63c5404a825b054e0aac7888f2527224d8460889f5193e0bac1cc832706fa1dcc790880f24461c84791849b256a02f40a64bad88e6029c1628f19012a198c32b832304523c441a4835906be0d541ae8bad04b60aac79281c327224cc49b08d80a723) (ReplayFast.packedGroup 6 0x51de35785b71cc950be16c80a10e061fdc3cb870110121cac37f88070dd2096ca1a939d115a060c06980090002036c2148069285e3bf2a38c0a10e061fdc3a1870110121cac37f88070eae1ba4a1a8f391ea2526403585ad0002000c3108183043e18b41c682c6a8d3182c67954679ed6138c77e544b8316024aa02ce6f1cce184c73053859ec24be47b652f5816602b4139826f0bb7071413a92f485bb16b49c242d9a86a0ad416e805d272e0a8416c848f280a176ca258f85092a4f4406880b51226185c485544ba55650d49f6945b2551501624782a1082612449e8943f11364d8a9e8d35d1f250b6616c81a725c2522c9db42d9a5c20b6416e82a1272e017415a943527ee176ca33940527a2512aa33cf811f0a0344a1f94670169512e7ae8f511eb21abc068891301694fdea428781120e3e249d892f927d94ec67c0849f1ef94be61b986af19ed3e263c08f9b093e3e42483cf59093e3d523c0c4a3095a3e3216cc2dd05424e5c3c083af25f20c8c9d8890705b251a406d8f8927ee514c2b453b18f020b7415083af067e0c8c9cb943527620b64a348f8927ee12842538f5928963e4a9e9d3d3014151a63c082dd05420ebc19f9397286a3c2477d943f1e0e512e050940127a7529438053b1894650247848f8981b64ffa3c0c2dd05424e5ca1a878127620284380870310121fdc3d387971f124f4c9b3856526ba512ca3883e5280251a29e9c2dd05421e049d880a100ba50d49e993d186e633dc45786af016a03447cd47818f02028438088090f4e502416e9397286a4f449b384a1094e5194a008f92a81312bc2518f988f030b741509397286a51dc050870110121e9c3c08f899ea23e047c2943f28023dfa3c0c0a10e0220243d3872b0a8650d49e9837319ee50240c181810d5e3e240048f9b0906529c3c053d38e0a1f8c3dc870110121e9c16e82a1272e50d49e98f590d5e50fc2ae8f5707ca14ec23d54778952128c7c98f811eb20f941b980a10e02202439587a72951519e5ad8f7ea80b4e5ca1a93ed0ad251dc9ae940306e633c42fb9478a80713cc7aa53ed9f1e3d6c7ce925d06e64fb47ca5367a86a3e747ad93671f2a50061f28480a7ef50147ad53e999ee33ac2a58ce0a7a34e5ca258f5aa76f069c0d48f82920f226c7ba42dda5c20b722abc00300cd11fe2ab80a085bb50d416e8f8101a211fc247889b2736241c9fb447f85ba11fc985d48d1f0511fe16e8f8101a250d40d4930b11363e14050870110121cac3d389071efa017c92e8f7f16b602d414f8f510bee120423f80090a7e05fa5adc07b27d2242a483cf851e7e197c32b84130b6e177c48289071cbe33bc73280b50c160a7c7308f51059e097c5ad489b854a226a985c2dd1f023cfca1a865f0cae127c2518f7d0bbe3e1431ec5b71cbe399430586471cc10b76a1a82dd091e18f42b493b309e64aa6247935d26c518f6247863d25563e7424c84952802526a31ec48f27650b760d382dd0c7a4ecc05087030fee1e5ca33945d28c20b7431e81a72766028438187f70f2e519ca2e85650ad213842a194450ade51d231ed4350cbe195c05680b3094212ac25784a728ca52147a38f930bbe16dc72f8cef1cca17dc1c8860b28aa355c73082db04dd0b76a1a863d27660b747a48f471e961abc0688cf71222244c05a8373276d0b760d3863d2766028438287e30f7250d416e841324ba4aa4985837319e24f4467b530b80be4c2c9f9cf991eb60344a51530b80be069ca1a86af122615742b580cd016a0a7c7ac930b087e4fca985d43508a236d2954c1a701421c0440487a70e9a1caca1a8f9b27a64aa40688373039a500c23d88af0302098c041818b04ea025c76d42dda86a197c32b85df29364c2c2db89051cbe33bc73283730d5e182c7ad82dd1cc14c2e38088090e9a1cac0d3943527a60dcc0e681810306098c06b82751de606449bf8eda8c7b069ca1a80ad016618f405086ff100e1bd4374873526164fd424f8f991f361abc67b83731eb251fc140827304de00bc7998015004a071413a93d703e602140a1830101f2062c08d8eeea617069c05087050fc61ee4a1a865f0cae104c2ef930b1e923d1c7a594af8d5e157c732841f08d236d2985c1a701421c0c3fb8743016602b4a1a94af0b6e33bc732837307361abc7ad930b044952be0d380a10e0220243d3874d0e5650d47ce8f9b27a612743c094ad86e652aea0194a98302529e29f847a8c7b02cc05881a70cc6195c25484a3095a3e4c7cc8f8d07ca028438187f70f2e18f499d842f1e1213840ae8253069204faa52c8090f4d528e03d829f0169528614f949f819a02d2a4ec4fb0275526e32f86571f1e3e442ef86af1cca33dc73589110c120dcc7378f5505bb0a7c16e549981421bfc40386e900d6000c96642dd80f609bc16e80b4a92f03340de455f8d5e157a9fac0b3015a50d432f86571f1e3e442ef86af19ee39ac73283730c123d549fa8e6ea92b3ce49da8ec8a9273b449da8f50a923009c243463d8b5a18f4311548f81424c64095548da4463e02a45d22325c23e02a2ec56528ba0f741f29471291301f424452a5a54a02d2a2ec4990ad213842b2842f0b6e5172a43c3270bee308aa42c4a109563e32a41d2231ed15206911947f9dae4ed47ac546f9eba4ed476d5435a86a518ca37547d89e63e2aa3dc48f0aca)) (q (ReplayFast.packedGroup 6 0x1d1c39f87bd100e1c1c3ab80a1058e06a431694090c4d120622f82b11ec64df41d7832307560ec47ac807b03b24adc13985db1e8d117e7b182d9286a3c9c22f939701421c04404872b0e9a1e9c2e586190c7e186c7c08f851efa49747bf8b5b0bee1204004800b02fe09940c5827504f23b4406280968c374fdc793837319e222bc0c181810c36001c06b80db0316098c13a827904ee4d743f2941d25f217dc9f687931f1518fe30c85cb1e4e028438088090f4e50d431f8f811f0a50049b48f7e8c7f18642e58f271ec60b6422f939701421c0c3fb87970e0220243d3874d0e5650d41b98cf119ee22bc0c181810012001c06b818b04c609d413c82770c3618fc3f292f90c264d9c21784e10ad11f967798edb1e6e014474a463fa86a0dcc4578cf70152128424e936728161abc0488ef300a23cda30dccf719e21a7c350864928d23e6a30cc5cb1e4e117c9cb80a10e0a1f8c3dc94351ea23d647a7861927ee3d5430d805d0c7d186e7ae943509c2500c2af93ec8c33186422f93971eb23d442e58f5d1e4e028438287e30f721c0440487a70e560174a1a81710c36488c499936702b650ec2af461ba72e0c8c19b94211df615a406d94528c33117c9cb8f591ea2172c7ae8f2701421c143f187b90e0220243d39435094212749b38f570d5e0f9423d853b0ab9172e7938f6308be028438088090e9a1cac15786190c36172c7c0461b855e50d41b988af0306060400380d70316098c13a827904ee4dec7778ed71e66513c02880a90121186615793971eb2172e25185ca88bf3c9c7b194351d92028437f87010e06201c40487f70dd21d5c39587a70e86117c30d86191f023df479f8f8524ba3dfc7c384810b5a0f842258f7a8c3350d412d93f706e633c49ae87e50c323d2a3f2cf27286a0dcc0c1800101a622b467b92bf1f0e019c19193e3028604e4a0f461b88be3c9c05087050fc61ee437f88070dd23d8c16c94350c363e047be93b11e7e3d4402f942b014e1f942258f7b006a01ac21f843b097a1384279856b0ab63e0a3f2c07b0b5a4b3422981c504e209d4564862d097d186e22f8f271d92028438387bd0fca1c143f187b905b250d47a08f4b1e863ce4a308f4700be127c7a4942b0abe1abc2ae80a709c215ac30d4f4188be3c9c76480a10dfe201c3ab8f6305b250d49ad939d00f63d049bc80af014e02cc2d68f9127524f8c73586091cde2b242f88275086e00a413853e38c26183ca518cf0a7531c143f187b90dfe201c3ab86630cae517c7c786af1cd61574304856b058e0ec49f283510692056c0e14f919ec6028437f88070dd23e44a42806b087e522c21d539d88be3b2416c943505663d747638f5527ee11c402f945527da1abc48980cf01694d6e34f86a11eb219247cd93790b5a4d6ca02537980f6028437f88070eae11fc9668323038a4f941388275057d3d0603d939d1ec5117e7938ec901421c0c3fb87430e0220243a6872b0dfe201c3748f6305b250d4209937908be3d041b98f3f27de3e127a0c6570cbe177ca1a8cf119ee22bc0c1818119de001c06b818b0c26098c779940704ea09e40298edb1d2b0314048445f8cae3b2432f84130bbe3c9c7b1943508be3cfc7a88f8500f616dc72f92cd1cca07143058b7b84e209d4564445fa86a0b6476493790cae197c20985df1e4e028438287e30f721c0c3fb879708be3d2c79c8b7b28ba52bc7a44b7b816612747a083e51e89117ea1a82d91d924de432b865f0826177c79380a10e061fdc3a186ff100e1d5c7b193a916f601eca1580a708be18b456482c704ea4f941388323038a087a22fc6570cbe104c2ef94351d2a50d416c93790826028437f88070dd2501c22f84be96f7104c7ae8b7b0b6e33bc1cd8e64a75350d416c8ec926f2195c32f84130bbe3c9c050870110121e9c7b180ad0166128424e93a9273b09cc9ce826ea7533d749b385b727e14de632b865f0826177c34f86a11e8e19247cd8e958b6e3a54730535381421c0c3fb87430dfe201c3ab92bf284e0e549d44ec99d923c9e0d3948d276d3b269bc93e31ec650d4050870110121cac3a6942f1e7e0dcc45781830302001c0c5826304ea09e413b8ec926a63c9aa17c7030fee1d0c2518f870b5a18ec31053e385b23d8ca1a86a30cc6195c34f8f471f0207340d3837327c609dc799824d06920f6c9f28caca6f33d8ca1784a326f23d440d39471087e18ec31380a7097d50be7b18f471eb23e0403d82ab04e609bc0d3939d838a09d49f14f6385b23d8c1308f6305b24df47b44f6385b23da47b081a71ec6028438287070fc61ef43dc87e5273a3d9424f805f1ec23db40d3943528b23dac9c2855f0d5e3d34270855d285615ac053861ba85e18b430d84530b5a10eaa17c49f08a6130a9cec2d91ec2069c7b180a10e061fdc3cb870110121e9c7b49435273a4e5c7a6938524464d9a9cecf6d1ed251e4250945c9ec70b647b484a31ec2069ca1a80a10e022024395874d0f4e3d8c7b2933526523d349ce94aa9ec70b647b081a71ed250d49bc8f4d273a50bc0c1844101ae3d8c26e8ee4a94f0dcc1938c1aa9470e44163548b89c213eca228f0ca90b028438088090e5650d40168001000600bc0bf93e31db6062c13a8098a7c7028438187f70e8650d495a93e3043d3a5674a8e5ea8f3104c32b865f0bbe3d8479d8f6d1ed6) (q (ReplayFast.packedGroup 6 0x2540ec89131da23b1c9968f451e0e3bb40e686af064e0514614812904be1c6c57f87e3059e1d14651860904493b4603c818901c6034c9608181012a12542fb8f391dc63bec0a2832702521c6c3f18705014202e497e8eca922706040ec80790312038c06992c11f3a3a54955871b0fc61c1448980a09d8b060478e8ec900be01eca50492d920e4aec31f890703020764496847100fa122401383dd07da49dc78d8f2506ea110424c842b0f2e1fdc38180a10172117c91c8ec4925b195c31f865f0826177c4838181012a198c3309363125a4b043f883510a060a7c44d8f270bee10b47ca8f070d5e3b42793c0790312034c960818103b23c34a118f4b064e153c489c0b9122524b632b865f0826177c0c08f211e4a3c447918ec901a21abc2db807b053e24b405a4ec983025032483c23d03023b5c0ec80b3015a18fc04a8ec91f123c9c9608189004a034c0718273120e17dc799925d287e3e32799cac708be127c7c54f279e42127c78e4ed7816602b40c08095094251942538f211f2606242fb802504e63d62764c6570c7e197c20985df016606043308ec9287e3e6c7908f471f3216dc96086af1e12140c768c4e31c793b260c081d90c7e02cc05680950cc6195c76492c103120d4401280d301c609cc56380b91136244c2fb92fd1da9226e32b865f0826177c7ad88ad11353b2624780b3015a060404a8f251e224dd49da82731d8a071405c9442958f123c0c08095158e028438187f70e323a542fb8f451e0e1e6c7764e959e1a3bcc3cd8f4a958f123c0308f391df60c9c0509319158d33be0d58f0d1e0e2d6e2fb8efa8f370c9c3cd4913a5fa3b6a456cf5d0b6e3ce244dcf5d1e723bec3578327193121be27194108c7f120431f8f808fe301e40c48019293d18fe240845f2766060425781d9095a123c056848101421bfc38188070fee1ba438c863f1e42502496081891e12034c07184e328223bba31fc1811e3a4b040c48f0501c63bac31ec0310a9b05140334533a5d21ba2240c4a311350b4e0c08f191ea201e49a1818883b306ac0d78f0b25823c8a0c0c181016e02f40ec82d328663da403b82610562128c96c92a485a74b840ecc181017a50d424081d905a6520c9c28f6a85a708f40ec9435030202f405c84810a6602dc2a68ed11f0a01dc91c8f7f0bee242430c849f016a0b2c16982d116ba399c6ac83b7876e1e3c3c887f123fd186679f8f850cbe195c2ef8f7d0b6e397a2a6c181016e50d40ec8373115e22b424080bd017214cc2a680b50cc6195c30c454d99ee33c432f8657093e177c677861328790766a1a8181017a02e424085330a9a50cca418f611eda3d3403b8f6b03b21abca3c89111eca127c31e8453087636d4032850b13b518f60c080bd0a9a1204a419435017214cca1980771e9a0764a3c8f65093e02dc22985db8bc612fa2a6c1810172524c11e818101725254a40848128de50d405b86630cae15342ed949b00be4fcc3578913016a186616893990f01176e32f8657082616dc2ef89051cca1abc9f9454da86a060405e80b9090214cc32f8657093e177c31e93f48a673da47c08f9b28fe0dcc97c8cf11f3217dc7c984a727a112060c080bd016e50d4351869f0a66128c44d848128663d8403b8373115a02d41578f3b0bb63d942a6878118360f6c5ad93c48bb714cc251889b030202f405b943300ee50d42408f6106e622b405a82af1e7648e47b3809d01361a8c34f83e50a9a1e0460d83db278a0dac09f898d0272138403280d30852060c97787948a9b14cc251889b030202f42408f6106e650d405b943300ee22b405a82af1e76026c331865706460d441a492bf06b2056c43787468a67060422fc0bd1ed20b661298f7483030b640c0826108be060424782b1269d060622f94350bb6060495586190a660dcc6788cf70c2e4b1a299c45f03024e6c92e92a8830314cc0c082af26f5060622f848f0c7e06049fc8f8328b23df20c0c53324461534a1a85db06e622b431f853308be0b64351869f1e923e3c0c08c1b0f020c9c1ed8f0b16b70dac499c4fb027d06061b994351e92027c331865706460d2495f835906ba1d1c3de87310302033c2acc18b0375153622f848f0c7e4d742ed8373286a33dc22f854d19d6156467084930b6222b416c86a30d3e3e2c4998c1b0f020c9c1ed81b5036e0d849e38a4b131a2e9409c80f901c23bb2499c6630cae13ec1a8486f8f7a06ec398818b030118fe299863f0bb6117c24784912742117c24b849105b250d41b9886f28c651ea437c25b0d461a847ca923905323b643f2c279161114ce2ed845f091e50d433186571f02513c1b98f470fca3e3492e8f93092651d4299832706a2306a3f2c45f0922125c7c994631f3118fe16c8f6908be18fc99a849310dd1e069f293e08c7f117c16c8491092e3d9ca318f6a8bb7117c24785db2556186431f8499092a488c996463fa8a23e7230dc35d0691186622f8f9b092a4aa492e8f928bb7117c2e58f510bb63b1c238849326463d6a2edc49727aa518c7ad45cb891e50a4994944889033da47a682ab2855117e16c845f04c2117c15883af0902172c251862b045a117c15883af1ec612042e584a30c4e18b41d583b124463d240d492b08b970c8c7a3833f289e3c243c0940901b606949ff44819ec6120422f82b1075e0c8c1d583b1257e) (ReplayFast.packedGroup 6 0xb3c1ba92c11dba4bec9e183c106990dd605e80e303022eb2169c0e325820ac416042cf81c60b3c9c392c10582038a167c2c503023c5478f8f11059e124c9af42cf8302038c0508e8d0e063b2478987f705621d0c2d783ae858b038c0c086630cae0a8c1d583af07820b141a640e383020b4c78c80790312009c3f8818105a611cc07181ad2615038e16782d3030211cc78c80790312038c77481451dba4acc37488070e2a1bfc06980a10256123c24984e10ad23e0a169c2cf03020b4c03e837500ba50942d8848503b116c692e807d030216c431f8f1c8b6301f431e85b10c7f52440c445b183023c5477a8f25017a126405087030fee1e5c2d8948907ba0fb478d84410852138427185691e4518f60c092c11e2a3c9405e849901421bfc38188070fee1ba43cb85b12912009c1ee83ed1e3600d4220943086eb0b4c0c0837503b2129c7774375859e0b4c92e807d08e206041ba93351e3a3d0c05e92c10312038c7754375859e0b4c22f925d00fa198c32b866106ea4b040c48351004e122424e84a71e123d1c7cd8f990a060c9c35784e318dd0dd622f847103023c9478a8f1106ea126405e85b129120fb478d8441293116c60c0849d1e41117e92e8181095250a4a44802707da49dc78d8f151e3a3c447898035088202f403586e9100e1cfc22f8f8685a7060404a82d30c7e4e5c76492c119de0b4c31f93971d9201e40c480e3059e3b7496085b10c7a3e2c7838eed0062051496d80a1091e4aaca2c8f948c7b0b4c31f93971d9201e40c480e3059e3b74960863d0142123c9b18493092a51647ce463d830202549cb889b0dfe201c37486d90bee18f477146d98dfe201c374863d1de518fe2d882d3059e060436c92c10c7e06ac0ec945b1e0918fe16782d30b621b6403c818901c63b749608f6105a60b3c2d886d900f24b0476e8189004a034c071863f0cc6195c1a8886f0f36124c24a92bc8f374e2c03c818901c6034c76e92c101421bfc38188070fee1ba438c8e950f36241c9e78ef90a9a3b82483c0a10e061fdc3a186ff100e1d5c37a82750302025416192b50c124f94966822308ea000c0e3832701123bdc1438ec28f373bf4772879b1e7521be03c818901c6034c9608ed11d8d1b660c08f251d923c5478f8f1d1e22125436c81ab03b21e4c77a46d9817a01ec0c0809501421bfc38188070fee1ba43ab87430db23bd4193847f043e18240e28b7a8db302f403d81810db20094070827104e63b7c13a80a725660afc0a183b126563c8236cc05f00f6060436c93d700ce3c3c016803503a600ac1f58f1a8db3017c0a1949c8b630b4c1678181012a16c49cb8ec925823b7467786d91dae4aea36ccec900f2062407180d32582104c9b18181012a1b6405087030fee1c6444d886f0bee508ca088ef290df3b8c4378f5a91372d6c78646d99e0e3bb47ca814509c6523a2d8c1810b62076476b8eee8b630b3c16985b100f2062407180d3004a4b0476e863f25760b4c16785b100f24b0476e8189004a034c071863f08264d8c05087030fee1c6436c82d3059e16c496080790312034c331865706a23b7420993631136241c9c582750826195c32f85df1e4e4ad456485b726ca0e3423f4907a78a3bf4a33854e913716c403c92c11dba062401280d301c618fc2099363125a226ca3689128c7f02cc1398ac68b63104c9b181811e4a3c442d8935703b116c62db81811e2a02f496681c7273e3c3a169c2d3289e0b4c77782cf05a6241c7b180792582062407180d30b6215a42708ef11df23b840a2812b0e2a201c374863e9de30b4c16789071ec601e49608edd0312006407180271de218849a58eea9de30b4c2d882cf120e3d8c03c92c11dba06240718f33055616b47b28f870e8e1ef4378863fa44618fa2d8c2cf05a6241c7b1807925823b740c480e31de24f3c77c8ee11e9205142d892ae9de30b3c16989071ec601e49608edd031200640718f330556009c7b28eeb27d63d040e685ad284e3e1c24987471e163bc43de8327028a4c92799c62b0b923d0c7778eeb9e0a3ccc7754f659dc63ccc77d4f6383023c7c78e8f1128b2060478e93291e26073404a8f15017a07647919327284e4d4c310862d1592097c2938cf6920f0b4ca2782d3120e4b0477782cf1dba01e40c480e3269e0aac4968f619e8a3d067838eed1e670c9c0a292b89ddf060495d81d89dbb4bf4a19492d87ca124403c818901c6034c96080a10dfe1c04381880710121fdc37486cb0e321d0c4968edd0db33be477086d928213b7603c818901c6034c96081cd001a00c476e8ec5864e4afa496c0790312038c9608ee30c7a3bea483c2d303023c7ca2782cf03023c5495d81811e224d3c1558f13039a124405e81d9259a117e2d686210c763c82169c0ad05a6062407192c1030212bc0ec84a308be123c05086ff100e1ba431fc45f1e1218f477742d383023272167c181012a18fc1678f191f0a01e40c4802705a617dc3f8cf7f091212747c042d3859e0b4c14f8f50859f18fc48382cf272e0a843f8935d1d910b3e4838181125a0b3c03e925d09123c740138188859f24b431f89070302025433186571d8a01e496081890fe20d4406980e3053e0b3c2b48ec71e6617dca3e4f33a5823d5c77d81ab1da13b1e7868f5d1e9606ac19392d51d290b3e14f80790312038c06992c10302))))) (q (q (q (ReplayFast.packedGroup 6 0x1206071850d1d5d1166040845908f2121431f848088b31a8c35082990cc6195c1a880e31d5a3d3479c8f5b1df614c4193842d15e6092c36843718102069c07186a30d42116475c8f451eae07341b984b706e20a541258f72896f3d5c7b386a30d420a6476a827901762c241318b130e9a202438080a10aaa3e549118f9288b3020425b92230b6218fc23c87ed019e488c04081a701c63aac24292251d7a0734216849308b2056c40487410efa1b642d787808db3016c03b8373034e0ec49ee83230272004c06981830e5e1f8c3a8934904c511e61b98081034e1a8c35082990db211e413c80bb16122c3429884771e9202840e693be8db3038c91287e51d4118fe1b980cf2446038c35186a11d5e3dac298842d115e092c14a8f2b161209ec9688ecc8b63033c91181a701c61a8c3508ead1e9a3d6c2498531085a16c403b8043268116c60718ead02d6033c76580bb01421bfc380880710121bd439585b10c3315d40de45b18176062c0bf824b00021b44042450d9ed614c412b842c896f020422f8489095e4aea244cf990902010c03b80c70d461a8429893410859120635186a105323d641b984791ed23e6413c8531161111e635186a105323b3476c853116121b44125842d8d46198c32b869f06920f6c3c04371808602fc98642d981c63aac7528ebf244a3af4193850c85a7308c25b8c1a83b30b4c7ad408181c60624040807b053e09cc00d81d905b2034424f80b483b3020403d829f04e6006c0ec825508be0b1406884a101690b1632b865f0bbe038c7558ebf1d6e4894a3b8ebc83b3120479084811f021204040807b053e09cc22f81d91f26511c32b866306a2120403d829f04de3e6429882d50f010766012801b0cc6195c128834902bf057c09c4179a6de0222040c65f0cae02040ec940d034e06949db8f7f1e7e3d447c28f010f2617dc2ef8f7d0c3216dc0bc8d0a83b30b1478c944703b10b16a2393b68103038c1628371281a122421681890cc6195c1a8837301023d147838f97039a036c1938c2918461abc3098f95044a12ac2b4874709c21ef438e812e81030dcc20986630cae0d442d880c9010214bc678889b0bee0c9c7a5408186e6222460d8c2308ee14c444d85f708f2036c7a58f9d28e607342b484e1288a04bc38d87190fc61fdc36987510e5a0034131817d005a020413a818b01223b6a216c0e30312195c1b8865f0bbe1224a068663058a0d441b9863f1e8a3c1c7cb842d064e308231fc48906e250343318657058a0d441b982550b63038c7558ea5290e3afa244c371281a198c32b82c506a2038c7568f511eae3ce477d8f5d01b60c9c24484130b6212ac2b484e1025e1c6c3f18745048e3ca431ec1c7043d16c67ad94190a1b1abc63e44898cbe195c7aa85df115a14bc63a437189023c8416283710912017c256945b09020a94331865706a2121406480b51f020dcc44488af117222a4a0d8475064e3d12244c6630cae0d44a238485091209447b744898cc2195ca23850306e61224a0d850d1e8a3e2c7ca832709c63062244c7811836338424483d3036e26340928efe8a1b506c2988f49064e308c25bc475182d122660d93e91e920c9c78544858cc6195c1a880e31d563a947599225294d0dc615286630cae0d440718ead1ea23d5c79c8efb00b203241938371095a02d444e889308ea223a1b8cefb0cae1984a238f550a063d6c271853118c50b161b882c5281a09541bac0e30cbe195c7558eb31d723afc1b985f719e248943c985df28823ada162d3b301c60b1425780cd01c612dc1ba8ebd091212141e98f76896f03340718eb9091233a4242c159038648dc286933e86eb123c06683710a620dd440487b7090a1224270855b0ad648c4237933e8913056402d86630cae04fc1288348890b120422fc0e31d750dd62408f81091e0dd222cc7a70e9a1cac29880e3295a3aca1bac7a70e9a1cac29894ac859f3d5c7ae84950e061c143fb87e30f2e1ee41ba82cf1eb50dd60718ead1eae3d7424a8f131ea21abc29882d30aba15ac9188459267d0dc60718ead04a23d3a169cf5d0cbe195c7aa85df115a4fc2167c7930ad23d5427083e5115a10ba162cea704a23c5a0c4c2551d6506062988f7681c7038c97081890302117c071418981c606049cb8189090a4bf497583710302038c242875d031201e4156805d25be0eac1d781b3016a12bc19f82cf1dfa06b47b5418981c6060415683af067e4e5c167931728d63b220c0c0e305a601f40c092c10312009c24480b305810606169807d058a0b3c04d80e303023c4478a83751e260aa41d583af04e60ec4191802925ea12221bac2c503023c5478882d301c60984167809b01c60ac425483ab075e189c1d883230c5a494a169c375058a038c169826088e71f8c3884375858a0b3c04d80e303023c4478a837500f64adc154827304ea0eac1d781c5096d0dd60c082cf0136038c7648f1305620eac1d783b10646494c3168c9d0c4d0b3e07182cf06ea121422fd4250eb90dd616782c501c6117c13042cf81c60b3c1ba92e11db90dc69c18868859f038c16782ad07560174239807925be06249b880d3036602d424780a101c60ab41d7833306461c0c3fb871906e24e3c094437181c60ab41d7833303020dc2242d2e101c511ce07182cf055a0ebc19981811e2d0b3e07186630cae) (ReplayFast.packedGroup 6 0x1c7424083a28aa3154c2a893cb07450e86396872f0fee1f8c38c875126c2099c0a2827526fe4272169c08905a60c9c86890eb1f8a439c0d380bd06e60734134874f0e9a1fdc40486ed0e861c0411080a10b5a123c1d092bb221d0e8605e80a1091e125c24d910d220e4444062844b220600d4035843f0c760e7e2ba84c285a70b4c7e59127224a434405e81cd03564afc95c8743028a1fdc846874f26fe09d413242d3896e069c03b918d21ce3f8c05e92b901820514853819b27b10b0e2b881bc8113022416983a1059e0b0c8b491651fba447c82a8373017a069c017827904ce1d343a988090f7a1c043be86fd010a062c0c6909d02ca0e7c8c2922323050e7e05e80a10aaa460c1cf8479876215d40df42c3864e0b0c86843a188f2022416981a7074245a48b28fdd21be41541b980bd01b600bc13c82670e9e1d343a987f710121ef438c877d0dfa4d8409793dd074602140a185530762062c8c28571037d0e860d383a11fd64634875906306e6073406d80b9005e09a43a7874d0fee202436787190e861c04006812f044a02841ee842309c216b424785b1a372151e02f843c87430e8425bc373039a0ffe134874f0fee1d0c95f43a1834e439c7f180bd2572050c1d083ff0ae2070c06791a087ff468c05e83ff095715d48d043a1834e0ec41d084ab23450e8606d81a7096e0e843bf87830fee1ef438c8707025e154405044b78aaa154ca2243ff87fe51142aa854719110ffe2a98545191102268bc91b3225e465c7fc910120e2073405e81a501b600bc13c8265266e1d3c3a687530b5a1fdc40487bd0d9e1bb438086fd001a01ac050808907fe1054259d1df23c6112c8f342d3896e0b4c23cd11f224e412c892827912690b4e25b8479034e12cc0d382d3231a43ac1b981cd01b6060c286c48904d10b4e0d382d3076216c405e84770a1a4ae40a285cb09574aec24784ab095e11fc8ce85b72349172e8d18c1b06c20db45c78c7b030a1d9c3c8880518fa1ab434a45b1834e3f8c7e2837327ba036c9d681828a1b439c81d8373257e09e49838266896f12dc88f832721a112de0d382c3096745a48b290df20aa0dcc06d82790306099c244cf2f0e5d0b0e0d3832721d63f14873903b017a0dcc0e6802f04f209a43a7874d0fee202437687010eb201ac05082c3087e123c316910d019e12fa23cd129238a0b3c23c917089031ef43c14477834e4f7423b92be88f3069c8c890f506e6036c95f818327561d1a23bc7430fee1dfa230c2cf05a74f3461842cfa2e208ee19390f48313183c72f4179a5c2020204ac8070e5102061698f7301020b4c7b7408181024b7c0c992fd02e2198c32b92c105a60d2c04a869f03121a8c1ed823b0f0211dc23a82cf272e3bfc0d58461046a1b447968ee71d9e00f405d817888c306241698f5e859f02040b886630cae4b04169834b012a1a7c0c486a307b60b3a169c18901024b0407182d31d723dfc7b38f07047e092c7a28f31064e071c10f87470f7a1bf497e92df1daa062c22cc0bb04fa00e404242d384ae0b4a216c00d13ea1d1a169c0e31d6608ee96f819303164bf496080e31d5e3a9436a8ea11d4606ac01b823b010a1bdc404870101423aec24992231d7908ee071827504f24e2c756418981c6062411c823b1d61062604092c101c6198c32b835103124b040b8809505a60dd612a82dc85a70f4c12882d285bb038c75842d38f02038c7558eb91d4a0c9c16e42cf8f0211d477f82d3059d0b7623a82ce85a70c9c79e42cf859e30b2040c0e301020b4c753823f1e2d0b4e04080e305ba0204121845906e610b4040939701c60b4c1ba846104663ac2230c0e31d5e1a8c3508ea9052a14321bac0e328d64892169c0e31d7e0b4c1ba445981024e5c980442d810208ec07182391d610b76759823f1edd0b669178268858b01ec90b408181023c5c07182571d4d06060248460810302047b780e3096502060c092231f260204162852f08590b160c0922305890b4e911845e859f0b4c1c88c60858b095c22f41d98956177a0c0c0e305ba0b140c0808101c60b6424081d9059e3af412b8f76859f12540d386630cae14c4357842d0f020d440ad825701c60b3c06081bb0386062c0cd856b1d46157406b83718f7e05fc3c28732859f0dc436a80a70142070c382856b0fc61ee42ae41d98102060424082c505b20dd40ec8f5b059e12220ecc0810a620764216437581c63ab491292f91d790b660d380e30cc6195c75f8f4b1f3a016406392ab0a6210b43c0816b04960c8c1a88f37246e071c0e1818b043e15ac3a387bd0e621eec0bf855b01a6138409d42c58d3e020435183db0302095c162835905b2056c02f8932859f1fb423c41d98102060425b85b10cc6195c0ec835104ae0b620ecc495059e030403b818101020acc02d80b503b20dd43f6848883b3038c75681d9093e1222167c081096e06040d380e308b211e47658ead03b202ec0638489093e0b3c05045b181c61a8c3508ebf1eba4ee47ce824b0a620a5479b850d84ee2c2225bc0e31d5e3d3431f848886e301ec35186a125da09ba0c0c0e303020b7675c82571ee5060635086a301020dc403d82ab04de09cc0e9829d0182006c12d81a70b9602d425184af09020b7412b8181085912160ac85e700e90b76155807b04de09d40718eab244a4c4c9bc82dd1591)) (q (ReplayFast.packedGroup 6 0x10e602f84388877017c21d443580be10d20bcc47102f105560aa932e8fcb0fcc91f4465809211923e5c05d23f51efe0718ebc8f77038c75c47a781c63ada3cdc0e31d691e5e0718eae8eff038c756475381c63aaa3a6c0e31d511d0e0718ea48e7f038c751472b81c63a82390c0e31d4d1c460718eb28e1b010c07ac19b0a9902861589302805b00b407a80a122f11c0e39082648e031bac36cc8090e1a03fa050c0a102b64712050c783217644bc23c8ff92366465c02d813f014206a427b91e8814300c405e80d7039a13ec27b91e3014247a207ac02d0db21c0c07a912722d2463483181a706e6073413487530f7a1cc438891ad0ddb016c0ad813881eb03d4892877f22ca3f8c3c190a700b604fc37686ff838e450c12691908ddb02f40d3803101ae13ec27b919d2346028624b80a1259a1bfc380880710121ba4365806b0832003207ac78300b61cfc846911f1f96412c01881cd017a09e4132874f0e9a1d4c3fb88090f7a1bb43a187590dfa1ccc95f82bf010a050c07a83930272009c395473f8f06016c0d383730f0a0734134874f0fee1e5c09c814302b61cfa3cbc373039a09a43a688090e021d3c3fb87430dda1b3c0d3802701a614343c980bd01423e1c24785ad0f2e0634018800d00d6108c21f843720ed1e5e2d6848f205200bc006806b084610fc21b90c08f273edc0c68fac8f0b415484e827901ae0634133848902f91e0e02d815125911c0e0168703224e45a48c681cd235a1cbe02d815b0272004c069871c8e071b640168703224a3f8c397877f82b64642397c0c100b604e409f801301d203842a6819f0e5e0ec48c881c30a1e1d1e1b7824d063d1cbe02d8139002604fc06081a7017a01dc27d84f7233a468c24b934925691c0e36c802d0e060734397814302b6054439f87f70e9e09a41b991288e7f1bb47f890b70e6702f4959472f839a016c09c813f0026009c06980e10e3a423439781af09ee44da397cfcb006202f40e680c100ee016c9a6872b839a1d3c3a687f710121b3c37687430e0200340358f870142106421f85ad091e10dc898472987020a5238ec0c100ee512c28647038db200b47ee911f0e061c6e0ad91708e07030402d813901c24274381871987621c560e1857523051c0e01880d300260dcc0d380bd018215340c5817d0e5a1cac3fb88090dda1c043ac806b01420b1c21f848f0c5a0e7c8c146d98db21c0a0afc05b02bd1c4606980e102fa0634856470384ae46b236cc02d0db21c0c2e5470586e609a43a987bd0dfa143400080848e07073402d80c702b204e406980e10e061c14825908d017609e401b855984ca1d343a988090f7a1d6437e82bf010a0ec42ac470582b207341b9850d04d2062c3a6923710121d643829069031a42da382c3b104960f3c1b082930e0a1c1e13c8277209d1c1615f895315ae02ec07c90288e07016c0ac81390026034c00f81cd0126062c2868257225114360d383730a1a05f2049c0c701251b668b2911f034e0dcc36c46f7a63e1d3236cc05b02b204e400f801301a6038484e86d920aa02ec13c8037031a39fc13346d9818e024c1d0c0c7031605f439787e30ea24d24133402d805a0e8423c46d5a2a2092c8e2447984ae47121d0c3a1224e45a48c690eb034e0dcc06d81cd064e09a43a7874d0ea61fdc40487bd0e321df4398845527ba05f40a183b103164a8a1d0c3a10aaa11e489290e720ba069c06d83270c7e1b468a1824b232118fe05d8059038e00e410f87470f7a1c1c36b871d0142003409783dd084213848ce921f234111e623c8327039a18fc356d04b04f222da31fc327096d15568b2911f21be41540d3837301b602ec13c82670e9a1d4c40487bd0eb21cc40be818b031a42740638163057e0ec40dd43a1874215542e5c257232115562aa90d1064e073495f87430fee1d3c13282770aaf446412591288aab07341b982690e9e1fdc3a18ec508f3095c87a4455834e0c9c9b043a1a23e437c06d81a722ca0dcc044818b02fa1cbc3f1875104d2072489e82d3849645c2044c043017e4822016c08905a645e48d9912f232e3fe488091c5039a02f40168143028a42ec06083a0805b00b40d280bd039a11e422a454d80ee0304049447988f2066c85d44b380ee4d2223cc0db034a02f40e6803125661ba440386c70e2a1cfc3e5800d0256088424783dd084613848f1805f0879115622a933704ca16b43a7874d0fee2024376870100ce01bc0508035083a12ca22ac07704ea09dc8a8804d013110f622a843d0dd216b4403935088ab019c0378035087e4f6c8ef402d817a0734060802d0286051485d83a183364ab413a82650e9a20243ac82bf08f2479a016c0db034a02f40e683a1266e09942d6874f0e9a1d4c3fb88090f7a1bb438c87010e624acc9eb806700de04ac050817f21764544016843f0836123c0c5923b23c6006401384368743030405e807704ea09dc9bf91512176013495980910dd2062c403872902fd0b4e04482d322d245947ee911f21be0dcc0d380db0742503a1d1c07704d2099c0e4827508aa44f21d0c0bd06e61cb439787f70fc61bb43a8826904ce000c13a937f0a9a4272161c0db034e02f41b983a1030605f40c583a3230a155406082c28aab069c05e837326c21c5440386e9264a1ef43a9855704d10b0e0a182c2874715442a7812f0aaa) (q (ReplayFast.packedGroup 6 0xec0168267052e1c5480580b71fe21eec1e1816f0fc618fc91381c28e2b07347ea8277266e09943a78ae3043e0c8c38a85cb1f6d1c567ea827704ca1d3c39c931b0b5a402c04d80d7007a3fc436781f307ba0c0438a815b1f8a04ac2708425200e127c2a34715878602dc1b785ef0be612fc386c0b3074d1bf60cd9208852f00b4127816d008602dc03a842725e20a5c0cf82bd261a0a5430089f0884f11b48ea42978786268a01dc2670e2a00ea0b1c0e1027100ee0e681631f5a09e499b82650b5a1d3c9dd931b15c61bf410f8323052e1e0c7e281a501b604ac3a584e1084e123c803854707ba0fac006803b20050a5e7d68793052e3eda0b1c70d049e058c92580c7039a0a4c3f9870707624cdc13281bb0e9e062c571821f0cfe095c2f685f320d225744b280390afa484a386c7ef0e32092c8348279039a1c3238cc1cd0e0e1c644b0816b039a1fcc15c870d84ca4eec37e870c8fe70b4c3818279209d1fbe0e6827504ca4eec37e829304961c3685b90690e1a0a5e01b808485270a5c35482928e2b099c38a81cd01824dfc0cd82750e060ec40dd816302ca3fc238cd33d04c91c56133802d0e2a1c647f847e3809a0304147871b833e024238ccfb701821c6413a827726223f5238cc3c301ae05bc0e682650f7603040dd81c30316067c38c8fd50c7e489c80547198e9e1c3c38c47158e361c523efc0c126191e1601280e9063608623bed2bf25ae21ba38dc043018212ca38ac02d04ce0734132874f0e1e1c5412b90b701ae1c64127914a8e3300f407f471583164bc4386c18f216d1b460e480330d5b0994a1b806688f31c040334039807207241d0c08518ee0992169c27703921c0a133c02d04ce415405d827908f244f41d0909d031a00dc04286f90dea1b341698fdd00ce050c0a2917121be0cd409f84f709f646148bf81a9092e1e921d0d171078605941d0871488f302ec13c841b8072072413293bb0dfa106a1f8c78f0769099e133802d08f245c21f7c3f107de19aa31fc04d0aab0a44986447986460cd42e590df213a095c7ee80bd028a00c420ac067254221ba133c26722e10ffe15883ac84cf4b0c01640938e721d3a016c02d0126099c893918d236607341b983a386460ffa1a7c18d08f10c5605d803904fa4c82133c02d01260d3c892826720ba0e8c8cb8323082a3f8c18a9190896f033c25e4315805e02ec0d3831525a61bc43a5806b091e10fc8d080cf095612f220dc19101090c560d38323043e088c00381c722860c5401780bb096e4e9c96592ef083512de01780bb096e1ba437580952596106a25bc55500d50c560c5818d062a429a20ac6d1017600e40e3827d043e1d0497992cb0eae021415f818b076248da1d1d197068e439c19180bb034e036c1d18fe3005e1c3420a441b810e14dc0bf4415843e1d1496992470de21d2c097848f09c201ac006843f08360f7421a919c8747092c31f9142862b038418a434f81260734133802d06461ab40e6834f04d209941b9827920e1099e049802d06460e8c1338093005a12dc89284151fc51c360e386ff849a450a20ac0bd0e1a465c0d383230b96429c06b86ff0829155624785ad087e10748ce84fb087510562e590a7006202f410f874125a61bc43a5848f00d61b2c21f83dd082a15548ce470da32e069c19190e725720514382d0a70b97012c07a44b7812612dc016455784d249543be44b7839a0c8c06084b7257e1d0492a826504ea09dc98891508aab13ec21a44b7864603040e692bf0e824954134826506e609d413b9311223111e606b850c84cf024c016832304ce0e8e8d99127096e46321a7c74f15c6087a1a3c3470cba0d3a133c2670b950b0e9a2842a84cf024c0168323039a4afc3a0925504d2099413b847906e6155a049c02d0646447c8bc916522d20dcc0d3809320aa1e1413c80bb04ce1d449dd93c90dfa226c1d8917102ca0b0c7ee802f010a062c0dd83a1819e460a161d0550176459413c911f0aaa092c91b913d031607243824093a2f245948b4802d0646024c7ee911f0586437c38d911f034e0dcc1d183a1033642721d0d11f06e6069c1d083a3818206ec1d183b10ea24f241ce43a1a23e035c060837303161c649d7409380ee447c8bc81a722ca0dcc02180930e1a427406b83a08aa306bc2a847d98cea4a2a242c05b0909157e24d855e8faf124c99d47d581c648923e6c7ff0fad1db63ff876c8e4b1ffc39247c78ffe1f323aac80b0ea91b3e3fb86ce8e731fdc39c470f8fee1c3a3d2c80727f91b1e40386c68f23201c3d2478f8f221e3a3bdc7910ef51d9e3c887668f8b1f1c3e247af8f8e1eba3d1c7c70f451f3e3f787de8f7b1fbc3ec47a18fde1e823dcc7ef0f9d195640786548f67203c3ea473d8f7a1cf23d8c7e30f711b5e40486d68d972024365473790121cda32ac7f30ca915063d885408daf1ecc2a0400d8dae0032369c6d300191b3e367800c8d971b2c00646c78d8e003244dc373034e0e72437c0db25ed0c5618a805102ca046a135c07b04d5039602880e4850b01ec142409980ee0262243c07d090d08be02e822e84e701ec139426d80f609b2137c07b04dd1fc603d921484e301ec138443780be10da09cc05b027104fe02d813e8283016c0a0407580b201d2048c0770121025e03b8096827b016c09e413b80b604ea0c3c079030d) (ReplayFast.packedGroup 6 0x16b42a391e28513304481d416b84ea0a24368915082b312ac0168159059a05aa167c3c1074d0b3612a82511f8a219c7f84251878e0a8c1d383230ef9056601680cd005a05640b5cfcb04a244a20acc4ab005a05640e682cf059a3fe41b9834f278209a47db8fc50e9e05ac3c142cd80721b540e683730a1a09a4069874f15c60b342d7815e859f01fc0e6818b031a0b3c7fc879306e609a43a7875126364f2422a87f71f8a15460a881ba859f15440e6837304d21d3c3a88ae327920b3491b83d30fee42da166c251059e4afa0acc2cd0956073401681591ff23eb41b9850d278209a406b8fc50ea23edc0a893c903361fdc0dd4159859a12ac0e6815920e20dcc28693c104d2034c81d874f02be05ae57185ae82b30b34255802d04a205ac405815882d700b412882cd095605ac405c19b238a0734404c50d01ae42da2a8c25123890b36166818b095607340ac8ff91f5a0dcc0d3807704d21d3c92a931b274e11542478fc508c3016c05a415989560734016805908c241c41b981a704d21d3c92a931b274e1154247903b02b2208405a4461839a4dcc13a82650e9e4c6c16a923704a2471422a90f485b3069c0d29100859b062c255816b805a0a940e682cd038220242b9816b1ff2403c8068373034e126c16c416b805a0a940e08573037648dc0b58347101641c483f907d20760dcc167846109361544a224809901206ea405c2cb26e520268f3900b06e648dc0b58347059e308a166c2cd07a641a49b98ff0900f00bc03347f787620f4c44d83230f060b3a38ac7150dd2019c00080030a191c561b980951e06155400382688dff030c0268289261915561b981a702f912ae016825322e1024e0e48265012607da01dc3df085100b6016803b2359028602d80a088f304ec0138434807700b401d919086870d0c19d866a87430ac491a4155810a03f438786f8807700b401d9128805b00b42aa8155074245a201cc27b00710e868c681cd224e418c1e186ff1fd611e485681650956062c1d0827b0fed12ae25581be88f30f0c23c81450e2a43aa2acc55901f90e8601780b9074111e60c680d7005e02e423c46ff8786031c0b581c3095715d48de426785d60dda0aac2670aaa00b40aa91252096073413c80bb04ca1d3c36684ab1f9600bc0338143084e033c89a44ab84964bc488c818b007105562aa802d007641740aa814307864ccc8d0415584ae3f8c01780bb00ce1bac96584ab21ce0554853818d010a09f437f44ab805e019c3758b4b0786036c8d080cf0b62429c0b284ab038516c60c680fe84cf447c13391648aab00b412b87bb0aaa45a42d88fea8fff127c21a47f7849a451a2d8d127231a4b142e590eb215a051401885b08e1b04ac92386d28b6306948de80db078607343be83230e1a01b4374930525e603d4363812b1f0e02cc1ee84e1084a16b42d8470d878610fc3fb819f0e1a1c123fbc0c10fe705bc0dd47058c8a1c123f7c49f09791c1606084be8c8b191432086aa8aab095c01685551fc61c148d08031224a035c05e83c3258a439c0d28145082a1ccc19186e9260a1e9409584e107fe469424d945723451c6605383aa851f0a4414786aa878b0f14355455581821552381c0f50dd11ab601484108aab05bc2aa81cd04ae00b41c5803b1f960f0c0dd85cb0316423438a803121a2051406a87190e661ba43758f03169609a436480fc8ab34c14385455584ce447a27bc2b10c5112ce27b813e807700b401d80a7019e4b648ea43e380ce00bc83440f5839a4bcc10f8323074d00ee07a803b017a099c0e6802d07c612cc0a1816520d209e401786ac8967073421390690786070c2ba907a87c703d401d82670966050c0b783e2896700b407a803b04ce0734213902909660c8c95f92d30de21ccc8348145066a40ea259c267039a00ec016842701ea4b0c8344427817a09e4017855887c7073483490b704f21ccca1b826481eb00ec05e8267039a00b406080f50286109c1f1937f033609d40dd83b10e050f8e0a180c1017a038c0e6838b216e035c1f1914b009a1f8c2598555038512ce02680c1076212cc3814707a4820862213c14301820f0c0e181bb033e109c06080e30aee18fc35545558aee155435544278182050c1e181bb0336070c2ba80bd0716431c06b83e322b9106e1f5843681eb109c20d804d01ea109c0b7841b009a03040e690b701ae1ccc01886e90dd63c0c5a5826504ea02442c2c18b01fd106e38c914b0e32030405e81cd02ca056c2c2841b212643640c5827501ae1ccc01881a501221ba436387a5002e013c98292f3091e45540958f8707be13842d6854722b1109e38387ef009a172c2a690b70316109a3f7c70722961c6605e82770da11c1e06083c30376062c0cd8585018218fc0dd819f0386038c380c5770d55161620d82772126109e06b873300621c0220dc0bd039a1b4413290930e9e1b34399403b8076106c05d8fad04ae41a220dc4271f5a09e420d8584884f095c127870720d2106c8a5403b807600b4213900b1fe203040a183c32655109e0608143008601d412b84268b0b16147ea4715866a0ea22c2c24d1fe10f8e0e6827705a600f499b82650e9e1ce457186cf03ee07cc10f858505d219fc1da8789241e1fd414bc3e30b3100ee01d80bb052e3eb438a824b20d11c5605d82930e0e41a40b58960852f)))) (q (q (ReplayFast.packedGroup 6 0x79475386c89d6301dc03d83d3052517062e0866a9d5f1b843174ead8c020a62755c25f06fa17ec754c7cf0ef13a9e1cd893c9d4b15fc2cd4ea3803e3a860a0850b02713a3633a8e8c9d2b49bc40946e58dca0cb2746c32d1cff1a54372c6e5100907860e686c683bf077c0f0866a8f3f1e7c1c4920899df071c363434f87d60d3a674c49507ca16dc2174c9d838e07ca63bc6770d65318e256843a9863011c03a480d901a1fe2614c57f2425306e2d08bada4221a4a5c7c50503852dee2bf859e96b718c4370880095e715449014ac7819e030481549f58a6211ea4c6c279010a31dc131495385460e9a499c07b055202d2076c0ed24ed24b621f84bc92271b2c375490780aa00aa45bc0c702da01d2456c58f0d1219aa454c0a9014e189a37bc2bf0dee098a44dc1c904ee09923a8c4a50ea1219e17a83870635203e935878a9017097c305919890130e6c94d48078afa166a3fbc5bd0fe71ecc3e447d7840a0c623c9c11106c60c6a3c1c6bd0d551df630586b28ea30fcc21b472f8b321f1c3ee46b98d721aaa38ec76706091c563fd92828e070d8c19046ff8d16140a37ec37f041a0c82373c6bf0d551b56174839506591b461bf86aa8baf0bd418e45d186fe0c6a2d7c7fb0d2915e636086aa8aaf16342c5802a8aa32e5c1da4533822e0c7a286c2eb06f912ae0e9826c88db1ff43ee445585aa0f6a226c57f0bf9108e15483ae884312543d2441b80ee030405a43c187d6113421a43a3818a013c904439d817202f483242e588560a36299806a85170a2c7e181af1f910a2e0d581ad1ff908ee27187d7249204ba0acc0e7030d00e60d58327025100b6016803902b103d6027930c807303d401684ab007202dc1e080b905160e74894839d01c6050c11d841b20d108ee1ce80e302861154834828d238a08ec995428d80ee0a8c1e384610376070c25a819f05ca0a34913439d87a611b2145d07b23aa038c0a183d3073a44340a290c726fe066c146828b0e0206fa1ced135258a0e8c8f34399a3ee125c8f842898ba2175c3354039805a00e41299128807300b407a84ab073a0a242a88038851307341e38288807300b407a84ab073a4b8401c42458b2619aa01cc1430846475406681bb0316066c21081cd06e6143413480db0e9e2b8c1cc903b0072091486c4423839a0a261e98423238908ee0e6823b05111546066846d82864caa1ced2e10739115622a90f4873b094c0e691c50512050c12991c50476073406681bb0316202211dc1cd06e609a43a893c9034e0ec41ce8323047642dc09c80d700261c7222ac145216d10861228420887b11b4925442386e6155c3fb4421a0e200e48a8441d87ee0fd4335441ba6fe066c146828b244e0f440df4177870e0c6207ac02d01ea0566129919081eb056404d80b7095600b41e080b902ee44d482580f5211a012c37e40f58062106c15183c701ea1ba4036843f0c8e15d425d441ba25e0f34868912907a650e21e6c32701aa4afc96b812882ef05641e080b9005a05dc129906884a305bc0e141778b9605641e084ab005a05dc05b8251216e475415183c701ea00c406b870b0b0a0f1c05b81c10af2025c146828b079909461e382a301ea1c2c9628251083600c406b80fe84a30944844441b83161fca0bbc159078202dc255802d02ee094c85b80d70062106c8e243d187b20f44355441b839a0dcc134874f0d9a2b8c367806d1f0e0f7421f84190b5a106c8e743a3839a0dcc1d1872e8837127c21b4177839a479c863837301ae09a4286874f03164c6c22a910d02ee47521f1c19b0aa10f367b986aa878300b412a82531fe10e6695f83230f0505660ac919104a600b2166c1c727ae1b9c10f416b85ea0c620acc4ab005a05640b582cd22520f04122911905461c0c9eb434f889e10da166c2cd069e0a8c1e380f50dd20f8a1a7c86707820a8c07a83a7048a1ba419193d70efa4362166c2a3078e1c0c9eb82530dfe452a0b5c159095600b40b5912f059a0e641e6834f0dd10f36403904a873305640b5802d09560b3482581cd0836099413d9119048a44a2166d12f059a0d3c37493d700ce44640188c11033642321a7c1cd25e63c0c95f839904d10b661e686aa859b44a41e980c3225e0734a2690d102b605dc0cd908d0062019c37492f31e064afc134838d0736269a0b5c02d019a05aa144c2cd20d105de1e9817382b606ea0b5c15909560734016828905b2069c0b59071005e019c37486eb25e63c0c5a592bf04d20c8c0b981770f0603fc85d416b834e07340b5937f2176035c01880670dd21bac7818b4b04d205cc07f42d9805a12ac0ac8289039a0d3c20d826906e641c401780670dd21bac9798b4b257e0c8c16c87832175106e3a792550d9a2b8c9d3806700de3e1c2478035005e10fc20e85ad20e6106c83b434f805a12ac0ac8289069e05ac03b805b039a4dfc85d80d70062019c37492f30f4a1b1c7c3848f07ba108c05a91e3054a10f48f58501093647a21a7c1cd06e61c54134818b0e9e495460886cd15c64e9c9eb806700de3e1c2478035087e10742d691550836456216cc0d70b610b361a790b685130734166910106e61c54134818b0e9e1b349eb806721b200bc14442cd85b24ae419391c501b60b341229150859b4ae419381cd00664f5c374930525e61e94363812b1f0e123c1ee84e10842) (q (ReplayFast.packedGroup 6 0x12f47dc45b98ad616e2779cee920111f0e00c800f0d821aac368838302351c9634b88308b732164772856d0f861c940a787fd0d2e059c41840df8f46200a06ed3a70e964b3436592d30b7216cc06e80df043e195477987f90d2220c242cc43f1e3221647918f2708823cbe26e8ee91e5705a40528251037a0f4c0cd91b70762062c18a90749e530c5483c4f278162017c774856523e53c8e21f8f191e4611041268f2580be3ba48ad4f2390b210fc26e8f231dd2455a791c24d1e313c8629e884c9e3f178c261457984a23bb42bc4ef78ec20c2a42cc43f0162029402f8859097a430a42ccf19087e007400784411dd242fc42c841084a30294128485980ba427c05285950b52425401981c710b209d40fb87390e6e1d6c3758253215e02f415f806707623bda42cc0a5001e4c34815885904fa094c85748598a76216278ec16f1dd93c6621f80b1014a3c6425e90b89e3710fc3df805f09ba3b9c78b4f1989ba017c21f8ee91e2f474478ac44123953c4e21f8ee8834306840484f118ca619342724f0f8cde1ac2786c3c303853c2e0e392cc9e134f4c23d4f0787224a52782c0b1003a5222780c3e508f51efe05880590aca1efa77fc76106093bf62be8598903b207434b4efb8b4e104277cc0a51def050c0e142e58016000c1724ef591aa14d44684ef38242047c9714eef8c061aaa38ec71d100d3b960588ee51ddd3bc60a290f69ddf1a7428d8ee923b13bb60528eeb83860e0c0de4ee98162029425e4ee7814a070c0de8383016219142614ee58a12159a771c39524fe3b861d98edf8f1e205a3d7d37700cd1dbe3d7876e9dbb233c092888a905b20b4411841f10493b6e02e805b05ea0d32410c0b1014a208276cd31504413b5e93d83b4817f071c1104043808602fc03a4ed5a48610da768c4ad086d3b3e05480a70c553b361f69488931b15c40e0473181764d6237dc37304f21bec0be8001000e263237dc73125fe4eec37d933100060212765c53103053b260d79416825f069406d812e9d8f06b43a5415182a204ea762c5510d2d3afe3fd920f0b313af6267868b0cd53aee361924e9d6f15fc2cc4eb5880a1662758ceb10f72166c32586510d264a3c1844eb18eca2004184864d0d251cbe2bf872f0bf13ab617c8109063d3a9e30485830bf12cfe1ca83b4923f0f6c15a8630923347347fb844123a522ce7ec916d088245ba457d16322e217dc8bb48998f8e1faa449c57f0b361c7638e87d290f321e440f487d80ee01ec3018213053521e603b807b05aa214e1028292907b0814190481f903e214c45981b5107a14e445748538a6a22ba40fc8530a2e214c0da881f0d9221b4427807700f223c40418879121d214e40f8853123d21e60ba904690c709f482c485390a60e0c35e8eb10d56218c36480ab0c8621c61d783da90c71af475886ab10bf17ac3024855a07a123488248538146147c0de4847824a43e2410c63b0985207e40f88211102211c29b884490a3411c13d9116906f481c3594821836a208444b48358bfe1aaa410c675036a0e0c03b8079034603cc08b929310f9207e29e8837103e14d4423481f80ee01e41c181a301e6045c29a8ec510f120763fd876103091b261b686c9103e2084438885510be20740da853510c520761b0885306d620741788851106921c616a8870910314fc29c88e290e30e0403b807b05320a4c30181e506c221c434a87fb241e1d849c688811d4a21fa438c64b0cea21c444c938d0b36223e3dc876490430db441086c891130e0403b807b05b63ab2442c2e901f20c1a439c36b06c2046a414c07700f2068a40fc36d0d92207c410c88906d60d84410887305d220a441e885181f24e4c183482990e60ba403b80790706480c3fd87611d4e0c1a40fc36d0d923a8c40f81b51052225c41bc535112520a61b083d3078620a403b807b106e2144120888504fa40d41939050910b438c193916090a301dc03d918b04fa416a41bc36107a60f0c414807b106e090475a4837906e4c243b3938d0a7621da41bc233036a0f0c48c88e6905301dc12f883706e63aec414483784be3adc414c89d1d8e220240fc36106d63a8c03b807907a60f0c41b881f04be21444148eb7110a08cc75f808311d520a600f8011023601dc0ba83731052408c13c90aa90a3097c44e481f87860f4c00f8011023601dc03d885110e2207c07c901d0106223a428c01f0022046c03b807b00f221440ba8ebd1052407413e8b3e905320a407c8878967f2cfc852908f064e08cc84b4851a08643348909123064e09f488d8233222520de03b807b00f220ec41b82f110a23b241be904322421ddc13e926b27193b2612f884a90a301f403d8851108e0e6c425825f0a5e465a763d39327193b169c981849d870e6c9054ebfa062410419390489d7b01dc03d9057031a428a75dc27b04ee418275cc7fb0ec24e3275bc07700f209ec13b90449d6302ac03e83af0101246603e807b112e23fc75889189d6b4504869832722713ace12f85fa9d4f03cc0d14b3f967e0f0c8434b3fa1060dcc84046818d022cfa364c8bd0d923a9c4278175121d3ac612f8475232e439c19391649d4f06d448fc91f0a6a243a451c57f04be11d42fe46c98d923ac443683d300ee01ec03c88851262097c821827d2241221603b807b00f240fc889827922291b261b088851146) (ReplayFast.packedGroup 6 0x4a4191874687d30ae41dc43e780be016c88443df814a05bc12881bb0aee0f560cf86aa87330294007930c851706aca2641a18ce61eb4272416580be016421f8ef300b2017c0b24169806e16c20b3c197030d002633284de800310fc05880a5001212f400040e38a46006e26784de8003000402c8ff302ce150c02d800100b206840b48009014a070c1e1828b037a066c0c583d30762093400d84971fda3ebc05d83e72569006e02f80591fd23eac18a8fd280130004004816700be016400d839901c605962ba900881c7016407185752009038e2ba83df01c6125c05880af00b2068419481ad09c605942e58faf04a63fb41ea879d085e16b42db90130c6e18a21eac0bb0e110e6600080590aea3fca194c05b00b23f1a0d0c0591f71038e2a180b100be016c02c801d0032198432b8743291249dc28184e30faa23d2031c50510b9006e0008167087e017c02e805b00b23f6c7ec8fbd1f66138c0b48fdf00363c8c12685050342094c42e83e71fad006e02c805d0ea602c405283e88003059c2a1843f00be01740718001003645bc84d918102d215d4031401b803615d4058801b014a24b200dc01b0002038c00481670a8610fc02f805b23a2430c0b4869d049a0ca429184db1e62140c2d586870af217d2194c0e302cb0594380401b800210fc02f83290732006c0e38821049a456a1ccc05f1042430a194c009087e02c4052805f0f7e3c5a00dc69d02d2094c000843f00be03748dd805b0002017c21f80dd2212059c2a180b1003a02f400d83d50b5a08849698ec7092652241cc401b815e029402f800f0036190430086371e0a0ca21eac0b1015e029402f801d001e006c2fa8603097e5224312832984da4c348f891f5233e41e42fb842685b3200434b406381620294261869d0a46017c02d869d09b6140c3dd86450d160c4c1b74001888200240b3843f0162029402d806305b20004412882d09c6176c8824001887e002422082d900c60ca434e852300b600042ba910480cb0c8c23f400180ca018c16c843f06521a74291844102ce125c004805d035a138c12682530aea45f48ab91b7038e0002194c009087e02c4052805f26da3c5a16cc43f0012110416c814302d211040048167087e02c4052805f00b63c5c87884bf1e4e191c8d540638882002421f806305b342fc06ec5751dd1018e2208009087e018c8e585051e562392000c00108324b32031c0b1014a141425e40099dce05bc773869d087e007400784dd0822059c79d84970162029402e805b00c603742f484bf2116427c0d684e311f6209447c869700ca20040048eae81bb3b9c34e843f001e007420885a700b2137439f8f3b02ce016c7d884e3065210fc05880a500b212fc7dc4063801e10fc00e84110b4e16a4773869d00b2137439f84d91e76059c2a180b1015e029402f805b0a0a140c25e86870d16018c1b782d90bd218a47dc849700ba016c845909f212a42bc86581ad038e02f4a21406382ce150c02f805b087e007400784d90a06197426e8505082216a4776831e800302f400093590286018c9aa80dd085e001c10e854e85b30f5416c432982de15e42828825065223ea79dc05f1e2613748614f39832a482279bc25f23f93cce30785ba9e63017c02d86650cb2140a797c60f072a31da789c5751e25037e06f84429dcf3cbc02c82dd087e059c05880a500be016c26e8fb5216a42142ba84c31dce191c0a18f2721513cbe26e90b89e5319a432e85029e4f125c0d684e3000302f43d2948f0dd200040334f25816202bc00e948925b20202791c019001e0e141c4811a911f223c2d0480d901a4a0a78fcefb0d5505960b28019001e0c4c0ce811a8eb31cdc3ac4f1b8c021aaa0d0c0a5001e06821f3c0af00b2006c13a826d07ce3e8c13b8fa490c319d43e1d2dd24e90f9e13c827d1f9d059e0b3857507cd1eee32087c287cf0f9c02c8861202105e60bc87ba9e33402c2468fae90c3059c05885050ad10f9e0b3805f07ce11042ba857123e5208605880a50f7f190425f43e787ce059c2b884dd0b7315d48f7416787ce16e477287bf123a059c78c8917083e19c447b86910ff6483c410844110c2142c78d4861887e13740b4824d10c23cac8ab48618162029400c800f098619142f48313122a21ec08d857d10c21672410c5b91dca247478c89170ce21a4440186e307ce20840b4814f105520862dc8f19122e059c21f805d00b23f642db8ff710423fca78cc3e702ce3c6421f80b1014a01647918f1f1fe53c8e77283e702d216e441581671e322474194c3290d2d3c6626e8441087e02c4052805f0bc6130c78b8f2f11cb09348ab41679e320f9c2dc816711ca24542f48f1b1dca247421f80b1014a3c8a472cf1b1dca247421f80b1014a2394791c4c312361a5c40086e1014a017c31a824d1e4a06f40e1818b03360ec479448e59dca24742f189170ce215f434887fb241e3ad4472486183da0e244304f199e3216e402f805920023c8c48a840511c93c8e02f8059087e02c405285e90986402278cc4dd07cf16e421f83e71dd2029402e805b211642e484f8f1903860f0c1ac90bd064e225278cc36b04a10f9e2b883e687d3191425f43e78aea4322194c8030dc6053a004c5b726b24d54217800907d20f9c2a78329064a216634886550ff116e621f80b1014a01642b588590b72))) (q (ReplayFast.packedGroup 6 0x137a2ddc7cd0b753e3e1fe8bac9e7f014c20845b18b623cfa7c6c519138d1f1e3e38f3e9f170bbc1834f898d0e19aa7c1c3fd1f0303cc26f4f7f9efe2a4429d8ab89eff14fc29e8dfe9ef73dec29d853d15113df67be8d370a7e298a7bec53b0a7a29727bdcdf70a7e2ac27bbcf771c0214fc55d4f778a7614f45494f739cea14ec7034f6d9eda2f7429f8a229edb14ec29e8a1c9ed701547b4c05109bd3d9e3098f3f259e31da3dfc6010f7d3d969468692975b2eb475b4f638a6a2aa278dcf1b090d216630986770d611f7617488588f8f1f743e388069ec3152c3584f5d883e3d7434a4f5f8f661fe27aec8010f7a16ea7adc57d0ce2484a7acc2e90cfe19527abc5830c2620827aac2e107b53d467708eca9e9f1a241a64f4d83da3c5e78b92029e9717c45eb4f4985c20e62795cf2b178d3d1e9878ae69e8b013404c4f4383da3d0617483049e7f160c30985f89e7701349044f3385ae0a52798c2b505293cae3098bc09e4f19cc6a84f2587f2164a791d4891e3f127425486489e370fe478d43f187e2205a78ec20905293c6e1f687ba9e2f0ba49d1481987022062789c17514ed217642e869490eb21d49054f058d224a0c339867518dd3bee2a58e1c9def0d641a34ef3871a2bca778c00111bd3bb600088dc917f000445f4ee9872a2bca46cc00111b13b9e9c886949db30b5c14e4ecb8cf60e543594ebf8b0619c442c41dd83ba099a73bc391250649c41334dc9a72a061264ec0cf09852e3e9d18696925b12a431345b18cde16c247cc7e90c5d1e9e16a87a691cb182c3098dc890fb182c3098e7690eb182c3098c0a90bb3bdc3fd482d8aa638aa413c6132415208620f85ba9037182c1e7481985aa0a72404c3e31b9d1fde305920a8fe31f3c40a86b2842b08542d547d58c1e31da3dfc2db07311eee10485aa8f5b000443a47a784120a723cfc001107d1e4e3058ec28f0b494435947478cf6202239fc1a725c91ce607087848e4b19dc799423b835a08ea1e6c1ab07991c6e05e92528e2706a4765470980663272242c0c709091c1624894008abf06bc2af470186fe1e4a37ec39524fd1bae1b086fc850b0aa414246d9870a21f2323c2a70fe1188e8cf919b08823f92310c15d2499176e2db82e48b73030438d45b188da1a522c2c669069913161e18b8e818b031404b42e585ca3b62233c1cd0449109e33e86730cf23a5a20bc8070b3615fc70443e787c637343048dd287c7183c3058dc687bf164401543cf8cde16c21ccc6c10c910ca62e48ed081df03bc93b431581820f8a166c3890d7e3c6a128c6210166188a0cbc57d100e183c3fb41658092119c03a4129837a3aec0dd40dd8ce215f475f869280c716dc110400180b60164166874302ca04a421f801d001e000403180dd04a20c52031c1651e3a00062ba82cd025210fc00e800f062a3bec02d82cd00b21d0c28c80a50aee1aac0008ebb071206ea000c2cd0002016c02c81650d3a14641298fbf049a3eec1cc8fa104fa21ac40d80630ce61a4440186e30299000621f8129059a0c540b2800100621a7402d801d001e09342bb90db04a643b477d80bd00b60174870816f00b21d0c05286ab079e06ec1ef818b032e40f218ac05b0652110488242cd82520b3420b8441062a15c421385b8862b04a420b82cd0002051418a80f3087e006c1f344278002105c0a2812909c6109a20bc0010252059418a82cd082e14142ba85710162016400e80192022401427188f511c252248058531091a3f347d78195030d105e34e843f0a4603cc00d43e787ce148a166c1650d3a10fc18a81290002037412685850062051420b82cd098a1c9220bc1450062035402e8571084e105c271918722be33bc374873304a646fa2c2c43f02ca3c9406e869d07fa0c54094805908921e8440085850ae2404427185050d2e23ea2c2c01d001e1612166c0d5105615b4166839c87cf0f9c77245b1a5321ac22c2ceed04a33c7c1eb82508af34b4c11044e5a45e098a18ac16f02c90b3629e831482cb00040b28059087e016c1668fc101ba3bc2166c05902ca00040a282cc884f141428c882482cb01640b282cd9e263fca0b4c519037505960b480bd0172016416e843f059a46bc0b2905e859b10fc05880a5059a191c25f42cd887e017c78b8169017241ac000805b21ee035402e9173006209248a681c7014a00740078411261a0b342ca82750e261cf40fb4169800200c403386eb1e26000402d90f701aa2d2c0188019059a41ac07f81690316061c8954415a3ba475c2fb919487cf138c412439d835a138c095412980be04a421f80dd23a10c5636c8716859b029400785852411059605880a5001e1e7c3824129887e00040b2805f00b6037409481452211065e13e81c7062a065c1d886f90e722b8c64e821f06020c8c1b7419784fa0212094c165087e017c09480dd0d3a05bc41883fd04a601748c091bb088602f43d08801049a1a448ad8675059904a600080f3087e1a740b780e302ca017c0008f130d3a05bc1f3814504a600c402c87a7014a15dc09486ab079e06ec1ef8387032e0e741b78323082a44ca094c16500023c4c0b783e7028a04a40da8419903214e441341298d5205940008f130d3a05bc1f381451062035401880f3014a06ec0c586970ff249b407f84df0a0a1c2c2638669104a4c1433984e5035a) (q (ReplayFast.packedGroup 6 0x446a8cef122600d42ce85ed122933be0198cef2825052e0a580f322ad444600085e711a9248600088d51242179c48b51098002235402f805b08d24422490c8952296247473f80a51242454402f805d00b643cc1a385b7222144d63fd83fd226939fe02e805b21ba45548a5891d0ce60d741b388951cfe21ea8aac05b00ba455486e515788c6137a8aad14b123a19cc052915510f60d840e15155a29624740528e7f112a45461ac81c29227244c0354e7f85d239fc197514b8002146c46a514785e20e341955143a082079412d8294a283482414e513f8cd6136c18f4edb8d123b6a89ec2b507b5002630180090b5544e60ef8272885b071c216863c8f4f0e043d341978cee065a085c38702150546070815099d316dc674934504450b0e2db82c300c544de0228074a26b483c2d047d7870a1f5a899c3850d5544c60f285a0a25f0bac894c0f92521449e51e91258a7e316a891c54924fd04c6098834c8ec70bac1c887628df702ec37d423984720d42890c6670cb20d2a2ecc5d90cd542f620790bc821b20a40868fe2a16f029c0e14e5385fa49da717ce2f216e394a870d0e11b0d425e9ae808089ab13541fd4427884e425a88fcecf0c91041610b810490d30bd4456472b8f2e21a4395511b84ee0eca88cd11919d614dc66951198a6a14ec668511784ee099a58ecb170a762c72431d18910c644fa88ac39507222ba2889c38d173544461c5920aa0cf46a4833827d229121a695b886904f21dfa882c1d304e1440e0738138a203121c2c583ed0b5543d606a812aa1e30b6c14e50ed855209ca0e8c4df0a0a196c33484d3240214640e890eb82760d323b1c763060904161c38104a1cf0ac431544f589ea2e0a36ac67b0da9438668e838d1949437e1c883b49fdb3fb48db844123753c7e78f935c8dcb19bc372928283bb097c0ee4105a43a431c08250bb8d12430c3354c27984e42ea082c1050635436e1c88c14a1b30e3468b50d187d6431a865c34d181f03ac3354bb19762097c60744f59d3a097c68e44ed89da13d492050c9820a00aa863c2f705f200aa85ec387081642f2861c2fb218513f627e84f10cd5430e17e802aa183128425e50bf8ee2020285ec1171e5542ee65b839b187942de2a58e249e573ab418f82f700552f0e7958bc2a16b045c1904911924224442a288fc89af1a2c26b82fd0cd539e6264855325111ade35b8c771cc6152473c41358d1604d2085c10b064142be3348348939327244e98553139542b64ed89d18a8a2742613c3950722309a855c76d1025429e342909e98db19bc63650a58152070a84fc2fd069107769c6839103b9427675c9282a1370e443ea50978ce238f284ac60b21270e54905488f911e0c12846cd21185604944cd508b9872268c0928d4aa113364c29b8daea10f2f3429b8bc8a10b15fc75a50839c2e420629b8e6ea0ff19bc3398e46a0fb19bc33a8ca29e1f154c787507b8a6e2f925fbc53717ed27664ec8537138941e61f584388bf315fc2fc50038952400a832c55320c941de7fb8690a0eb1b0c30286d0a0e719d45d6507183da2e3e5c7865105b141a61ca83b2a0cb1324932506387fa0372410c609104123e690788f898db19e433d8c6ca0c33b7c35950458a6a41127edd4631fb5416e29d8c52a0af1a1c33583df8b1e0f7a82acf9700550b6616c859a9eab1b047aa4f8f9f1e137a828c1fd041600aa827c1e524b51e4626a88ac8deb1e4437a42d98f720b623eec6750fb920de41b87e69ea30e543058f50a0974f7c3d8855a9dc30ae4770504998e20e5472a500380fa50b243ec87d20063a0281dc1ed20751e8e3d187d0a08f045c18d50458a762cea4e4c5490a9627223f8c7f1208315fc2fd489383da224a1dbc2b9076d203e1da880f060d1c8e3b08722a07f14ec6c7503d87de104281dc2e90e3940c620e8546a02718143554ff98ce63fe23c6c6e10f193efe3058fc48b633efc2d850118fbe403e02781a2a01b182c765500b8cee3682804c2b90c61401e3d987e6a007182473d474f83921b3c3a782628fbf1f7c0d150018c1618ba7fec2e90cea0caa7fcc5830c123d72411c00110453fde33786750ce232627f8c13b068d3fae2c681ff0b553b360008ef4894f129c7664fe98b0618242fd4f999f32137a7f2cfe517fa15145f84fe58a9615245f44bdd97ba14ec29a8bda9fc7028c0e14fdd8cea19cc6174fdba4ba04e42814fd7834603040e14fd58a7614d46294fd3853e09b2728c5371ca13f361fd802a9f9749e41834f0f8c163c3a7e4c53b1bb13eee26386531f753f1e2ff86b88b1316342c48ed49f8b2d6c9414fc18c1e18ba7dfd2830ff2481c29388589f7b09dc3184fbba50a137a7dccb59167b14dc59e4fb798e214dc62a4fb59c2a14fc5674fb38cee183c2a592609dff07b43378efe9f6304941b690f89f5f0fb42434fad8cde19d464f4effa506484c3fd86511dfd393e727853b0a6a37ba727ce4f0a6e37ea7d0cf631f413eae29d8d929ec714f47b14fa19bf614fc55a4efb8a923bea7cec53b0a6a37aa7cdc53d166137fe7cd85370a6a37fa7cdce530a7637ca7ccc10d0a453e5e34485910cd538be2a985491c5d2f765ee853717e5380670085351f2b14ec6fa4e019c0214dc72a4d379f2a34dc29b8d529f2b14d429d8d349bef37dc29b8e4a9f27154c7144f9187fa) (ReplayFast.packedGroup 6 0x1092356c0150d592ad605e93d686133e041844ab1818e06f23acc02f28290afe176830683e702f40e4803304ee0afc3ac81f294c714dc5414a2387360bc41bb4a0b8c1617ea0b5c35502d5282618d86a30cd524ee32d90ae926f35ec659839b186d176e24c85da8f0f47f41c687868ca7194c274492f9dbe2cfa161c499058524ae012811a924300bc042491f8a6e2822095c0db025524760ef826c923716a4458491583be09aa484c0131211244617883788b4b169445846f7839209dc37b4909804e1042482c4110052009c17f83ee91ef28d429b8a3091e709dc95a48e1950229d42a48a7291bb039c09d48d5818e070a252c4a507e6151a464c00b2599231614988c380860962394c6010e5122fe070813c9177044419048b180aa0862455c11710cd156e33886130d610dc61b8855a9133183c76148958c1623e4752485f8c1e201c2dd920f07161fa448f48258c5e22642cc45ff99f20e6c63f451394c6144c41285ff157217bc55b86a50d522acc44a82d50c5a217a44ac36d07b60e2c36ec7d50dba20522ffc8251566144c2ff8715156d21ee90588131f891c5694186dd100117fe30085ff14162ac455a861310f61c52412c5e31049221e409877c90f71f6c820825f1499209655b85e515724a0c40086e120022ad2409c38b22791f4e1c5821b0691037e06f86908f9b0dfc41246dd8c1e3aba289c6dd156217a455b85130c1e1784559451394c61b7455885130bd21b7c55b46dd94c6144c40086e10dba2adc31786dd156e182c55a46dd8a261fec90785f10bc629d4559857d1d6a2a1a289c87b156e4a0c55c85e506da17ac2f98ab3156229d42be860f0a260ad412a86310fd21fac90787cd0b321c941fe8413088224647f984a32451144e43d8ab725062ae42f28ab30c1e17ac558857d0d7a0db42898a0b1026221c31888950dba166c1bf87d3149a288c3b3938c912b282c0f6827d04ee288c1bf925b06420f6c17b937f04d64162443c7e90fce483c90388070faa07b41c58a2306fe0f6a409c813156e21ee2f7887a9027204c55981e50c1e4a0c55c836d0d7a17ac55888070b761f4c907838b0ece1fa431882b507b60dfc526938d1445204e2f2887a8a270e0416a88871562144c0f2887b0dbb17941b686bd15660f6c1c585bb0bde2ada2ddc7d50dba201a289c88715620b541c0829d25062ae42f2836d0d7a2acc1ed86770afa0e2c06081bd0a262a5c2f785f3156e29d43ea860f083e16ec40948878bd621ee9418ab8908f0d4c943482586a605aa3e2c57f0f721f3c8a1859a8ebf19ec74a927e885312441f284288c530f2c1df86aa8a431d7c290814b0c5248142a588030f8a15b23afc915029518a6470814a8a43148445588fa8a43052c2908887110514860a5800111ba1484314814b108e24ea314c75f0a4202c42b386290296016c455887b11423be4412889506b243e244ac059028a0d647fa4825927619e402f805d00b643148508825078622541a848ab92223b923afc14b0ebe22fc43d475f8a4203cc314814b00be017402d8ee51276220c33c8847114222ec0c2875f240e4e94358838b0c0e0d4433385df12562164497489580be017433388bb030a1d7c90386b10c0e16dc2ef892a908f220c1748125112a20ae33c8e952749209602d8825108e2282412c8831276017402d8347069a0e2c1738fcb2749148641288ab02963b9429088f6904b052c41888251dc91a0e76f90de8c5320ac3148ee5120a3bb2314c82b029618a44588683117f000446a48b191f6141c77646299056052c270862910f522ae28e8eec8c53052c2708629000222c429088fc905718a441588bf1156141c46148ab8c5220ac462814b0a962322415c14b0cda1a54402878f076a14ec48488f3111a1a2c455882a91e7052c462854b11e524263368695100a1e3c1da8001071a2294482c629014a14740e148c5920a052c3148909118a19b434a88050f1e0ed402e805b07160d741a3490980022414484851d11152426484866d0d2a1fe49038001120a1bf428e88de92132414314851d117d22ae1c888aa920b18a447ec0a50385231629a88c490571a2c47e462982962454415814b0c52241429a80010bce2342482c3cf0a6a24143098908908714f429d8842922f0ba489448f585d60de2415c14b105623d2470c53b11c1245629d88f29227181c1e748879dca152c4434911829623d6488854b0a9223d247bc00111612096419854b104918a6415814b000218a446ecee511ab146c458c8cf0a96237a314c82b0c520d6400088dd0bce1a3244ac39b117518a600088dd105623ec0a580b1015e016c2f889370ace24ec43d90f90a3a20c409288a10d1224ac314860f23b921ee49d854b11f520ae00085071de9052e00088d50296141c47b414b8296444448b45b3a2de138c8ba459d8cce19641a6414b829622548a5891d0ce6000434988d50ff617b49078915100e07942d9859d10f518ce17586548b6702bc02e805b06aa0bd41a3925b075516768a5891d0d261fec907857d0b320ff43fc88b1084b1d841758fbb0ca9052e0a581251056000428e88d48297000446a851d1242052c17888b08297444448b9109084a39fc2db85b3124208748a5882b123a19cc34888030dc6200437087fb241e000446a87f5098e13340a5859d017a18cc2f8891a8b3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284059802715c617649ac4063813a002c81782af20360aac80e82a5203e45a415890230166039c80b80eb01d23b042d682890bba409a005c09d0016407c14f82a1203a406c031874100de16b47c3406f80c61d0404e800b203e0a8480d829f203a07347af809d205602cc0138453086d018e0739017013a002c80f82a320460a7c80e83730542406c0e680b3004e495413485f70ba9002e03190270016406c04e80b3004e08ac27d854680c7002c80d80e7202e02741569023054e40741b99169014e034c24c873f0316018c1d881732041018e8b486f70465002e8b480a1013a02cc0138183205a126c0058f9f00de409c03185ad08b610da031d16900c501be8b485b700c73c2c125400b81424d649aa874b25a601bc81385b700c611fc0058003064610bc95784e1028604fa037c0a126b21b3404e80b300de04cc21f84fb08f104cea4c94150b5a00d41a7902480df009c0a1813300de10fc21a4183804e060c24c902b204e14043ff4183a2d24594050809d0166009c0c190270b6e11fc19184b2830714042a384350b5a10fca4c40a1813a02cc05380e7202e03ac07480270032007c04d81a9034e40b481183a10b8e0ab48178f9f2036028481385db087e15bc860902a81433b0428092450a8d027600f8019230a40ac1128183203a123c054809d204608fc80d80e7202e007c24f80a10942409c817902d0b6e3d4a112c09d204640ac2e38f9f017a407c1e3917883070094139409d81ce405c0698025013a0cdc97f8183095e12a4112902c8bbb069c01393fb0bb312442ead4892051060e01385d5030648f4814418381ce405c0d3833725fe034c0128273203a0dcc29781828bab039c80b8027066e4bfc0698025205a5224112d0290e260dcc112455f8a02457219bc09d01ce405c0d380f127be007c00c848f230903c600c801f016e02d4251902a813b039c80b81a701a6006400f8025205e03c405b80b52056127c250849d204e40b481486af0a6202743d58705044b09cc80e409da0561284816849d205214c404e92ff0f6205fc2ae818b0ad61882078d02f01ce405c0d3823f2036175407893df26b21ec49aa833709c2089481385b7094b2324217422589c2039c80b8501205a157c2988224866f08fc80d8027066e16dc81387ff205503c607480e70936126424a902d204e40a407884a48bab16b4817833781ce405c0d3823f20360094139901d039a0dcc19b82690bee40a49fd8027091e522219bd25522c24e9a11fc33701d603a40128ec1045e08fc81385d38baa1774335423f81d603a4012822f01ce405c8c3823f1f3e45642e981a9205a128481545d39d82174c11f8f9f205e12642ec915b255d461e00f8019230b2b1c05a45d99d82050c09f86870b8a19aa2e9c5d30bb145fe25494888fff114c3ff44ef89de10e28bcc15d266545de2288750a2d302f48b2c5c71f3d458624c849b092a409c816902b205211446bd515f88d20e7a8acc0bd22b145762568546a2b700cc1195159847a407a11fc23f2041455680f82532041089692e9028800f06ac19393590a9e2b8c0038224a2a3089496b812e981f03a460742cf859e4082119d02104664062125c24b203115be2b7902a920f0fbc48350e1802622da19bc337204110ae2db849926aa2b8c215800b00c5092e125902082b7056c81046ed84824082259c4b302c30584810415b8dda056c073813f202e069c81183c3098a029c1d34f5f80c6409a2e3c257204117062b88502889f171c2e04329889e0ca235bc5391bd51ace359866f0d6d3b4656185391cb934462678ed092b7180416b90a0926f4a5c7af895a89f313e4613893701ba438249bc9371a220e3464c4c27992235d41c68d0889f3309c27c80dd1843308461a839b196130861ca8391183d13e649b839507223082277c4f909de19aa8a5d11515d62c041cd8b28a22b445457f838d1625435661390e0a06f30cc1cd8cae92b715f42df495992b214d44ad5033a06609ec13b9036a06740cc13c90d4a2870fd426f473b88e61cea89ecb9115ea07b463f4c1d87220e5460e40cb819644da86dc39521b54446628853f146542c66e0853b1b31402e33c900aa12326a429d89aca0bb310429f8a2e9f13133c7c4504386ae175a481c2b90f0d23fe901927123f922e612f807d00ee01ec03c808320ba410c23a81751171239e474853712051e9e30187a691c723fc473853511c523fe29b853b11fd24be1c3811710511b2605586c88dfb24bc37e4fd181b61cfa7e7c27b04f242427d3c25f0f0d3e960a290b08d930ebc3644fa39f4a3f3c7d182771f4d3f3e13c827b1fa11b263648fcea21302ac1d54fe184be218a7e7c07700f6207c1c082d508aa1a9414c445587021152364c3590d913e967d28fcf04fa3f82862c029004e0bfa857c20502151ae630086b899d719cc5d64a4d949a33ac29e8a4a949b14e429a8a4ca15b14ec29f8a4c842b180c2078214a1430e141028294a0c30e4483090dea0b3031c6184fcb845a17d27c0c5df0be93cc6444881e825b035409641cf838e073c1824abb8ca20c12289c51315753be60d590f48bff17fc73a49c9939242b44f04ed18a06141c7684ee585d6097c1be4eaf86c23d5274ac36d08a939fe1c691fd0766096c7984cef8afe33bc3494d7b89e61f92677c7fb0ff232ce5d68ab987fa) (ReplayFast.packedGroup 6 0x32ce32e86630cd244e2637c39b2749318e2bf8cb297ef19d43378c6e97c7013c26f4b979c5e39c25adce4b080a37a2564c6791ec12b1e1c08e948df7069c37d43a789223c0219fc33f074d027e1c2809e8e574bac395472986ce42ba2d2c1d70b490b6e16d8728884f1a3c21349218c02248255dc2fd219527d63398f5c926719e4832473980261ce2213c66f084d24861c090f08b13162c2c4491385f63e5a1f5c3eb228523e66cd8db50a9636aa464c0c11e71223e02892808257069409543ed84f224821e4c04f07da10421dec3bd07921aaa2c2c65b0b0921a608a810707bd211e5cb92828f471e8c8fc482b8c02486a412c38d0f551ffe09283288f6304941cd82f110551eae17886808e972d6c3494749845a3bda39fcbf717c51cf63008eba8e4715f475a45b78b6e481238ec60307020b5478e423b87021b0411d47138ce203741fe92970ff610943fc470583da1c72381c7031d26184c74c47038c16183c74746f19d2e3a7c3048e9c8ddb182c47c8eb68dcb1b0c36842238c1e088a36dc575096d01fe03f903320691b3606681c28c4b431420e46218a2e08aa30fc259055a08ba2fdcf9b1405177628b8b30866f0e2c19b45db85e21fd22ecc1ed0bab483c3b08abb0b35171e94185b7900a1e3c86f456f87224e922b3d13b22920c9c86b455f88d212ea2a7c11509ba3f322a3c2a10b26499c00a811a8a670bac447405f80be434203fc07f2066434c13e90e2896701fc13c8862894b107421a44a3814e06ea24fc0c1012d12263059040874f0ab41d34483871a0e6c698428d88820a3223cc49313e90a36146842888cf028c0e0445b84be3fa222bc5fb1d520dda229c2f510d24152109c557042605ca228c38504263caa225c0f902921c8c93a4437883a10e2217c9130bbd0ffe619853b18590fe67178e8282170d9c08543f387f2121a1cfc601040e3b621b9c37f0e050d5e1bf87cd00a2211a087c2f506ae043c18e433784b60dda172c66f05c90ca634b81490dc6200a09ac2f506ae04d2172ce55059f19bc33985051c4d0a9e1c2820502d50a961bf82f50f9a0d4c9c483da85472a8c29f8de88543009c00b811a853f1a9435483da851343dc85c81451fe509a670f854b1c99099692685668497196c334834a847f097c20f918e84770b6c1ed4233847a0f6a115cb310a6a2cba112c2791591088e2be8824835718243174183a70e0eaa0b9c6030b5505be1c3853282cf288c9c08265091205fa0b0c39b05e20494372415b84be288a091c3fd2261039e26f83fd0b41027e1088119063d0196790814a8017199c32c8348800f0dfc4234005958e40ac050809f000a409c24f800700163b0425f87ef0c8215cc81681a9202e059c9134007800a409c24f806500be4554376901b22d2001c9fd812301cd001e8aa9169000e40a42e38f9f00ca40bc2108757000a409c04f85ad0896409401a92af028605ca091c06522aa1bb480d85c71f3e45a400592cd08fe000c1918327255e03c480a409f800a11448134007800a409c8bb85ad08d21bb4002902722aa027c8118065203645a43f284e1000e13ec80a409f800a409c1f9849f00ca017c8aa86ed203645a4499901d08a61ffc3a885ad27f613ec6bd9015035a40b2032c48f000a409c02f9161205e01948168493205640a4228931d0ea2187c1cf4065a2c240bc002902709e640ac22885c918c500160058005013e08ac0c184e102c204ea002c00b000a0c8c0328ea120290196032800502b6408c0d6902d204215bc0b78f0c800b019481585c71f3e45548b486ed203608cc050902f05ca11048128005024633a424190288247050c00584e1024606aa002c6ed203640ac11985c71f3e455411192f30dd21d243ce806522d2002c0338005085e13840379015035a0892032c6ed203640ac119915522d2002c115818309c201940a042338b6e08ca0c1c183092e08ec8164183a0564554376901b22d2060c119423ba056128411d843f0ade12f211dd02b22aa1bb480d85c71f3e45a42ed8232845740ac1158233814240ba115d1550dda406c80a902b22d212640c184e109c60896a2b902c835704ec80a415b83564054191815a82e715d499983b1058e18b425d41338e7a1bc2078c1430271034e2e486248143033c31d84a322bd02761f5832880df057409d400b804e0274813800b091e1762005c00b205a488c815400b80161bb480d400b844a407c04e902701e240bc2db806f001640540508173026501be04e902700164054069829f05464074811832700de3cd2078c225203e002c80a81ad013a409c27180d3054a03c42a78173864605ca0c1c5b7030508968b480a1801640540d6809d204e138c0c185b7205e002c80a81ad2042027481384e301a6153c19180a083071b6c2524173864e0b3c8114133813a409c005901501a6006400f80b7016a40ac250849d205a08ec81440a1864e028481140e7a04624cc80e40a187860ffa04ec09d093e40aa04ed02b08ae2b1c9b6406fa5ae119a031c327043d002e069802701ce405c04e80a1001640bc15282b10556407c811901d22d20dcc031806f204e157c816917f20521c4c24992e680df0274005902f055e406c03782ab203a0a9480f82b120464afc810832301ce405c1b99169049a40641498277222a1bda037c09d001640bc152901f22d2)) (q (ReplayFast.packedGroup 6 0x12e2288c16f0a0319a426f44b98002232c29b88d08957180c90d4497840a05ba249c38d223647f21b5c6710c121d2a04dc0010a3a0daa034c09b00d111b641c853f1119116628385150a41108629e879e87db045c1c3837389be19a418d436b8a323bd21b1c57d083e16643f9872481cf1804899406580a6403a00ec36b06fe1c041b98363250e19a417c81e50a32147c285801d20a206c40a580e700c90a2e34887fb241e30a4403892881cf0f3434880e705150f3633986751121039e3fd920f01cd0a2e29e8848803b06c428f85191efe0dac0d8850b06fe4a1c00e86730cea444200ec373041606c400e851903ca0d8c1458f7b0d2244d4118436386fe04441b1928710f10cfe11b8f80861f14ec65d428b85ee1c020a7cee7017a053a142c60d0c5d03c67f280f117e50a0683580bb235d09e63ae808084d7296c0ba8d22848f19cc5fb4231a402137a0f0c1e1220e124c88541e1892e124488741d390aa44320d3d20f0fb63adc2458ea682fb14ec29f851282bf12e432441599f4a3fba0aac3851079050655b8a8f0a7a37f2078cc050aa62faa066cf931ce902562a485451b51021675c869080db4a5c2368fe880cf258c4b3895f24e6255a026cfcf000900e685c8301009a00e40ac912b01ae02141c2837f00da0c8c17a85d700ce41ac01b818d019a03f43858473012a4bcc0a08285067e03c48c94141831a035c8e381a70aaa464c140864709560aac8d783490166476c05d868b27be15a424d91d8819b0564895818d028605648959237094606ec7f984ab016e03348c991af0df60fb48e386f9067e2b8c078d2bf22e501b6042837f070a013401c8301217201b4074831d00ce41ac1d481592256063401b80d701e21cb4387810081e3056489591c7034e28b40be406d810a0dfc026803902b244ac85c806d031a41ac06081c1027214440a0406d807204e40a1808506fe0e1485c804d0072056489580d7060201b418e806720d600dc0af80fd02aa1c2c3878095028203c48d782792326074c255826b0556471c8ed81a70e62126c24c91d90a024742078c28101e101b6042837f070a42e4026803902b244ac06b8301061e0bdc8a6803d01fa1c2c23980950dde01b483593731fe62ad48d78fd301e3464c2aa81e080db42e4180804d0072056489580d7229a00f407e870f0df202141c2815f00da0552042d0b9009a00e40ac912b00b60c04943832106363a8c17c8085235e3044140823120d6464c8b98037031a073407883dd20a103c606b86d308e603c407e415f8172057c7f9408586420814042415581ae06340aa4085a50e0c6c17c8039010a471c09c81430cba19a419090b9009a056489580d706023dd4033891520d6464c01b818d017609e40aa408586360be419092872172013401c81592256035c18081a7107a019c8358037031a02ec37d919309560aac09c91db028603f438587a5084212648ea925d23a100e601c8085064208140334085810a46bc01c90f7009a0e141bf87e30b724dcc8a685d700263fcc14481872256091c1d491c6848f2ad43748f03017a0a2c8b986472326072413b9330810b00e487b804d21723044190831d0bae0e141bf82f726e63f4c144919312a6471c1e6823d22e500e602690b920d602148a68321063a175c1c2837f05f20bdc0c3912b031a00e48d78fd3232609ec4fe89ff14020e340f0c953238d00e685c906b009a021418e82f9030e44ac0c6865d0cd20c841bf838521ee0c040f08038810b081485c90f7010a46bc1408231232645cc12392e1079a471a123c2470511021685c906b006e43dc0268301056a02140e98647095609ac8b980a7238e0c9c22c912b031a15640a181e1037a0dfc36183da8ab303542ac886e810b41ac8c990b9060202140c6912b08b3013496f41e182864a8c144408584f202ec85c803721ee035404286f90e1e03f40a1828908de4162036d14d063a116413d82f7235e3f4c8c940679e8a0136381838706360be4190818b21720c047f98031009a43dc14480d501fa1c2c23986ef00ce01b439980b9000246bc8358281046201dc8c9917303c24142026c867009a0574881404d870e0c6c17c886701e2219c751805b217244ac06b8031070e0c6c17c832103aa062c18080fd0e161ebc05c80bd20d646bc0268231050200ac8b9919303c30f740f047afa1720c04018818b2256035c3d780fc8e070e1c12783208073035405d80371eea03f4385870f260a1be404282792326191c48a91730072471a068c0d109851bc638186f09e430d544334f1d8cd21344269905102dd0fc61f887d49d5314dc55644a5894a177a741cea90a0a3a0a77bc38d0ee6387a76cc38d07693aa677b8ed9103a3aa2785c53d1e153b0629c8ec09e1b436c6664ef78a0a0e241c28f6c9db314141c283891eda142c76c8ef707123c2e29a853b15093c0629d8a8a9def14f476cc50507123b644e98539128d3b661c4850501f22a8c760c537150d262652280f913113aa61c48505149934d603b8292908f211c1da4a61803e046a52ecd3514c214dc52e4d358a7214fc69a4d7b83f6081c0154a2d9af629b41cd8a2c9d4342b45234e95a2262eca49bc671126d3a0e28483891efd2ade29d853f156d387e1c689109af70e441c68a4299d308f49cb8292984f242426f4c219842309a47ac39111e9) (q (ReplayFast.packedGroup 6 0x1fcc0c78bce8fe7131c08b8f8e8fb306d40b3476f84b60b6a0b3c8c502cd1d7e47c85490aa6367237dc92f0a41063e3b087751e864e345118b3103ca096c30083891e65059e6278c150b8e30aa057c0af189a375c6d98ccb05e20e6c29a8dbf0a0a14646d389b5024a154c3af40f59996375c6d980f50a6a14646df40f59a5e31344da80f51b4e14146df85490df903d61cd89330ede1eaa057c167015e1bec3ec87f305e220bc1cd88730ff61dd448888d1073621cc3fd877512221d8417880f50a72063c1838bcc905f19d45408bd7252214f407c8dc10a3226da3f9c6fb189e2e245178dc9107203e428c897a8fb337146228bd10736220c3ec46fb982a2e7c33a82e9252220cc0e6c5191311059e0c580af02ce227c37d88a5119e1d7407ac39b05e219d4439880d0ff61fe43ba92070ed2288c9c0832d065606a406d81cd01e91bee0da823082cf062c05784830df621cc3fd87f90eea481c3b4888d10e219d4178891106ee0cb419581a501b6073446580f515e634b207ac80d122219d43be8529179a3bfc0b340af914203d441787f3015e0e6c46cca810a7e3662057c01d11b219d4348880d0ff61dd44888529015e29ca46cca81136e21cc29e87f91b821da43d585051b511fce45080f50fe620ba468ca7d02ea36c23f9cef30fe5232e5798d309143417407ac8a1105e232c33a8117070e1a443fd8775119e4e040b881a3111e03d2467c1b52161232e45088c5905e120c33a86910ff61dd44888ef31a6220342948d2291432284452c1b50e6122862418870905f20bc446889f836a0c3a446cccd182a120c4468cbe91230b544618818911f0d840aa488da5061fe4903880d2246154c66085051979222e99b8ffc91073c4c6d648738d264a0c33a8c4e90e3313c62688471855120e4388c2b10e2120c65348719e1a0e3486d8c4e90df077c138486b92120002421c0af10851c4e2be871290d3250429f89a890ab097c820484d8286148a424c82523fa2cb412f8da2803b044400e4459899e1162421ca730a6e29ba41fc3b304ce0ad412d88c4907b132429484e6907328bc29e8c429067291429e8cc09063097c2264211842214fc29e8d8c842329d429d8a6e84030e1426f856909a613441088201005520be52288238a7e32ea410ca7f0a7236ca3feca770a7236b23f9ca5b0fd714fc68f40a9815206ea0e0c33904b105a60b481c081eb06d40d981b10b96148c07a801a8fc740e486b827b21c91f7617588928f5f3c6480247ada0d6475424691ca8f3f49dc0d1478d9b2e14dc6d9475d9b6214dc6ca474b87fa1cce7dd87dc816302c46c74731988614ec620430f861e3302397cd1f0a763492396c38d1dae1eaa387c0650821026e04d8db88e07365c29d8dbe8e032f3c29d8bc88df7330c6e18d271de6311237cc8dd1fad1ba68818fd68b73045c79044a58cca19a42524557a07a0002118d03f1b6d030e061809680030004118454f8002223a290c0011e39144e0008d7a89730004434446d8002153a228c00108a1084e000821287bf00041ef44598002415a229c00108a5112e00089068843000485d441b8002155a0e8c00103a1041600081048833000486343d3800242f21e6c0011e550e8600090c28653000482843258002106a145c001074102d600080b480570004015414b80024802072c04f0b71034623a872e816314dc6d640af8a7e14e46c540a58fd2402204dc53b1b21020e1f4878d2011017600081132191016e070813a80b3303c09d40018a2600042f98ecc803311048be400f8b062082000c0010972003c1b08458801f000422c80af0972003c1c181170515000625c800f036a12e405783d31dda02bc25c82e101360ad4000882f0c6a1fac3fe92831065000600080af09720f1c776800f00ba016c02c8347111619d400c90ef22d63fbc0ac8325028a045c94887ac8033016c05784b905c202c406890f700b601741a3888b015e12e417080b101a20c9c8b9400f801e14140a585070841003e194800f00b6020c02e84b9015e039405283c7068e0f3429082e10032227a194c00f01ca116477880af056a3efc46c40a58136039405285208107026c0418418814b14544114083801e12e41ac83cd0002039429080190a2a222a00cc0010652245c22c87ac801f003c00c809b01ca046c05280af09720b54048883110d6213444180f901060012072c0af09720dfc1b080e50517092419040e5897202bc07282490f99039604d800f09720d8405280af05aa024402d80e5106221ac42688fb1142049481c8083810623ba072c3cd0d2a200c371846d01361064079828b01c90ca628a883e851700040a481250a2a233a072c09b014a06f2057c0e50a2a02ba072c0af08c6052c25c80e506c20fb442140e588b202be76680e51dda141428c80af0972017402c800110461eb4467828b11160d6412c88df114a079484e428b8002049422540af89721b0c057837f000e0d8443840e59dda03cc76684b90032003c37481e50a3206d408d80e50df21414106828b0002208c76e83288517017402d834d1db619b414589010a72212237cc4b90032003c43946e981e612e402e805904b20d641b0800111161eb433a9293114915a6280831e8a23045c288444b897206d4225883e8ab305c470f45558c12402225cc4b90a2a026c47e45138a2a) (ReplayFast.packedGroup 6 0x9fe331907483231b0c71b89e916de342409282f104be3a341be838b036a0f6c56182b5032209fa203c2470d2220143c78d7b080e2bfc1f48c3e880f1a44402878f0ff21da43fd8b29094e2eb4614857f080e0fa44d38cb90b0e354244bc33f0bce26a237bcee91aca352c6378cb4894f3604402878f0ff21da47268b2885774a0c3fd87db0cde1fdc3058fbf1842452c82082bb18520ae412f86f6867f141419f442f98463a1c57c433f8a16179c34784cf0d0e129c3c98387125e045c1f6805d06360c841fe858f08660b9c0f2901102e2440c2818543067e08dc303842f1ee62da465f8c1b0c963aac7d644a786c2129c4978f7d1d46225a253c68f06c21b141d484cf0d0e27f41c3811709be1ba453e808124ba129c2814a7d870e404a4fec6970ff61f6c3ba920f0752133c6dd8a7d15023e240408fa11efa2934238857f1d4627f42fe4a818af6163c2c88599113e3e4253eca7d1b5a35ec7798a8080a7082c02983209d5f14ec6b045598ab229d2753cd370cea1a443fd87751d460e1c1f690110ab24462751cef31499161e17885db099a161a57ac89f06520c824fec25f13fa14f457a4dbb861a36ec26f4e8798720ae493e4b2996522c4c4b3882516ad393615c83b320d243626fbc3910fed221e33a86910fd3200437090008c63182c3f48811110e18c26efc57b0cce413c2cd4653824a194c3404793946e3ddc52687931f41371635b8eb71b7f212c55485371519212e29c853f1bdd20ee4738881109641cc41d4897907614f444b4dbb87fa1a5c3fd920f146e3dec7be8eb71ec63bcc67d4cf993ba35844128cf89903320429d8c589b6f3e746fb4833906627726d7c0f70b0d2b263058ac89b5b293c29e8cf88b0f1da4092832f038e08843a086cb0b0e132c32a4dab89961fd25dec6a50d4e0a5210bcbbd1909080e08b851109be085c1014d9b99362bec12f8c249b230584711488d947e2b2c5088a6b1e6e295235bc88d0a7e1ada543c535150d29de53b8bde98af14f454f4c1f8ce619d46354c19990a359c76c8cfc879b045c100840d081208141e640cd9df603323b3cc190ece201434a86750ce2322a60cd38d1e82307a1cfc389011e0e7a0fdc01503f645025d1cce3160e3d0c60c4add8e7e2ee45d18add1e6e2e32416c67118ad09a613485491059363e1b08cca9af728946484ccb822e0e1c1f6831b198710342048418998314ec60b4b69968e14ec5b44cbf9a0214ec66f4cb1938e379c4128cde80bb044c10581fd00b92ade39f81ed1e2e4e346114113870e05dc1908113083101761c3805d08320c6a51bcab7146d31ce654815b1a7928de518853b146d319e309909298af19cc33a8c6692af14dc29d8e4c9297255c4a54c45947614fc62c40af8bd202ba4a9c9530529030606082988407080c0a54c1194463802607c68f015d30166028a8f0a6e2aaa602c53f0a7237c2600c53f1dd2385a5fbcd3f0a7e29aa494cafb18762e64612892919452dae7428c8f16d6341c5008d7097e7317429f8a3e944f2f9429f8a2697a308340854bcf88160bdc44f4bc98d2a49c45114bbd8a7631725c4c20d11752dfe3029218965f039c4ad942901012c7e50e853714412aee29f853918a52ade29e853f18a92ace630853f14852a6e5408d749513315c29b8c7295032c7c6b7815b196129fe61a8c910b8e307a53eca390a7a31fa53bc53717e929d64888cf894e731fc538c53b18ad29be51c853f18ad28b673e8d67190a2d9c5008cfc944b35d47438b6f1a12280612f88fe937f2ef429d8bb693531a3c291400b801601624c4cc010a762f824bdcddf0a7e2a6a4abc53f137d0f16106816a87770eec1e248fd8a7214fc6f648fb91f623f24a9cf3b05312506512853f17c124a694188050f1e1fec3ba8391213a445c93e49158a6e399226bd26709ad244629d8cd491fb23f4559490783be0a52480c53b1bbd23f629f8df891f714f478048ef899e140a066c0cd1c9523860a8834691bf0cd41a648d997ce14ec60248d1808a137a467c669067a140a465ce8305350cd617a83350276038418d489f8232227a411c8231ac1231629e8a70914b154c78348a18a72275a1a9c3531155227e084802a911b2a9429b8a8888a71a24116835d0262043c229488394ca21ce29c8d5482630bf409848718a6e381a41cc107005520ce29d89bc905f14ec6ee48238a7634e23f9c2f5000e1fcc070834c90432aec875410f8416043a3f9c3290f991dbe6c9876b8a7e29ea398cfab1b7509ae04784108463280c29f8b2a831f02bc41080af0e0606d407ac0af01e9059e5bf81bc815f02bc0b3818f0e6208c494187fb0eea1dac3f9839b122205d4441876f003a26ac0b08d9b0a0a14f413547f390461dae522874711c214644a081610a0a29c2118c731015e063c0b38a8104621dac1c58a810cea14644db85af0ec222143ec8bd68ed7333454082f10a3214144db8da90d021dac3ba891102ea36d23ecc37f1d5d1cc60b3905c831f059c0c788d884d705d46d5418fa0ba120c94187fb0eea063c4888ee904d508c629e8dc0831f3ba4653416782ce02bc3ec90b125061fe49038731061e0e6c118818f22461fcc3b7c39b25061fec3ba8bcd213a3d3413381e50ede2cba3f9c39b25061fe490391230ff619bc6d7857f0fe6176a0c7d2830cde1fec6dd857f0bb6)))) (q (q (ReplayFast.packedGroup 6 0x421460b40d981e61fe43fd920f031615fc75b8ea508020ff402084df098e19540e580d902021b1c3854221805a06bc1108bc50a9a2e1a110c68f031e088401686970ff21da45c9897117da11264128ba884431a5c3fd920f035e42140168489035f1784347818f005a1cfc34b87f90ed2200437087fb0ec216b42e881af1ade38cc64689e51d0a19cc1748f17024a03ec19781cf04421d0439b91ff03ed06be016868f031e174439f86970ff6483c2d68b8f03e207ac1818401035e1122273c96115f22d444128b0c88931a5c3fc87691fba422c4d18c39065e03dc2bc800c835f00b40d7873e880310042c08598835f1a5c402878f0ff249b440087a10ff6483c387898118d2326c62d926301ee19cc64f8405254e3ad422486110c9e16040a292e31d8a06bc273470f9de63ba468b46f78a6e39aa2e8c73f0d2e1fec3b0920f10c20c1c64686511d6a316a2cdcb93210a2e2a2c3c6970ff61d84907857f0e963ada2a6c887178d129e07c8a9d14d2209452944978a722f6a244cbe5176e2e2c84a8be6803b0d845c4801c87a722fc09e82f90ba1027e49783d2805b00b404f840786ce0e1410288ba813f00b404f85e705970b544478361040a054c08c84890a9a33a2139c6870cce129c20c4123853a0a6c1658272813f00b404f82a7040a054c3c8802d054e027c0aa8119040a054c2f085e70d1e178c0c7812309120ad420344898fae081412c804300ea214c0538cb2824700b404f8155040a172c674409f805a178415382050246027a098ce4f1d6e36da091c50502621a5c28887fb07fa483c69b8e4f1d6e048a0f1c84b1519027e01682a70bc2178c34783850482179c0c78587092e166c0168205070a178415385e30bce090475685870d1e063c24b809f07be078c251870e83c7078c12d8c05066a091c34987f90ed21fec3ed920f1b8a1adc202877109121bda387c02d070a08142f082a70bc6179c1208587063e094c13985cb10a51bde6588d428b0f1a3c291865d0cce0c342c383fd0dee1d5430385df07d603b43874407848e1a4419a88050f1e0ee40c88bf71f7e101c65a47918a0a04c23aac6970ff6483c3c887551d6e30849058e888eab1d5464d4791848e4a9a3b8c2471c2a33642038c5a8def0ff428282470d261fec9078dc48b3720ec4738881080a21122c3c669061a137a016c5e1005910be33484d309a20ca418e433594de2acc217853f066a30b2217ca33147a28c42028cea866b14fc62885b7182d09fe6398b16832329b429f8d4282633ddc51b8ee91ef900b62f1802c824729fc085cc2115e500b60c8801d005a04c40c8402d832200740c8802d04fe146460f836716d61a443fd8805241e1dd43c78335111a042c09183ec866b14f460c427f8a160646016827f0d120bd41168355069a06441bf87cd0e720bd43448355045a0d241a6837f066a141417a868906aa08b41a4834d06fe0cd42dc87cd03ca0e2c7bb8fa10cde482c61486071246161a0c8c27f05ea1a241aa822d06920d341c5802d0306064409d8821003e03ac83f86910ff6483c5408ec51ae106462f38190867f27e46c28e47104a346a13fc59b067e00b483e868f0d221fec3ba842f04fe03cc08b85210a7e336c5f988a10a7236443ff8e4684ff0d8413f85d0885f21e4217853d0a42363c291459b867e0d84016907d0a0a1a443fd8775085e14ec29e852107da054c1fe81e518363812290ca55159628fc508815b15a10cfe016907d0d261fec907833f16d6166c49781170a42137c1fe8eb70dee326a2cdd07d0d261fec3ba888d0b3630ec61285c719451d5683e86f79d36101c689459b98022fda19fc02d20fa1a4c3fd87750a0a10bc29a833e885f2d9c73e8c851d02056c67e43f593ae14d44ef433f9cce356c63c8cf314022d7a0b0c92f1996148a0a9c387216900b60b0802d003a04c617a868906aa08b41a4834d0262410c97d815304b104c61aa8689045a0bd41a4910906aa0bd4344822d0692060c098810f08a60ca41ef83f50ee2177a016c16105ea1a241aa822d06920d341c585e7067e10bc1bf87cd066a1ce4882920b0fee203430392770b0e01f448585270059161e1ab8355045a1a243f983df094f10cc2ef442f867e0bd43448355045a0d241a6838b0306064402c88dd027619942bd858f01c221bc1d585d70166079494187f7101a1fec90794890b3600b42938e5683230bd43448355045a0d240c192fb0e320eac0c880ab05750cfe17a868906aa08b41a4834d067e0dfc19a85b90a0a3dda19fc2f50d120d541168349069a060c1c592fb0e320eac055819103ca0aec02c857b05b23b146ba42bb85ea1a241aa822d069a04dc3c8832883230d542eb913704b1058619f8161003a064415d8519048e1a443fc92070dee308c6418c390ade31a20c8c01d048e146434888010dc20d9c0c881111d4d064657f91ff187d058619f85e70b5a225c347818f048e1a443fd8775032210bc1bf83610d8606d4253858702c2449a2c3ca530a7e33620b0c39b2702203429489d502c23882253c7f710263efa217c2470d2220143c782bb085e091c34888050f1e101c65a8e4d1619101e34887f924da1fec3ba8ef32702352c845883d1ab1064612384070322327c6488bad080a31820c8c191036a3ed20c8c36106fe1a443fd87750eaa064461481e524b6) (q (ReplayFast.packedGroup 6 0x62c080882d0d221fe43b488010dc21e843fd87750ec2483c347856906de1cfc7a09275007a12cc049841f0b7a049409380ff13e211cc3778635156a111a2dec7f924da1fec3b084e91f7641e409f90f2812709d46f08723012647f467245698ff21da440087a102021bec08b820509be027c1fe84b301ba47e471944b39c7212cc4f5452597722f040078bc4894f25d4007896c892b25cc2c389e2864f1fec3b087f91f763d620a6cf17050a2182089c101029a044c193882d0d2220043de91250a7e31046288c59001e17a45f94327822604045198a3b147a28bc2c189f50c26290a089c4a7029a044c080882d0d220c9c24a87eb020220b42f4869110021ef429f8bf71a76003c699449590021b8429f85e9092a149459585551b29149629f88010f7a3bcc24a84e599b6003c6674327894e044c080882d0d221fec3ba832714b6280c79b8a44894f139425385251a5513962538a7a892b20143c78e0b07d22d02193c4a7020220b41938a6714be160c24a4327822605342538101105a1a4427285e90d220c9c40044e58ff61dd45078f3714a1129e080882d0d221fe4936876909ca129c6a589a32116150620f865309d613a43278f5d0d5e3602253c101105a1a443fc84a70a4b04044168691100a1e3c29f8ed919b1139671c89eb1aee12ce4128d0a894f49b43b48a69129a2b1454e841f0ca60e54567414d8d1e05342914335950e2a120a6c14d0669120661a908518590cd619a8c0e84ef1c8c62d414d822604040a68c0f04ee1204439882d0d221fec9079085133a1a443fd920f1d6e0ff4842857f1952176c26384df01e61ffc6994277981e09dc7798ee91a1109de41686910ff620143c784810a7e1f6c9078ea5080214e476283b9072609dc8a54481905a120452d8a6514ce297c2bf84959eba184c5364481905a1a443fd8481181e1a443fd920f092a25248428942892b1a443fc926d0ed21fec90784950e46174224ac5830ad62a0c20f812513ea194c27584e90c2618541c985250aba1ed42a04481a41e29e455e9085151509de15b8277089a410424a8f08864f0c9c37087bd0c12003c8048a06864f1a443fd877511190536080882d0d221fec907814d1a5635dc2728d6e829b20b434887fb241e053441686910ff249b43478ef3031e342c6828ce501ba107c09287ff07fa13a407984c709bd05364f589b109662792089c1130bd21204080882d0d221fec907868f031e053419384a70b3614fc2b4897912fa1c4c4bf4569905a44bc60b44a7942e28ec51c871314550c9e39f8a3d130244bc611414d8d1e044c0c7848106de040441686910ff21da425385bd029a0794614876717522fb45df882512e105360a684890b0e263c779899e829b1a4429f82d710061b8c40087bd0ad2160c33e821b04b20184021829304b62edc47f89691d8a0c9c0a6467d8b7e107c5ec464d8c020a74373804305b916f62de85870ba3252454c8a65104a293a2deca1f143624fc4128a18894f1a443fc87690ff61d84907873f0db2218432684a709651206089868f08a30524291414f9ada421469d41498c02081416b8385053a1afc37383a901022cbc76941138d1e044c1b786c704120404416869110061b8c3fc926d10021ef422885bd188a160c1b58c4b18762e6451f8c6b1306107c7ae8ec5225e44a407c8f110c2a3b240a4814f09023b1a2dec6910ff21da43fd87610b7a174433e8885114119f654f8a6b129e209452a45d1978a3bcc5d745bd84121a443fc88010f7a0dac2b48f1710c225ec142894a86d7160c036860906d6096c2de82b50526086c46145698cfa2f02228c82d0d2220043de873f08a2312451e8c9319362604634841f2252327c328872488a3218407985d10c9a00241fe88010f4247e43b741138d8e0824089840b081e13742284113870a3ab408981190ad11b6655f89e5110a1cfa363c68f020217d233ecef31755193656280f913d5165e78b83fd0b2e1cca2e8ca9d01f2273a2bccc8f191632340078c648a9b421462e81ab18b1139e6b68d71001e351a272c7231a7912ce39189c0895b24bc6c742038cba233a0afc6bf02bd00761bf801c813f027c497820288db1af4563437189b611b2112c0bb0449034e25680d2851b06a41b84035806a0a32228c6d908a1122633a891684270ad425941138db2084a007c67d001d041608281128203179c08042bfa41e41c42bf8eb715e22ba41fe86730849088634b87f90ed241c42738b22839722fc37441af92a23cdc4b441018bc61784347818f035e088408081cb057e323c6328673254e182c64842bf805a06bc347818f044204040e586970ff216b433a8f1709120afc4cf82851a8d0afe2d682bf100a1e3c3fc87fb0eea3cdc272898f050b00f414244e587d238d215fc95d057e2d32244cf170cea1a3c0c781cb0d2e12244cf82bf1a8d122678b81e50cea1a3c0c781cb0d2e20143c787f90ed21fec3ba836f0912451c1c6821b107d12264c78ce3057f00f43fc828585d236ba0e5c6970ff61d8490787f90afe3adc75290850b0e0ff41818fbb0caa19cc628410184421a3c0c781af0d2e20143c788030dc6200437087fb0ec2218440e82bf060e19443268101191e30d44be8285029e072c1f48af6839730d434b87fb0fb609d464887f714160e5c27241018d2e1fec40e8861241e) (ReplayFast.packedGroup 6 0x8242f4836b18d627d43098ca284c720b43488263050a0bb4575907118690bb62c1882d0d2220043de82ed083e16fc3d087fb0ec21fe44fa8615039e087c3a292d327920afc57b832f13ea107c34887f924da1fec3b08fbb084a4a242748ec71d920adc7b242ed98ca41c457842858b0620043de87fb241e2e345c98ad5083e3a9420081e903de16fc5c2821f0e821b2c26682f30fe9098e347836f105a1a4440086e10f7a1fec907826304ee0bb4142848085db0ff483c8eb718ca107c7b882cd0a450a162c187f924da20043de87fb0ec23eec3fa863305da0a1420f89f5251216fc10f874527923b247624285a41e31948428c5084ef483c2cd42638a9a15e2057c0d900c2044c080882d0d22200437087a1187231a4057826315f209dc2f48c9a84ef40243078c9e84c72274197814c815f20b4057869081b30184080882d0d221fec90780d9192620b434888010dc217a464a862f0c1632620a6c603041205cc0048feb0b16045441c40d99926322c8428c588127044c080882d0d2220043d087fb241e1bec08b809f09be0ff404980af1d6e47e463240af8ff6483c13b8c8c8127322c75b8c9280c3044c080882d0d221fec3ed809300c202bc06c8bb51a562c5469485871a4e17a4696845b194d0366080811301260184057882d0d2203640a68c0f050a17a440086e104c50a163fc87690ff61dd4500884912a9098e58185551991053641686910ff21da43fd87751362212466340d9850a371a057c09f181d01860498113020220b434887f900c2098c057849501b205342f485830d2220043de87a10a4a0c9c197c3fd23f105361318583105a3d745e18583105a1a443fc8f590992161c6aa40d98ff61f6c3ba8b19088e351c65585e908b63532057c6910ff6483c37d8117013e137c1fe8eb71ada351c2c18f5d0c2635d2030c0610bd202bc0a685830126040441686910ff21da440087bd01b2003c4fa8613067d036641686910ff61dd42e88b531e6e339a030c68f065e0dbc057814d0b06024c0898101105a1a44402878f0ff21da440087bd0f421fec3b08451083e16fc10d80d908923d0419381e507fa11140308259056a0ee2224c44912e1036634887fb0eea161c06c87ff035d11463fd87750ec2111c5a68bed1e6e2e8a223c58715b90cbe057814d0b06024c0898101105a1a443fd8775241e1bec08b809f09be0ff475b821d13ea184c512421d969a3cdc671414d815e024c0898101105a1a4410e82c30bd21a4440086e10ff20cbc223814d13da47fc4af444790021b8460591ff15c10cbe40086e1169e47fc71d42c38d221fe43b487fb0eea0e4c1108587035e20945d5422193c60534603421d8ff21da43fd920f0df6045c04f84df07fa3adc22340af8126044c080882d0d221fe43b487fb0eea1a3c057836f0e7e0884259821d0bd21fe43b489e51c662094682421d90021b8410e841f0b7a04944b091ff13e108765a891ff1c7d02be37d8117070e137c1fe84b3013e404406e81711c3e341204fc20d013d024e0898101105a1a443fc876910021ef43478389012602bc6958d291a4242344cd858308a20dbc5da82e91eb20cbc265821d08e6180416b85e909d6349c16187c488e7303c696820906d51146102809f181d02be0498113020220b434887f90d1e11440578389100a1e3c40087bd0ff61dd4416868f181e0824301809f1cfe0dbc142836b19910a165e989af050a3682228c769240e04043478dc71b4626c4092847308a21cfc36a8dd288e7373c7978dd28127044c080882d0d221fec90787f90d1e024c1318473094e17a4272858309ce107c7ae84eb0c26269a273cd47210a34ca272c82d0d221fe424ac4951781129e3478101105a1a44089809304c611cc40087bd0a4a0ba42538ebf09ca003c2648d5a89cb17446a644a7820220b434888010f7a044c04982630d1e11cc29287f9092b26840a68d4888e720043de87fb241e24bc08b820508a2080404f83fd1d6e139a131c82d0d221fe493687691346422c6a585411aed024e0898389020220b434887f924da1da440086e10f7a1fec907868f012611cc1b7826305ae17a424a858309ca129c20f89f50c2625dc275d26d0ed20494274865309921e02272c7fb0ec23d040f2864d0a45129e5f6908517b112562f484950bd220b434887f90ed20e4c412828517550e4e5f785871c61098e3478101105a1a443fd920f10021ef437087f90ed249b4089809308e60dbc3b0856904c6129c7a081e506d63ba44fc42638ad20404049882d0b0609d434887f924da1da440087bd0c9e107c092882509d216fc32984eb099208741c984e50b0627d430a861310021e843fd87db0a7615743db925504c617f424591f88c9f17447748e468ba31a4440086e1035515a608080930ad227b484a89ee8ad315a4080868f105a1a443fd920f10021ef437087f90ed249b4089809308e60dbc1428c0b0ba22f82142c7fb0ec21fe47a0828524e9174641686910ff6483c84283890ff21da440086e10c6a0ad422382090c06049a2b4c101012638ec84a8e3c88e71bec08b820508a2137c04f83fd1d6e111c239800f083e341c4f3838d0ca511ce0d58e34888f278c71888251a05024e0898389020220b434887fb0ec21a3c049860105ae11441b7873f1e820794093c295053a1f2c46140938226))) (q (ReplayFast.packedGroup 6 0x255c6f685351bf10dae29b853f155e2a547ab8aa6867f23f4545433584fe0c9e19a853d0a7237a2176cdf51b163d5c6f642c3858614fc48f42c3940a14e459d4217858614fc10b42c399a214e452342bf8ce60b3c29c8a6284ef22b41ef842080c309dc03040ff83ca2e3a030c22100c2146407f8e4e853701ec03b829a843b1d3c22640ff80c2146407f42178a6e292a07fc06101fe085c5e880ff043a00b415f4217843a03fc0308111042e0b0c2038dad14021c9c5b242c38cea1a4c3fd857f175a0ff426f8a4d098e176a10bc675043a03fc10b82c300c21ca407f4217975a085c614427f8a7e14dc29d8aa283ef0bb458f40ff84ee2f740308519043a09fc030814303ee19d434988050f1e03fc29e853f1db2334a07fc59501fe3a820fbc27f043a01840a185950316446407fcf170cea1a4c3fd876124ea00f417487f90ed21dd4500838d1c3e23fc19680db039207dc39d80fe85db14fc24b427f80c2146413f8db6858729d45008a0c84ff161c5ee42778a32018210ec0610a3234da10bc1e507fa14420a7c53712d5049e1d48f6e820b0fb4497840b0209044e08a81070835042e23782dc81b3178410486030bda049a030c0610216036408985051905036610b810b146e0184282810b029e0a141fe809f0d2e1fec90780d8829f085c10e814f02160ffc34b88050f1e09dc5cd85c7170909de13b8ec507d2445213bcd9b184a39dc65142219faa3eda10ec0610a0a17a410e414f829e085e2828060829f0184741810b029e1a5c40086e10d1e0dbc10e82090c0617842f68127056a18d410b421d80c2042c53984cf0d2e1fec3b0920f1d6e0ff426f850701e6303c842827718aa0614660414f8bc61a3c2f486970ff6483c741814f03ca3a9453f410b80c2042c2828ef31dd232fa085c10b00c214146b2853b1a79042e08580610a0a06fa085c10b013e0874110806104fe141433a86910ff61dd4161909516d23cdc65f42c3945a3ba429d8e16843b042c04f80610a0a088413f86750d221fec3ba810b0bc219d410e853b1ace21f4953427f8d1e0dbc0308e830216180c10485ed0bc2049c1ba82212436141436242218bd2042a10ec27f1a85053e1b785f10439042e0308505029e00b4110810b057f3ddc63388fa8217088490187fb241e0a141fe8eb70215088633a80610442141441142218d221fec90780611d6e0ff4142822084c70984040414f829e018413186750d2220143c782bf18420ed215fc5871d8a3ba474a42638cea1a443fd8775153619d434887fb241e3adc1fe84cf0eea1d8426f80f324ea2b645ce825f14462f1a0a7c061029e098c15f868f06de0b0c2f1850505da14ec7798cd485db39cc84a8e7485871a3c2fa8e83043a079478b8bdf0a7614145ff42bf8cea1a443fd8761241e3adc2cb8c0f210a3bcc5d042638a0e0182110c5051ef9053e0308507029e19d434885e3181e08845db85871a71088640086e10ff6483c8428d710c5e182c6ba414f8cea1a443fd920f0442053c69442219d0619d434888010f7a1fec907868f06de088469c8ea503ca0dac10e8d3e84433a0c33a869110021ef43fd920f0d1e0dbc11081e50cea30a42828eae84430dac10e8c0f0e4635c210ec2d70c02049a0d7c7cb04b102be25183248127155459c4061812617b40304093812602bc0308515035d072e8318284835f320c089c53b18b502be057809300c2145451b4101957623da057c0af01260184080882d0d221fec9078515050a0ff406cceb714e502be0308515015e024c0308101105a1a4440086e10ff61fe453980d9057e2e5456a85f10aaa2e6206cc275012604046408101105a1a443fd920f1d6e0ff4752804101261f6c3b080d903d61c4c7dd8ebf05de330462a8403091600349de844c81b3024c0308101105a1a4440086e10be206ac5cc40af81260184080882d18721a4440086e1186e06ac2f88c3a812701842f680af020220b434887fb241e024c08980d9035e072c14241af8226036404981af1045072e1fe8eb7104506be2c389be81b3044c04980af00c2040441686910ff21da43fd87611ade35dc6a580d91646098c1428ab681b3231c845868f071203640e5836f08d243da089c093015e0184080882d0d221fec3ba920f0226088410e82ed0586118c2c187f90ed21fec3ba8327035e2094197cba70a6a2e92176c117070e0a141fe8eb70ab2404210ec21d1d6e111c1fe82848443044c04980af00c204044168389021a036423182ed0d2208842c1832717b9088634887f90442161c4c442ed8d221fec90782ed07fa3adc6ee853b1c510bb634883930b060c9c5f5853b17b10a1637d93e684c70ff406e8e030a7633e2089c0931c9d03661c483cc815f018405785151ef902be0308101015e20b434887f90ed2145406c8113128e14ec4a140af8a2a02bc54b853b1505044e29f853d137503664128a4c815f14fc29e8dda81271454030c113020220b434888010dc21ef43478061012630ac6238c49181e027c1b780af15da15542f48c4a815f08242f4836b1895024e0308113020220b434888010f7a024c06c80af04c60a14617800f0bd230ea142c1010226018404980d9015e098c2f4806101b202bc080882d0d2220043de868f0dc2044c049836f04c60a14176800f12510bb657885550bd231aa142c583105a) (q (ReplayFast.packedGroup 6 0x43540698835041a17849158319028e0962069c06101ea04143f283e713b2034c29e43118a123dfa17bc0611efd0b7e2f785228493001c0df401d9c3214fc5694007803a001a10dc7ad03a72a4429c8df282b306b48964007800e145400c40d383a61eb40928de4800f0d840698159040a00641bf831b000e207c3348cc309bd034e00c85f1022e034a08ec23711c1034e1b0811d01a611240ac820d06fe086c0f283cb02823ddc7bd885f06e9086e0f28151068e086c0a08f771ef6065c1ba411d803217c408e416382c6111c2b28502823b0b7c12480190a36047216fc4ad003109a61348e650a8a38f2168c2691cf50ad671783f9172e15147244159803217c400c84ad003217cc0ac42498bce00620acc7cd0032054e2f3811d82823dfc1108f77149a22641ba40e79f4205047bf8fbf1eed034e283801986c2006205bd1390525006600e801906fe08fa01cc07d00ee1eb44664019807200641b0820502a500e600c837f06c2411c17c801906c20dfc08b83ed24ee404201ac15921dd006600c8505007100661b082dd0072142401a837f078a00642fa837f078a1f340f28039057600b449c8931127a22544924035806a142401c4035816e092401c84cf01ce04743a880b705aa0b7c04b82d110f20ad400c84bb06c20dfc92c865d006a034c48e82f707a614f217bd07710021b8431a8140823b0d8405b80e7003204720a3c2f7045d047601c84cf003a21e41bf82490bea0c8492c8421023219743338419054a1352073c87906c200e41bf80e7086611cc7c482f905ee2bd2073c0b704920dfc1b0801909760c8426e85e109d502de00c83610072007405b86eb249a17d41bf8321041621e411b837f0636007413984c90c4d02de00e801906c202dc17b831104b2039c264822e81cf006405b8361023221e420c803909761784219818f09ba120205bc109023221e401c929f08b217d200cc5ef05c20062029c68707be177a01ac05300bd006600e837f0d820d841ed862d007213841d884c9249a06f419284b7014602dc267836506461f34003835705ea1a2c75e924101e61374084847308360fcc2c983f701ce18ac95b8565046e1bfc08e814700320ebc8be9183006a46021d7c3af058e1c6c3ad91a70856467a1d7d1bd236e00d48dd40198032188c38d8fec828f1ebc7bd8ddf0fa21ee43718801028e271c94189c486cb0dfc360836109650b2e2408210855b26ac4db854913590a967ed8027090d04168f08ffb0882479201cc039054a1af41b2837f022e0fb40a981050636242433186d1036618fc3cf42a5807206d4152403986c200741bf8039047f031c24b403986fe0b2c11f86c300721f3492c8321103e198c17b86e5055a2f3c2668604855b08fc01c92590cc61b9415682590c860b44231892d047e00e492c82ad04b20ebc23187e50cc61b9432186670cba177c24083cd23b5118e1d782ad00720964168823f24b2198c372864306fe0b2c19081190cd21f3440f82f708c609c433383fb01a60f4c6df43af8aea08fa156c23f00720dfc3e686c3047a0f6c048c2ad075d00e629287d905c2082c165837f047e06e4048872b0c8a11c426e803888e308fc238820d0a2e063c2928471047e178c28b868d09cd074e0e98a9119ba2d146f9825f02ea4332273c37f047e0dcc18882cb0a4a11c440f82e103fa1f6410581b901221cac2ba8463083a1202238c00709ba083411f852506fe1f64165800726fe0b8439586e707160424037857503fa09c400e84490a2e0bd40f28637046e0d3433684e709d21eb4238876b0a821a443fd920f1d4a1ff22a0cdd71b961f1c6e144e99b2e3664274880c89cf139c1e987ad03c514f63d68e128a4b1494165823f00aa14f2224c22d089114f61bf84dd000e0c6c40f866308321b9420586048a4b08fc1bf82cb06e64dfc106837f0d8609241ed872b0c0a18a2275c481031d0ffe5aa8b8287cf1eb462f423f803a148c2f7823e85970074165423f803a148c347823f07fd0f361f383cc88c7106423144e99b32362c2a98d8889cf1f9424044e5a29e09ec8ca413382661c22266c2e10bc61302265c8db119a229c42b88411172234a00cc0191fbd132605381bc898f1a2430d444986fe0bd4344834905ea1a2446f40958ebe23e404a8dc0803300648c043e787ce1122260c61f07b512ce0b383da894f391473685531d3d125e618807502320c8224ac60b24bd12068e88f151fe50f4e8ed91d50bee464a152c01d0a4508fe28b823f0a2e1794128801d054a12041f383d3118a36721e9c36507a643ec926826523ba10ec27191d2890336f46ea89b3189636943d88cc8847f08fc2f28251003a0d9415285e50d7a0dfc24a83db249a10ec1b2837f0901125600e81668903092412a832109ba24643058f76847f08fc62b8e2c847f007435e836506fe08fc1fad49707b508fe00e82cb0bca0d9415292b7003a0f4c223843b047e0fd2239c6670b1e1644231c89f063508fe11f812521ca43cc20f8462847f309464a823f15f5118e9a38b7288a319e47ab444991ca3752223c0b3075d111606784c0884316a45e7925887ff0ffc203cacd0a7239a2152c68505ea1f3435e836506fe0a9411b88de87ff145c7d043cd9012374a176c41b07423af215fc843057e0dac19f839305da3d5c29c8a928727376429c8a8286eb) (ReplayFast.packedGroup 6 0x14ec3918d6281a7001c0e58d3a813f3fdc34a88050f1e0ed441140838bc6000a035d0491aa500ce02e8369000e000c2f18f7f1fee00cc34987fb100a3df410b8a3706ea0b0c3ba878f09263d6a019cc2114fe2bcc441401d9d9e057a001c05d06d2001c01980610006360c6508e9f0cf634642f086f120c1000e019809f000e01741b48061003a0c040198595000e0ea4106805d06d2018486a81f304a21bc48a9806b04ea000c39a92f30c06034c04187d510221dd43ed8253048242848bd825b1fd218f48fe8d1481a7018461e867b24bd01ae03090d501a6051c09987d5102e1e3c1d982b900d507ce2f08032828f01846bf8c3d020a182c33d8784827b37446cb84751b6504ce0308c9706c22dd41ca8ee0810701841b08edf167e325a035cb750c1e020a02fd14b1d8900ce003805d06d204f403086f121aa00cc74c8e9319423a7c68c85831ece19dc63b88110bb614ac7364033800e01741b4806121aa0ea409e86f104a2017c21f83670602051c13a820522a601ac0198d8680d704f4003806100ba0da437883a921aa09441b3805f028e08148a98275087e0c040f9803384a6090412b91b522f63ffc15e8033026601aa0f9c369000e0c046bf8d791ae619dc3f8825304ae46d40f98ffe828f01840a34083847e020c57e423f872a0fc20a3c14713ee360c6508d190a0e1cb47224147a1aa051c5c183b71b0d051e86a8147047e1b7464b8b7505e20ae493e8ee30f121dd41bc85291cc508fe6878b110c1e1f5427f9008828f35e46b98c3d164e32dc30787d50b760bc440888150eea1b847de8376827b179c02f410580c235fc61e8b2702b632da069c0611706347474f8d87194a13d448140d18a2a3dfa04eca570a7e337202fc05d06d217d402e8257027a034c0828205070e051c18f865d00ba0d9c04e8505000e0da417c866710520ff4120879f011e017c2ef86070ae2018486a83a9266647b4253823f1d163a7473880d11c3108fe636925e828f045c08240d3827a04141c3805d049a045c18f82f901a504f6142810480ff01fc0a28fa2820b027402e836706d2001c1268241047e0c3408288a902d10416082850521aa04f41c28146827b0c7c32e86670bbe02a41e0410587524354388850501ea137c269813d080e0c4c2e482f7020a31b418c43138cb602a4252430d800e018211fc05d049a0274003836906ce0c34189850509ba22fc1d480f500c24354388831705ee041411f8c6d092a101a18cc105092a08fa18bc5c30b9a44fa11fc23f13ed0bde87e8fc3088243fa139ca410a7e317a0a3c2c3180a0edc52e41059c9227ec0928ca4813b01741b4809d0be9034e1c3810501a5027602e8369000e0dfc02e8241049a001c1b38ead013a051c08b8511125e05bc32e866704e6017c047879e84e7177c45481c2828f01741b4800705ed027602e824d0482001c1b4836705ee03d404e81170a2205bc173865d0cce37fc34b88010f421fec3ba901102e20ff41bc8cbf241a104c221409d822e148c37490d5022e05bc32e8511125e3ab404e8273020b013c3cf409d8c0e02744778543079e0d94065ccbf0a76350c1c68c60813318ac324405d813201741c380070a32147c17b4099813217c408283fd0196051c04c8007075217bc2f4890909f20c5c23283188637112c18e43198a0a04f401a831a820b032c003805d070e0fb405181688197137418b814700ba145c00386a9070e026428a85e901ea04641d486a700c24354065850501560412065c0cb04aa447c03a4317800e01741c381be8437012403a41478bc6026604c851b000e0ea40a3832082ab01845c180611d3a34746c38f371949051e2f38098815702a421d4099875e145c0aa80070bca02642f080f481330264127800700ba0ebc2f283850156026418b81fd041a082c28c80010a0a242402e8317041607f400083fd041a07941c38007028d02ae03080ab015a0dca04cc3af0bca001c04c821b009222da10dc06121aa0ea426e8505063a146417c813d0631026602e83af0bca001c1f380990a020c7204cc385070e04642ba80610132086a1f3c3af0a0a001c2f2806121aa0ea403e87e50a3204141f383ed885e137a1f3c06121aa0ea406591c6820b15d408243d387a60e6c1ca8ca887a7305c1c88c2c875f001c02e8387075e147c0df43af800e01741bfc38705ed09a628581be84931074921903082ab0944003806107520922069c2f904d10176069904701a60554497805c86e7189c1b9415586fe034c0aa82f9002e09a21bfc11701a50dce03d83a9126221b445e893d1272435440541f980c243520fac65b0cb20fea001c1f5000607e21b2cd011ad60e3464442d18c7249a2134d2770fbd06be13482d082a702240d740d381a614640a9436180c21bc474b8d791d96325a0a9c0d302a6147c7bf415381a6044445d820d03ca142c123837307fa306c7bd40d381a617c4069851b0a2a054a11fcca1024a3912069c23f01a506ee05181ba86af12fc240432184a20184124d0d50de24722069c0d302aa001c124851709ba02a42ba85cb00c24d7410d431b80c22762069c249000e141428b80d306420c6c1b981e5041a0be41fe8147827a0ea40a390d5063300d44ec4147848e306c35b40d38492145c28280070752042426e88bf0152128c2ba818726fe15dc84b806104de))))) (q (q (q (ReplayFast.packedGroup 6 0x32e06582d50282178434b87fb0fb6380472783752232184c2c18eb30231052600981150f3d05060da85e10281040e1eb83c3010212aa065c5e102821a3c06581b502061a9434f88e3029216ac332858b09be3e6408a810705d905260d8869f081e102c1d085a31d7a148a081c103028206d41c183db0716051e7278e01104e0dd20a0c0c5026b17a434b88010dc205047d090011eed031628284270bd2031460240998992493425b809882070d6406540d987120b540d880d88197032c081822082672e2c29d8b908197040c06580610e3a096c33a86930ff61dd460891188197040c06580610706000c33a8bdd05d21a4c3e187fb1c9e446407987610eea04647728171202217847dd8ebf06e904668228fb882230b5413041098dee3852081c0cb036a0182004c17302260022064c0c905390346301829c8197040c03080cb0bd203440a0410380c2032c2f0871d0bd2034412d8fa100da23ea068c2d50bc2180c75d910104a2098a065c5e9019605043c980cb8006032c0688be518ba2a3c244851913850346065907d0d221fec3ba853f0a41032e2f080ca81873c143fc920701a2078c1c980c315263c3c54240c38a72146406140d19e0a200437085370a7e2aa48008aae819714547fb8505018b210c06281e3067e3fe41c940c58a7e14dc9538aa70c122aa2061cc5317b612244dc40ab94aa14fc66d4097968e350c70785551c29001e04b8ecf000d020e582853f13fd01761f7801c806700840118592803b49041224007818603143244003803a00cc343800700060d5417a822d06920174884801d05ea001c3438355045a0d247a78183026e046422c405d800e0074019868700060bd41aa822d0692060c09a88670bae06ec15d4033803a179400e80070066000c17a8689045a131c88481830756114c05982b1010500ce02e803302c205d402ec5190006001c00e868905ea00cc11683491e9e060c2f0882121d6016c2c8801f0026052200ec033003a16e402e409d846a04cc03a402d814601d200ec01d005a1414188401d8066017400e8685013a0bd4084811121d608dc019805d003a1a1404e811105ea04248758227023217bc0b586a30be6092412184dd0a2e12ec165401d805a0344003802d003a0274088803300ba0a9c0bb810906520bd426e80ab046e43aa055c0ab020607d200ec0cb0be202740888523000e00cc02e80cb02d61aa400e8168820702a49ae40cb806602740168103019637fa081c05d02d61aa408c8109005a0a9c0bb841b02bd0276019805d05ea001c94385d70d4607f4106820b02061a1411b834922120272081c03300ba175c9438197005a0a9c0bb820d041607f435182f5000202741fe866d0be21adc42181e502aa1f243d9814702061e8c1b58e0c832f001c019805d0bae08342fa85150a3a06fa0bbc931109e22f443688f11172243a0bac02d1efd057e26e85aa82af074c29f8ea882ab167c5bd857d1d1d052628a886a828f379429b8e24821f1ab41f7859282073a3c72087a31df900b601682a7000500b60168003078a1aa410682f506aa175c00381490b563fac32c858b028e043c081802b2212055c1a54147805a08340018355078a1aa40a48feb0b5617b42f485d705ea05dc2c581190212051a0a4c02d041a000c1aa84dd0bad051e44f85892486028c265807506ad0416026908e805b00b42f1810482671c641a4401d85c60072082c0030066041428288ab000e04867bb8f7d0b8e2932082c0070066000c21381050d2220043de87fb241e22ac01685f10d6e0afc3b78133024234f2099c53f0e462b12090ce151bc216dc66c410591563ddc7d081050c260dd208fc2b308c10416213868f0d221fe49038a4d1c0229741c886b281eb120442140e78d4e08f432440d38b761f4c0cb402d805a000c01988ab000e1a3c0698c0514ba0b0c15c850501cd034e21386911002301452e82c30dc247fa065c5150be9027e402878f07d1027621780011412499c18d40838bce1292019c3550007000c2f48007006601741b481f8806700cc00380030292032c003805d06d2020c68e8e8b1706055474e8e190ef21f3c4518e70810701741b480cb0106317c1b4853718f5020e01980830316034c04f856b013a0bc433d83b51dee1bf4830878b0a52126c3b687ab065a047c146409d80ba0da40658cdd0a6e33d2041c05d06d2032c13980d3013e01741b480cb006615ac04e80f5159a284c0418ac081eb0ed477b878b02ea1db43d585051c49034e04f80cb00ba0d9c1b4899712ca26144f9877302b5032e001809f0bc6032c5798c990aa24a5a065c847013f00cc00180070292001c02e8369061a30f465b8d8706ce269401981050eee1db43d585051a9d020e178867b02b6097c3bb87790ef61e1c3f8876d0f9e205c15b86170d020cb4226927f0242149c8254033800e027c001803312b6096c02e8369000e020c0658cff190e034c6b440cb8106000c019895b04b6001c06580f51a0223fc64440f5800e000c019895b04b6020c42380cb9ad632bc619866f1791020e02e83690196020a069c77323f9032e0038ec51a6d00ce0038033013f027c1b28c1d206d027e065853b07a500ce02e8369006637fa041c53b0a6a37ca019c0330be2000a019c05d06d2001c0418ff7006603d404f8ec50d2a1fec907800701a6) (ReplayFast.packedGroup 6 0x17d43168f49058a4b7c0038281041a0d1c02d8230841b0d641d88229046e02d4041848f044a0a3410691452362417c13d83fe851b0d1402c420d82b20832112d19510c60ffa106c8f3044a41320cbc52301db145c1ac86850bde179435e83b1041a0e940cb8205066a48640d980b5050a01641a6828d04ea0b5412c829109760a04247856301da056495a91ae8527158c12883cd012a4772146c5ef0c090a1603a816511a1065e10683590d0a06442f786bd067208dc11e833503762dfc1498197011e155a13ecff5236202f413e427f890218841e6809509ca41ba106c359041a0cd213ec41523624654169914e84e70e041e380c18182254a133c5130525098e30182090e3a4e5c448425b84a209820afc15f15a1019e0338954849317ac0ab42458b46044a120c6850a120644102823f843222c47b4404d819a3b42002c005009a09f4851423589e20d0a119c2a107d508c61a3893b184e04ea10eca1301f2259202cc05924ce04ea106c6bd070608cc1054065822a019426f420ba14e3fc2102c68504071994334882083f310143d1872281c30bf407081f883fb20dc80441fb966e07b45eb41f9845a3d3a0fac051043107ce3378f2683c701ec03b82988397023c0a441bba1da4e5c1a441a9a1da08b43448749213e04ea0d2c3a50169065e0cd814680e701ec69a4057811e081c039840d022a015a0c8c02505f6089c8754189852a4e5c12c4133800604ca0bec6c1105505660be8159219d05f60d281a921f104ce0cb8e010312064413a81330a7614d4629817d19a10646099853b17162e840c8874682fb4a0c3fc87690ff61dd4337839b19de072a099c133032e06240be81bb03564a0c3fc87690ff61dd413a8c8319f60e6c0e5c7131116099a0ddce511bf905f60cb813325062004370818904ea300c8008c0317224a0c3fc87690ff61dd43378ba707360bc40be41ab8fd24a0a0c8c5490a762f6a0c4c19702b72f748388118826705dc36082e1026618044158f1f03560202099c1970266056c33a88d9032241c46778b1282b706245cd41338be216540cb8c0f039604cc2f18ec325061fec3ba866f02b63bfc677871316e1056e39f815b1e8d04ce94187fb0ec204cc0dd938c83974a0c3fd920f065e3bfc5869085160906ee2ca8133227a14ec77f8aee8357098422385e321cd065e0da8176832341c45be4189a0e22bfa0beca2311324cdc1954177800602240fb41298d5a22c2044c0ff0107020c0444121845a164a041c00301060484094817717ce2a4c66f82eb02fa19cc2828de682fb4a4407c8f8c82ef04a40419283100a1e3c3fd87f90cde05f429c817721be33420beca8d143a318c5234177976e32a46e480f90a3226720bac5c7174105a6177821c825305a429f8217025205d45d686730cde3ddc2828aa082eb171c5674169810614fc0c88a690cde2eb4094c40504fe1454421408381060ec40be832681973ad4061c689045a181c94e8442810714640418089818a1ada041c0830186031434780cb0a2a0222065c0cb025241c45a3853f142904a606187cd025104d630789f48197030c3e681f681130d6436182d508aa06e40448fcb04b1022616a808900ea0a4c00a90ec8107031435b813501861f3428285e301961454213808302d216ba041ceff046205d45a08713010505d694187fb241e3bfc29f8723141d04d606187cd0a0a032c28a812917e219cc34885e302d21fea065c2e106b21b0c30082db070211540dc81fb21d9030e28c80c50d6e032c06281350a0a000c0614173800607da09ac17320fa1a443fd920f0ec205d475b81770a2a04d20bbc9c318ba2214547417593e22b2c4428c9a82e7000c5134135880a303a094d2830ff60b0c2ec81f682130a8421c84870961032e2f180c5026a0b6c0b986071fee06dc1c082e10d22032c1c5812881971fec3ba8761241e200412d86010006482c06581090f8a099c68b4129855606dc30081b9200604a20b9c5750f7d039e35480e682e314d4760416b820e0dc20b0c0030e0d051e11b8ce8826b03140a385f102c2000c09a4169a41e05aa0b0cf7b1fee1a443fd920f02d205820a3c0c50a2a000c35b8ff70d221fec907814702d705ac2ec816082d72f9c606872317ad05a67fb86910ff6000c0b4416196ee058459b41698bb23db20b0c723168d042600181091819051e16186b71dfe07da09acf7b05863bfc7b6410980062f9c3918f4a819727a45618c09110a3242062c5e1001100e62408038812f173c10140098196002488c81471a6e0e4470040098a2a03142f480cb012e180c1c4829b00120ff428284270d2620043fc87a10f7a1b84903926d026a04240b0817302d105867218dd323f23a42084c0cb084e1a4c40087bd0ff2481c9368109026b109c0b59081026a058429b8db11cc23d5c71141619c7e399c4528d7c812f17a40658505084e1a4c40087bd0dc205c404b8109884e1a4c3fc926d10021b848008160812f042404b8173835624520b0d08902c218bc29b818882e3420c0b585371b62388c7308f571ccd05ae6f18e171c2236547ab8e0a826b339c6868cc91cf233ca062c1350a2a03120b4cde71c1e003c6cc41619c1237bc73c8de082bf304c4fc912f1a35044e332811309bd055639f8ae708b62eca065c5ed019504a604081b902510506207840b05d9)) (q (ReplayFast.packedGroup 6 0x81403c828b041a00fa034c09521320354106917107ca124401782050f2a1e64a52924708fa04b41ce812b1df20c8c8ba911d22d601e4145803f884622ba018d0dd22de08348b88095213200bc7ec8031007e02840348428814300fc04a90991fb200c401d90dd01aa08348b8916f07ca1244017843f22e602840c09175035a0e743868717038a529423e88af291e02f405c916720a60a0c7e94181840a08a201fd0dd22de1384271917528ae45ca01dc0952132437406a820d22e245bc248802f22e606048b6848d20a61fb47ec88b3033a45d42b9803b09c248ca01dc03f007601a63cc879d248e1bcc03490f4830343748b9916f033e414c0c08212845315cc86041818172025484c80d5041a45c4248802f040a11742ba90c1030245d40d6948e833f45cc79e83a3033e11742ba8228842711947ec420da6d245ca0b6c57502da11ac1188522833b0e74271871f0f3a00ea0c0c2050fde43042d9415f8006046a04ac21322e600bc10284dd02be1fbc8609175087a22cc04a850b0559057e28e8507005e158c4e49174805f45cc0a182050aea06f40c591730aea3cf41208193033a447426e916d0c8a11a4106905303023f6401780b922e6081491684c322ea12740af4241a2e606047ec9099028a43748bc838303023f6484c814521ba083496081a28473000c004813e830345cc0a1818108d610f42ba80e3046315d42f784ba841b084c106819f22e63cf411282298c8a12ea112c46922e5084e2ba9172841b45cc0a182050c31082e025819b062a006492b415f82be45c2102c0cf22e5080e1ac8383036606941ed420184be182c1bb84570ef6192c40b877c83b306c403a41d18bca17bc2368251022106e614e825504a60b720d7c111030506a608b8200834f398c29b8e0c832f000c39f415f87c2123423c86f5010d041625080b4800b00140824153802a24aa06cc5e10e3a1e9c16a820901b2054a0aac38b08d905461748395101d03c6341856e80ff01fc0784109819a3c5a03fc1091b3e17a40848d9f0bd636946d48da700fe1c546d0411d84120312084c07f1b4236a465e8109028e04746d2414787220fc208ecda9197a04242e385ef1b4d042665e82eb00fe16546d4900b1b4234840848da7031e1a4c84e8eff0ff620040f28b2d06b21dd437083811f8236947aa833705b5042608e85ef1b4a0db40848da2823b32f403f8da107022cb408cc1ed271a1d943dc8806821301fc6d08da90d7a402c31881a71b1102962ec80a481e3000c5e540cd83ca031203fc5e51b4e368c6d4928310021b842f190011b4900b6008802c80df1a4c94186711b99019e32c86670472448202dc4b909bd0166099806080a308cc21c404d8a4617940268523040a00240288523050a1c6410540518012013429180510bde019c02d84dd0976016202dc68500b60e2437c834d1ca63f5a02dc24100b5019e00481be80b7096497d820a80a310ec05983ab0415013616f804d0012148c121823d046e06fc0288685044e04540a582290b9602da028c3890df212ec1448050809b08b42fa8685048601343348437097608b426c805989020a4a028c563097627248ec404d845a17d400483350452089c1368237047a090c02884dd009901462fa86850976137c83c869b2172094430284bb075601641ea8051238e01fc69b8b6907224462028c4bb00ce46bc109906a809b158c12890a50336327421d827e8013001c2f680070bd20d64026800704c601442f08009084e0d640f2820f0b5206d40e880f3023a1a441c587fb0ec21f6c185873f10ea057c0aa8c0c809b01340034051800e01340da8249000d01362f58522800f000428a80068003001c23780070bce0004003804d06b201bc8ab83c706b22382026c23d0003001c2f98359000209640f28051074a10fc0379157009a016c9b881b3033602d42b1848f02b2042415a81af01e2109c7ad80cd010a3422084cff5236241b405e8758809b0794026406f8cb6080a026c1bd019e3dfc2b191d9035e3d6c0264057a0e22362000c05106820ce400383cb0002015c2e5814680af17c45bf84db0a8e19aa000c05107960d0419c8227074a001c2f9835900de486408480570296000433584090b2504262f8860480df0ec49268265064a051c32385f1046e13dc9ae8083056a09f2028c00706b201bc49d8051068d01be003810906b201bc1258229053e08dc8ab881903364934192410986b201bc1258227047e455c9bf82290212064c0c581b3016a191c234848f0502046483388630fc63f4442841098be608dc076c0831efd01be09d80eb00a305448ab400b895e0762003c00b045a065c1ac81b9041a0d6400383c700161a240c8822d032e06e42d6825900a206a41038275074a02d424781b50d860ec42b88575051e0a0496f806f02b2464c9fd92b522cd01be0a8806f12120742028c3590432246c00980510211002e0cb83590372002c076820da49601d40248013021304ec2c284de81db065c00383a5037202d40768359078e002c1df82590bea12d40da85710dce1cf431b8129041a161408484de841b1ce4037400b800e0f1c0cb81b9036a03b41ac85710aea17d4316873d093e4adc14092df0419001e0cb83590ae215d40038689045a002c3a4400781da001c17085f4800f065c361835908aa06d40dc80ed053e) (q (ReplayFast.packedGroup 6 0x1a2c09b90ed06a10156741800b005200ac28484cf0bea180416b8295053a010c02a82dd09be0d641e48081217e06ba02ac68b099e3af40ef859307de137a025c68b021e3af2014c02b0a1200a430085f5045a012c0158029099e002c35088ad0a0a142479f80551d7a18042278067008a095c01680e100a5019e25d8067039a094c01c84b90421019e03984b901d9012e01580290a12012a02ac4cf001600ac01486a10a124914025c6010be9010620e81db0ba6164a014ce830052005402540298056002c34584cf00823af4014805503b6048202ac0550d16002c1a880411d7a16740148e830a0a00ac28484cf0d560eec362806703be01ea033c5e30b2500a600580411d7a0154741868b00521aac033859d06a20eec876807ba5f62ef2033c0410016015475e85050a123a0c355939700ce2ef2020c0551d06032426e8505064613843a6879b0e86010403d802907ba048c0cc8721025e036c38b86cb038e07243a993970efd01ee16e84cf00f601f491e837b010101f634584cf0a06344492e8081267205e43cb407b8e860b74345832309c216b403d850324ba020419993710ea61c840e3915080f7197c34584f3247a020419982c90bbd0156741820d022a032402a82531d06082c14e4055826e3a0c14d802b0a12002c26782dd04ee17d416b8188805700ac2828e8300aa142477783590bd21b1202ac5ed001600ac75e858d0c063a0c267820900aa103c26f804b8096048a02ac00b00563af42c58e830c06082414d82ed0a0a04dc28580c90a123bbc02a806780ce081202ac60304120622015c6031d06197c10a85070a1600ac16e8209019100ae2f0802b010217a4129825a8057180c78d400b80163a0c015804f0292002c01580550a0a1424076402b8016141426784df022a0cd2005c5050016142c85b8509001601f4300807b0a16141c8528603014e189c2fa82fb05fa00ac219809700a5029e005850b214a159203ec00b0cc6029c90d82688017198c05383590016486c28584c9196609cc22a400b80f60bec17e802b014e0bd4741850b0016046c926822507d61594794400b85aa01ec17d81b30a0e18043318e83014e0d6403e850905fa00ac333868b099e0f6c1a18339074a02d42188f29001617d203ec6670c0601ec17e866302821eea03dce8300f61414086871d1d061414056810d11121114284802305ea133c283841109be03cc03bc07d00ee0b541ac80730f5a079447888e91d6221da053c5050d4a3a0c05383a103c60f6408640a78d4a198c741850b014e0f4405484c919660302054c6630d4a029c31483d10a1602a4283816b03860d1c9cb82371779070e36084bb07621a9417e8e83067a00bc3cf8e5303860c8c8c9912b08ee471a0e1c287112105ae05486a50cc6029c1e882fb004618a4333868b1d06133c0cd829922724e5c059834709f64d740b540a78a161a9474181bf0386066c05341c38a1606fc3528e831fae2324053c1c30d9a029c0fe40a98d4a0bec74183d70a1609340df81230b9602a47eb410d821a119a064c043019201d2112c33b06620fd2109c107041b141419a4067877a019a102c2d70d8906a60d48bdc83fb32cc14c41e7846610d20ecd0d5238d07361298480839719cc5ab41ad800600f2005c0ad07be002a0d4d38d2231067e752873e815f24bc0d440a9815e0654054419d8bb21e241f4418d80060dba0c0c18110021b840c68995133240044c9418d8bd2263c4c981810ff6483c2f88095210a262a0c0c9992506265a0b6c35f0006142428d804c825b17bc3ae40d18bd602c204ac9b1012a145c8484095812a03443ae85e910d226d405889b7250641c440089550712180416b85e30f8a184c4d740d1936a06ac4db409d8712072a023c047013901b6058812d0bd6053c3c680d10bd2047403640d18f1a4a0c3fd876101a203140f2909d039a0c2a068c5e9023a05b42f085e90eba0344037416d823a1d741c186c306b201b42f083cd10f503463fd876102ba33346538b03057203442f08cc482bb03349c6414f8e0604f62f4811d00da178494188010dc21d741e6862e80db1d746668b371ba6178412f806d1b9904b60588c4f025a313406281e5213a3052096cc410a76145c621412b86b21152042c085223103f633f860f072a07f206ac03d20021cfa068c60f1f8902be0ca80ae8173146c28a8dfe8143079404140958006022e0a7896e810f374409e8f671bad01e6835912b031a42e2034cb430c262d0201fcbad0e7d00f683d8bf8807700a400b8218806f0e4490540319d060342017c22522e600bc10285750fdd00be79e9173005e057410285751dd615d4322855e805f00c401784e102da45ca017c0310076025484c90dd01aa08348b8916f07ca12440348429007e1c5ca5292cb074e11f401791750a62447401e818b032a414c01b80870176022c365916704ea071412e8fd322c500f621f90e1030d00be8b7820d22e2437401d8069007e1c5ca5283a7085200c4127913b005e14bc88e402f841a45c404a909901aa0f9401e86cb087e081403c898d012a426401e8b4b259600bc0c5819501fa414c0f3808a80f349dc96f801303b100fe106917122de437401d83e5092200c404a909901aa00bc096839d02563be41919175223a45ac127913b007a00fc23e87a90d9e07242119162807f) (ReplayFast.packedGroup 6 0x397401884051be9010e732800317fa1a5c402878f0086357c1f48b63023a39743898cf68067000c5fe868f18fa00cc78b80cd1cb9010e01d81b71c0100ee01a803b1ce2000c16786950ff61d845fe80431cba03140f2938d19ed010e0018bfd13b6010c07b80fb007639c416786950ff6483c6fa8b8f0e461014842840103d6399436785e30fc239bc95380df09321872021c03b1ce2000c16786950ff6483c5fe885d2522079432880c51cba3ad46fa4041897643da01dc517006b3e5472a403380b239c2018cc7d0a3e39c48388b630016389c6758e6a804b000c012402b810a2f72014c7fb0d2d00960058006802b147c00440138006015c0018eff17b900160a185ef0bd217c42f180050026005401283831eaa06d416e82e1028605f442680e3025207040254025802a050c2f780050be2009442684cf0026137c2f485f10bc6004c16e84d7030e1324005826f249a0b840de8325019e04a40418079005100960a185f10bc6001400a82dd0bd214142ba800900a20044011841101e900562f785e91e62050c00280130bc6005401285750511009616e82390272499c07484fc802b050c00a84c90bde001400985e30be217a417083b10c5a148c267802b07020efc26f80e5004a0964356822e804b050c92684cf09be0d3c16e8237007608fc2d2802f004a07140ea84ed030e13f40ac9489006a00c485490e9028a3f9a018c031017602f47d44031858e1d6c3ab8ae30f4a018c0f0402b82ce3d5200bc25903b6130200ac1430bde001400982dd0bc617c42f482e10d8206d41c180e302fa1ab409484c08027004c2f485f1031e00541df82dd0bc60b8431486450c02005c0488258802f0b7401d81f50252075c0ea84ef090100562f185f10bd20b847aa823b0706054c0fa8259045e02cc15786db01cd004e16e85e30be20b843608013053e486400a80090a0a026200ac01114c1004e16e85e9002618a430081f50042075c0ea8ebd0011004e2e582e104b20ce41a083bf07160b742f185f10bd21b041688645044e0b7426e84db0cd6151c0198f250082080c25887ad0902150c6cb880d1b31001612785f10286010c49080c700ea00541388165249617bc2f48013031e0b8400b8083005200145728b4516da087420290b2800b218c00280f9176100a65668a131fc2295a00bd24b00a5004e2f88243049e178c2f48029002a004c00b8049008a01c42c98031009e18ec254804300921eb4022802b00a706d4071404f85c2013c7aa829f1dd612d41cc404f805a0b841308009077e08d434580b3008600b42c2804f00a61d443d6879f0055014e2e080e2809f488408285028063093c2f8804312420b84014801504e201c401682430062069408f834680630b842f885e30052012400b8043049e1b0431d86371e461eb48738f55070600ae04181d28053031c03a4027841a0076741850b004e00a42828fd7001600ac06c80271d0600a42838019003a1a1c0d1850b099e019426f88290a0a002c03e890907920fac09c88ef0592014c16a8279120900ae2838019003a1a1c0138e830052068c04684cf09be0194285800b098a17841e48081120900760138e830052068c04685070a16133c26f85091f5e007401584c507ae040c040882b0be900ae00e800b01b200a42678507003a137c232850905ba0172014c5050056045c0798509001600a41d4817d009e180c6ff81330d2e20043708031103a4462018c0d5181100a626e8e830a0e009c26780650056045c0838509001600c40be82d503361b24014800b099e1a1c22c82ff218a077c133404f8056009c74184cf00ca045c083800b00aa019c16a804e80cf1b241ef40558a0e00ac0be84dd0a12002c3648028809f002c74184cf0d0e3e2417f81d5120d00c626e85050a0e142c925811701e61424005818d00c243548e08fef006211048e391c3019e1fba018cd2f1bae31340a88bd48057142428585070016133c282802b031a018486a81268057195c0d9924b0056058c152808080571fbc22f4029829a17d2013c027020e49da013c029004e49da014c507003a133c26f82d5013a104410481950061007600585070a120184285818d0a0a429485b84b7075a0762005c5070a1600a40158509009e0154005801d00bb05f42fa401d86b2416416e400b80520934267868b001600ac014804f0a16011c02e8ebd0a1200741fb857b03ca3a0c12782370bea19141a48481071602c416c8087034d0156027850b005200ac005868b099e01540338ebd00ba000c2a384de80cf1a2c1268047808e0b7202ac04f0a160064282805506b22ac416e40558a1600a4015800b0d16133c75e805d0a8e006a027c029040e133c005804f115a1a2c01492410a1600ac28485050822137c07982130a9e490c05184bd02be24bc03b8fe2809f00a4127824d05b900a62858507005200ac74184cf009e1a8426f81b900aa0f240c1808080ab1a8416a829d00860f2416e83c30101013e02a80290056002c34584cf115a019c35284df0822013c03d82d502560e9405b407b8052133c26f800b00aa22b40158411009e141434590b70d9a02da033c0550016133c45680290056142403388cb00f601f613584de80f7141407640679d060a6c02a800b1d7a1714267891300ce116403d90ed0d164e6203dce830052133c5f1829c80cf)))) (q (q (ReplayFast.packedGroup 6 0x474024803100da1a5c40086e100ee000c8008bf880ef065c036c03504ea012402686970ff61f6c3b0920f0ff200c4337806d1ab6399c72c8b8f0afe3adc0f883fd1be23eec2e38403091605a432a406d80da33c402481ab006101b60248031009a1a5c40086e10b8e40046ac40358092013401a807d00da01dc58d8b5d0062182c01b8b0880ef012402690711aaa01dc72b406d80fe00c401a80490d2e1fec3b0807d271a33c47df80490d2e1fec3b0807d271a0c0401a8b09057201b203fc0cd009101f601a8049009a000c5dd873f15be01de15c8fbf006100d601a800317f100d60248301006a033402486970ff61d8403b407b800214545ee4077a71a33ca036c04d17764e34656404d80da0134019807700f306d4725407780da3e74026c033036a000c5ee911900da012434b87fb241e1fe4018866f1c9e0134098402583620092036c0490062000c03680c503ca446484e8bdc80db06d4019404f880a010a024c031009e02e4000806d0f6601dc02481a680ef00cc00e8e2508a239a2024c0b91be6012472d8001080a178c73686ed1cd101b60008df30092396c3e487e70e46069c2f18e6d200239a2027c04f008637fa027cdf30092396c202800317f62d840f6853319e9012673480490bd239b2024c0490bc2069c0198dff003a14540188e250002003c8038fc0809300cc5b085e91cda33d40188e6900062fec1758201072235740da8dfe80670124019804f0a322512027c53f0066012428c89b88067012401980438a2a0002019c04f02ae00cc0b980f9009215ac17280a110b900ce019804f155a000c51085e101122a92019c04f00da2a545568aa700660c8c20f80490ad60b9434a88010f7a1fec3b0920f000628840218aa50afa3ad449b81cf043e1b5c3a040438bd22aac0078aa88067000c5108043006501b62828048809f145c024404d8afe2ae201dc03b19e5012678582a28087042451a403382ee00ca000c07d0001005600180088003010c2f2809b00f6013c00a804300022c0c02485170bf501261158147036a2c52000c60f0c5a16b400080430092210c1c486ab04a23e147bc835f00860744241404980861af435d830f028e1cba00ac04d00921d7400a804300da1c140f682e705d63054342835f01a5013600190868097145c5ee4015809a0054058800300ee1d7481d804b0db901de00180430a3e025402b903b1769013602180fd0259000603e80030e02000403c86a900861a8402680b11f8e1d743528eef00ee021c29d808d166a2cc4287851900da01fc0428094811b01dc35486a1009a02c40218fc70eba0ae40368f510a2e1cc2043c0770d521a94350804d01623bbc0218fc70eba364c59582b91ea201b203bc6a900861a8402680b11f8e1d743528eef166e374c15c80771f4e333203bc06d009b010c096804d00ee2cdc000819d1a6101de00080771a3e01dc0268b2b03da364c0ee8cba80ef010c09680870a76013402185e5011a01dc30780a480ef01dc021408d8bba010a043c53b0002010c28b8d24809b01f4398807d216201f4043804d1b1a1aa402186a10d721d74284807f1592205c3c790df061d0136043859500fa14ec46b86a900861a8435c875d0602142403f851f012a0214621835f009902160928084810f000403c4085a01a42ac36a40018002422203ec517008501de28b8db88003000402740498bde010a000c00100f500562f580428003010c0688001002a006402185e5188e2f4c33d82e9112612540aa8b32802b16543168043002a0e2c2368604802b19dc24a4001802a010c00c88430a12180c35081b1036a238c00040158086006435085090092215c00a40498092010c2f2835b0a12402c2f580b1009e0f8c00c86a90d4a01dc42f81ed0e7e2e7c31887db10a901de02185eb0162179400c8dc7198a1f745e9404f825a010a024c04301a200645eb8dd3199a1f7459b40438f1a000c027807d016201640218bd70e7e1a5c40086e1200201dc3ae40438f1a01f405880590d2e2004370804f010a146404a804300921d748008d2b0b8e331a042c0b1171e079404180b10d2e1fec9078dd31d6e0ff42bf8003171e07ec3b087f9003a3eec03f86730c66333203ec13d0f19013e027814f0161013e3c6805900061cc4380804f0eba178c04d8713061d013e3c686970ff6483c75b83fd0afe000c38088010dc21fe42ca804f001601fc3398425061d013e800804e80f7366429b803080f3347c29b8d2280ef010c28c809480e307dc78b810080df44643d58e2880cf1a5c3fd876100cb02849c6406386164e3452880f91321017628b89011c55015e1b6800480ab19a4173830880a70ae47df873e80a347fc5e3404f8162004c59b40478cc6011c796404b97ae0e6c5cf404981fe01160da80828087178c03787f9240e000c0218bd70e7e2f4c42c850500fe154c5e640438086011435f814303da020c0248b330e262c0a024c60110560e2416b839f01923c7c16e808106b24daa021cb8f00062f5c94180430ff5011600181e50bc6010c3fd806e8087483c3b0819f1d4a4e34663403b8bd233b201acbf916be41c472c4033954a14fc6f54031806236d428a8034806300c4738851f007500c60188e6f0066178c7324033806239bc34b87fb241e17a472e87231be900c601d80330646000c5fe80430bc2) (q (ReplayFast.packedGroup 6 0xa416685e30062198426f85b101e6335c0c28be08053336c01b803c8037336469e85c71c29004e66b938d17c1003600680130006006c0ad80030d2e1fec3b081b50e7e0194586401b8006004c34b87fb0bb21cfa009c00d02661a5c3fd920f1d4a07943e6801b06b200140148013010606c44ac4029801a1a5c3fd920f1d4a0794022401b80521a5c3fd920f0ff2000c00d803d170219bc017857f1d6e0ff42128b0e805f00a45bc801b8052006c5be802f1619006e014869710021b8431780330ff61d8490787f90afe3adc30583fd1626061407984250036072a017c033001a04cc34b87fb0ec24e340f88029030a0d643ba920f0ff20c8c3378051007e00bc02e403f8d2e1fec3ed860b103617e42938030805f08b401789350a1a035c2164033800600a457381ab0e7d00a600681330d2e1fec3ed8775241e1764014803300060d6439f819f1d6e182c306860903de07a4606822d005e2ecc05f883104be1d0424583e1294a1b2c23d82f302f60df2019c6970ff617640d640298d2e1fec2ec81ad0dbe1a5a006c00d002600a48388032806f23d40388f06801b003458e800d162e00a4006800315b22c0402c86970ff620043d0920f164a1c4c282804f0a2a2c840f985990002030c953400d805200dc0198697100a1e3c014803f1702498c01486970ff620143c7803f162601a401b8761030a017c9078043171e07c40f58b8110021b8497186350c5e00a40bb86970ff61d84589818500be2e3c0f881eb241e010c00693bb0da64bfc5c087750316126c3068499113614340bf852d034214145ab4069871e0ed2021c4010085017e07b851912cd01462c082970c6500fe34b88050f1e0ee43478029006e017c34b87fb0ec21fe49038b8f0b8e07ac5878715161608b433781f1241e0c8c15e8051252a1ac41cb861108fe4e9c2f3802f00020d74200818125c600fc7c540518d2e20143c783b500521a5c2e38b0f10021b84357862e807f07ac0f8830301ee1b2c28285811b562c1a01bc07716d100a62f18029006e00c2014c0290026176401f403780f214dc0288b47160a01a401b4051807e41c458085e30e262c8201fc0030bc601f401f8bb700a22f0203ecbe7181a014602780dc807f05d428a866f0002101401f403380061a5c40086e1007a00cc0288ae6806700cc34b87fb007a200437087a1241e19bc38a8515000201f42e38bb717824a9c02780ca80fb2b5c8ff8b9c80f7000c34b87fb0ec202840d440338b2a145401940798a6a2cf2038c529006101b60d880710d420e0c16a8295272e0a74047869f00da032403c83db0be20aa41608111090a094203cc5cb0cc20f0c0408faf09bd01b603886a107060b5414e808f04ea1e5c16e83b107862324040872126ba518c2da93b700d901c612782dd078602049b4845e80db123c95a406180060d64085800880bb2dc45bc871516f9015e12782dc809b000c02b804d03ca01c202bc06100ae000c0da8bdc80af00cc0848061036a0882026c0c50065012629b803080833dac0b040338066018201dc553006100ce099803110e200cc01a8133250600ec01887f924da141429b8ddd126626f201dc133151100d60998db6806706c401981330106079478b8a6e806700640998a76806300ec01a8509006601e40a18049027e00c46388e1b024a01e4024803500da00641b68057008100c601880490ac601e40368019006a013402e854b06da015c25d91d880bb00d42f58e1c809b01340368001006201e401a8019080a01ec2f2805700ba088c711407b809a01b40008035006201242b180330a9607e403d85e518e901ee0198079028600d409f8fb080f300d428f807c809b00d428b804c80d71204000404d806a142428f803318a633446f489b91bb21ec40184033806a1794019804906e900ce01a803b0bde17ac0018033009a39644868bf919e601ac0e881b1036a05b2035c11916bd013601a8509007600d42f586bd000600c40268be919c2387417586dd0e0a0e2c0958b48809b00c401a85eb00da00047d9804d0a2e2d6c1b1404d806a00ec2f58079006500ee01d807f1a8a00d42f78d5b009a355c28b8d531f6600c2026c5e50069012e205840f074100ee001803b009600d201dc03b0a3e00d201dc04d00f600c40f6876300d600ec679406b809a067403d404d810a00cc00e8049076200cc0428fe3009a00d4043808900d600c43b18ce080d701ec03580310a9615b42ea87c0810f01ac7e4806b0062152c37e905a80d7012403e83b11c36021c638806b05d23b5c3404087809a01241d88033010a3f8c01a8087011307941af83890a3605b435082dd013a0322043c0350d0a01241d88fe3009a146c1af804702d90216024803116b201fc5a480f1161101fe284803480fb26e401a853b0a2e274a03dc049009a36da036c51b006901362f580348093145c01a403b8bde00d601880350c5a01b401d806d00921a5c3fd8761009a01ec9c681e5018a171c6aa407b80da000c01a85e917e901b6001806d00921a5c3fd920f00fa01fc5ed908500f501fe03680490d2e1fec9078eb707fa15fc3fc866f084901f603680490d2e1fec9078cd1210a000428a911880db01b42f4803480db395c02480350bc61a5c3fd920f00da37bc72f8723008501b6036804900ef171c88c406d809a356201ac049006a) (ReplayFast.packedGroup 5 0x7fc0a581e5023a002c02686970ff61d840018537000e146400780210d1200940ae801319b216c466f4025800a000c01e8bb715b6014c5f34021804219aa007c0c503ca0474005804d0d2e1fec3b080050006012c02a8505007a1cfc0078bb6804307940268005049a011a00dc0c5023a000c2d28112801f1a5c40086e10f7a00042f0801b001e024a00dc6970ff61d8400180128017001434b87f9240e1fec3ba85ed001a000c28a8a75001635845ee80371ee5002e002801a801300c400286970ff2481c3fd8775001a000c29b8d3919aa2f7c01b8e06800b0014004800d1b6d002600280078d2e1fec3b08003018a07940d44005836a141428c851500161a5c3fd876106b2001c001808303ca0074002802100ae0022010c0830006008400880a3015a00b410c84bf03ce16a401c400b809a145402685ed0069001e0068007009a04742838247001600ac0da86950ff2481c3b488330066009401f8f7318de29c201fc00d105d00ce00685ff00de31fa015c007009a141c12380030106079428a802a8017001c28e804c800f001c0d880a1000e06dc34b87fb0ec2000c0d44007823a002c001800d006607941038007116a21fc84e8926800f0d640058003000e018445b82dc80670d641c082d5000601cc00386a10cae198c14a8191037500be04f8696805300a44a0853f1452286c84d8a1880532f845f38ba121362eda013c6970ff61d849c680aa804b0034488401d8d1e06049c6808a8037003429d8f7314ea171c69c400d809200342ca801b02661a5c3fd920f0ec205dc1a9806d003a00940f285a11d4a105c0cf83fd11d61a2402a8028804b0b5403680730049007600e817700361a5c3fd920f001a134426982d5004e01cc04e814a804f07942898ea511d5007600d813302ee00342ca80210065006e0bb8059003a1a5c3fd920f0ec2009c33482e705ea00bc00d8eb707fa137c0798185176e37dc5f3402f974233641838f831d6d009e013801d0356006a013ce150d2e1fec9078ea503ca05bc5f386970ff6483c75b83fd0afe337c34b87fb0ff2003401384250ce6379a014c05b0cd50076014800d005e007401f85e30086350c6998d3b25061fe49038d3d0062154c2ad404380da05f201fc00d005e00a42ca88ed1a7e04cc019c06d004900be001821700ce07da014c02f0052337a017c029005e385c2f187131c1d00be014800317cd00a694187f9240e1fec907800d004e00a4017857f1d6e3a941fe81e5010602bc88c866f084a2f72017cde11bf615bc66c4029a50620143c7802921be3362014d2830ff2481c3fd87750ec2483c0068eb71d4a0ff40f28083015e))) (q (ReplayFast.packedGroup 4 0x137c0d98012800f00041c1851b0a3e001c3c1869d0366086c16e4007800217bc00085a70bca006c34c869d0d420e0c26e882909b20ff428d80190a3e145c0d98015043604fc003808b002e002416a823d078e007401089dd13ce278c4e68fb313d100860f6896312be088c4b3401d80021af42b3898712fa260c42f897e802f000400d851f0d420e0c26e8829002a169c34c84d90a36006402082071209001e000801b0a3e0e0c34e86a109ba20a400a813f0a3606cc10d8517000e0a22004c0010d7a005a003c6410975001600289d113c100162a985491395000e2f780018002001401840018002000c0248006800700c4001801b0a6e00241c8801c80070124001401d8cf21a0c01d86b48017158c8ec40018002002a007c193001e00c200dc5090a0a002a007c00f23a9004e89b82dc800b14dc0024001836a145c000400fa3b214c4895400d88de0a12000c00102ad002e0008dfe801300046f2400780023502002c0011c31000e66e8001801600240038083001a079434b87fb0ec2000c28285150a321784000801d000a0574013806306160c1407c8651149204d452c40058d2e1fe49038007000a000c014803c801b01ec003c007001717a400440078062003400388e7023a14dc00288c111da00bc42d40078062002400d80c5041e) (q (ReplayFast.packedGroup 3 0x12000c69d00010016000851f0002006c28b8031000e001400540078022002400982890036001c3f284dd00d5001e0008517000e006c00980110512050c0df90a50ac2003a009c0010a12001c0008f75028604ec09f801f01d60bf4342866b0a2e06fc122816c8023000428b800702862352006c517000100262f98000800f00c4000851702e200041c1851b0a3e06cc003800d00ea03bc4324007800217bc28d851709760004008801b0a36001c34e85e50d32002400c806b0c4a10e2008c0010d321a742f780090bca001c28d851f0a2e006c00a81910022007c01180ad1daa327401c40098002001c28d851f0cc2) (ReplayFast.packedGroup 0 0x2003400480030976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37768 : (runProg 6 (evenMask 217) (s37768,get4 s37768 0) p37768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h40 h46 h64 h79 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37768 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z6856,(R u1 Z5 1)⟩,⟨Z895,Z4924,Z895,Z895⟩,⟨Z1715,Z5398,Z1715,Z1715⟩,⟨(R u126 Z2813 126),(R (R Z5737 u102 102) u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z259,(R Z4300 u117 117),Z7037,Z259⟩,⟨Z1103,(R Z5001 u127 127),Z1103,Z1103⟩,⟨(R Z1897 u5 5),Z5489,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u57 Z3034 57),(R Z5851 u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4626 u109 109),Z7259,(R Z465 u42 42)⟩,⟨Z1288,(R Z5222 u93 93),Z1288,Z1288⟩,⟨Z2233,(R (R Z5571 u93 93) u127 127),Z2233,Z2233⟩,⟨Z3384,Z6200,Z3384,Z3384⟩⟩,⟨⟨(R Z623 u5 5),(R Z4809 u117 117),(R Z7613 u40 40),(R Z623 u5 5)⟩,⟨(R u126 Z1541 126),(R Z5311 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),(R (R Z5649 u117 117) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3610,(R Z6584 u40 40),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3996 u93 93),(R Z6891 u28 28),(R u65 Z29 65)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z4944 u109 109),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1776,(R Z5426 u93 93),Z1776,Z1776⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5792 u109 109) u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z4362,Z7104,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R u71 Z1161 71),(R Z5028 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5506,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3197 126),Z5956,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z499,(R Z4670 u127 127),Z7332,Z499⟩,⟨(R Z1340 u122 122),Z5242,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2288 108),Z5589,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3432,(R Z6276 u40 40),Z3432,Z3432⟩⟩,⟨⟨Z695,Z4833,(R Z7673 u40 40),Z695⟩,⟨(R Z1578 u23 23),(R (R Z5329 u93 93) u102 102),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5675,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3656,Z6714,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4076,Z6919,(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4964,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1822,(R Z5443 u102 102),Z1822,Z1822⟩,⟨(R u116 Z2916 116),(R Z5812 u117 117),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4428 u102 102),Z7152,(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5045,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2080 u102 102),(R Z5525 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3305 126),Z6032,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4739,Z7503,(R Z545 u79 79)⟩,⟨Z1385,(R Z5263 u102 102),Z1385,Z1385⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5606 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3500,Z6420,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4855 u102 102) u117 117),(R Z7733 u28 28),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1637,Z5347,Z1637,Z1637⟩,⟨(R u116 Z2640 116),(R Z5692 u127 127),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3759,(R Z6754 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4226,Z6983,Z141⟩,⟨Z1041,(R Z4983 u109 109),Z1041,Z1041⟩,⟨Z1857,(R (R Z5463 u102 102) u127 127),Z1857,Z1857⟩,⟨(R u121 Z2959 121),(R Z5829 u109 109),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4518 u102 102),(R Z7222 u40 40),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z5203,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2189,(R (R Z5551 u93 93) u109 109),Z2189,Z2189⟩,⟨Z3335,Z6120,Z3335,Z3335⟩⟩,⟨⟨(R u108 Z582 108),(R Z4780 u117 117),Z7567,(R u108 Z582 108)⟩,⟨(R u84 Z1431 84),(R Z5290 u109 109),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5632,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3564,Z6500,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R Z4888 u127 127),(R Z7771 u40 40),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5368 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5721 u102 102) u117 117),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3821,Z6818,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R Z6864 u40 40),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z4929 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1740 106),(R Z5407 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2826,(R (R Z5743 u102 102) u117 117),Z2826,Z2826⟩⟩,⟨⟨(R Z270 u5 5),(R Z4316 u93 93),Z7047,(R Z270 u5 5)⟩,⟨Z1114,(R Z5006 u102 102),Z1114,Z1114⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5493 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z5861 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4634 u109 109) u117 117),(R Z7273 u40 40),(R u106 Z476 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5227 u93 93) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5576 u93 93) u127 127),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3390,(R Z6216 u40 40),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4814 u93 93),(R Z7633 u28 28),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u126 Z1546 126),Z5315,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R Z5654 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z6628,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4020 u109 109),Z6895,(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R Z4951 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1787 u3 3),(R (R Z5430 u93 93) u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2876 u127 127),Z5796,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4380 u93 93) u102 102),(R Z7118 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5032 u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R (R Z5510 u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),Z5976,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4694 u117 117),(R Z7356 u28 28),(R Z514 u3 3)⟩,⟨Z1361,(R Z5246 u127 127),Z1361,Z1361⟩,⟨(R u46 Z2299 46),Z5593,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3441,Z6356,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4838 u102 102),(R Z7688 u28 28),(R u7 Z720 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5334 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 Z2602 116),(R Z5679 u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3665,(R Z6721 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,Z6923,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4970 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z5450 u117 117),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2928,(R Z5816 u127 127),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z366 71),(R Z4466 u127 127),(R Z7164 u40 40),(R u71 Z366 71)⟩,⟨(R Z1208 u20 20),(R Z5050 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5529 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6052,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4745,(R Z7522 u28 28),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1389,(R Z5277 u109 109),Z1389,Z1389⟩,⟨Z2404,Z5620,Z2404,Z2404⟩,⟨Z3506,Z6440,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R Z4868 u109 109),(R Z7740 u28 28),(R u1 Z817 1)⟩,⟨Z1641,(R Z5352 u102 102),Z1641,Z1641⟩,⟨(R u116 Z2645 116),Z5699,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3775,Z6761,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4244,(R Z6995 u28 28),(R Z163 u3 3)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z4987 u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5477 u117 117),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2963 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4532 u102 102),(R Z7238 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5208 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2213 u44 44),(R (R Z5558 u93 93) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3351,Z6136,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z588 108),(R Z4785 u93 93),Z7582,(R u108 Z588 108)⟩,⟨(R u84 Z1435 84),(R Z5297 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5636,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3572,(R Z6516 u40 40),Z3572,Z3572⟩⟩,⟨⟨Z871,(R Z4893 u127 127),Z7784,Z871⟩,⟨(R u1 Z1675 1),(R Z5382 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z5725 u102 102) u109 109),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3827,Z6832,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z6875 u40 40),(R u65 Z20 65)⟩,⟨Z907,Z4934,Z907,Z907⟩,⟨(R Z1761 u102 102),(R (R Z5414 u117 117) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2833,(R (R Z5747 u102 102) u117 117),Z2833,Z2833⟩⟩,⟨⟨Z294,Z4334,Z7084,Z294⟩,⟨Z1121,(R Z5010 u102 102),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5498 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5865 u117 117) u127 127),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4646 u109 109) u127 127),Z7282,(R u106 Z482 106)⟩,⟨Z1322,(R Z5233 u93 93),Z1322,Z1322⟩,⟨(R u108 Z2275 108),(R (R Z5580 u93 93) u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3417,Z6244,Z3417,Z3417⟩⟩,⟨⟨(R u46 Z661 46),(R Z4821 u93 93),(R Z7646 u28 28),(R u46 Z661 46)⟩,⟨Z1557,Z5320,Z1557,Z1557⟩,⟨(R u121 Z2548 121),(R Z5658 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z6652,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,Z6901,(R u1 Z37 1)⟩,⟨(R u84 Z997 84),(R Z4955 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1802,(R Z5435 u109 109),Z1802,Z1802⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5802,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4394 u93 93),(R Z7128 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R Z5515 u93 93),Z2024,Z2024⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5992 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z522,(R Z4716 u117 117),Z7377,Z522⟩,⟨Z1370,Z5251,Z1370,Z1370⟩,⟨Z2310,(R Z5597 u127 127),Z2310,Z2310⟩,⟨Z3447,Z6380,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z796 80),(R Z4845 u117 117),(R Z7694 u28 28),(R u80 Z796 80)⟩,⟨Z1606,(R Z5338 u93 93),Z1606,Z1606⟩,⟨Z2626,(R Z5684 u109 109),Z2626,Z2626⟩,⟨Z3742,Z6731,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4120 u127 127),Z6959,(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R Z4974 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1849 108),(R Z5455 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2946 57),(R Z5820 u109 109),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4482 u109 109),Z7182,(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),(R Z5055 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3322,Z6068,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z573 80),Z4768,Z7533,(R u80 Z573 80)⟩,⟨Z1393,(R Z5281 u117 117),Z1393,Z1393⟩,⟨Z2412,(R Z5624 u127 127),Z2412,Z2412⟩,⟨Z3522,Z6460,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),(R Z4875 u127 127),(R (R Z7749 u28 28) u40 40),(R u65 Z840 65)⟩,⟨(R u80 Z1646 80),Z5357,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2651,(R Z5703 u117 117),Z2651,Z2651⟩,⟨Z3782,Z6795,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4256,Z7003,(R u84 Z179 84)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4993,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1871,(R Z5481 u109 109),Z1871,Z1871⟩,⟨(R u57 Z3020 57),(R (R Z5837 u109 109) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z436,(R Z4548 u102 102),(R Z7249 u28 28),Z436⟩,⟨(R u57 Z1248 57),Z5213,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2219 108),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3357,Z6160,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4793,(R Z7591 u28 28),Z599⟩,⟨Z1458,(R Z5303 u117 117),Z1458,Z1458⟩,⟨(R u108 (R u80 Z2487 80) 108),Z5640,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3579,(R Z6544 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z884,(R Z4898 u117 117),(R Z7818 u40 40),Z884⟩,⟨(R u65 Z1695 65),(R Z5389 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5729 u102 102) u109 109),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3832,(R Z6842 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,Z6887,(R u65 Z25 65)⟩,⟨Z915,(R Z4938 u93 93),Z915,Z915⟩,⟨Z1768,(R Z5422 u93 93),Z1768,Z1768⟩,⟨(R Z2848 u23 23),(R (R Z5752 u102 102) u127 127),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R Z298 u102 102),Z4348,(R Z7097 u28 28),(R Z298 u102 102)⟩,⟨Z1126,Z5023,Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R Z5502 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z5869 u117 117),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4660 u117 117),Z7314,(R u106 Z486 106)⟩,⟨(R Z1336 u122 122),Z5238,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5584 u93 93),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3425,Z6260,Z3425,Z3425⟩⟩,⟨⟨Z683,(R (R Z4825 u93 93) u127 127),Z7659,Z683⟩,⟨Z1565,Z5324,Z1565,Z1565⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5662 u102 102) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z6680 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R Z6907 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),Z4960,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1815,(R Z5439 u117 117),Z1815,Z1815⟩,⟨(R u116 Z2909 116),(R Z5807 u117 117),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4408 u93 93) u117 117),(R (R Z7132 u28 28) u40 40),(R u7 Z335 7)⟩,⟨Z1197,Z5040,Z1197,Z1197⟩,⟨Z2076,(R (R Z5520 u93 93) u127 127),Z2076,Z2076⟩,⟨(R u126 Z3301 126),Z6008,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4724,Z7489,(R Z540 u79 79)⟩,⟨Z1378,(R Z5259 u102 102),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5602 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3491,Z6404,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4851 u102 102) u109 109),Z7712,(R u80 Z804 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5343,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2633,Z5688,Z2633,Z2633⟩,⟨Z3754,(R Z6743 u40 40),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4210 u102 102),(R Z6972 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1853 108),(R Z5459 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2955 121),(R Z5825 u109 109),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4498 u117 117),Z7209,(R u1 Z395 1)⟩,⟨Z1222,Z5195,Z1222,Z1222⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3326,Z6092,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z577 80),(R Z4776 u109 109),Z7546,(R u80 Z577 80)⟩,⟨(R u84 Z1425 84),(R Z5285 u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2418,(R (R Z5628 u109 109) u117 117),Z2418,Z2418⟩,⟨Z3546,(R Z6476 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R Z4881 u109 109),(R (R Z7760 u28 28) u40 40),(R u65 Z849 65)⟩,⟨(R u80 Z1652 80),(R Z5364 u102 102),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2657,(R (R Z5717 u102 102) u109 109),Z2657,Z2657⟩,⟨Z3789,(R Z6808 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4284 u109 109),(R Z7017 u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z4997,Z1079,Z1079⟩,⟨Z1888,(R Z5485 u109 109),Z1888,Z1888⟩,⟨(R u57 Z3030 57),Z5845,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z452,Z4610,(R Z7254 u28 28),Z452⟩,⟨(R u121 Z1271 121),(R Z5218 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),(R Z5566 u93 93),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3375,Z6184,Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4799 u93 93),Z7599,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5307 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u80 Z2500 80),Z5645,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3594,(R Z6568 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z890 u20 20),(R Z4902 u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5394 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5733 u102 102),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3858,Z6850,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,Z6857,(R u1 Z6 1)⟩,⟨Z899,Z4925,Z899,Z899⟩,⟨Z1718,Z5400,Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R (R Z5739 u102 102) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z267,Z4306,Z7041,Z267⟩,⟨Z1105,(R Z5003 u102 102),Z1105,Z1105⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5490 u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3047 121),(R Z5852 u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z469,(R Z4628 u109 109),Z7266,Z469⟩,⟨Z1296,(R Z5223 u93 93),Z1296,Z1296⟩,⟨Z2241,(R Z5572 u93 93),Z2241,Z2241⟩,⟨Z3385,Z6204,Z3385,Z3385⟩⟩,⟨⟨(R Z625 u5 5),Z4810,(R Z7618 u40 40),(R Z625 u5 5)⟩,⟨(R u126 Z1542 126),(R Z5312 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),Z5650,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z6592,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4002,Z6892,(R u65 Z30 65)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z4945,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1777,(R (R Z5427 u93 93) u117 117),Z1777,Z1777⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5793 u109 109),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4364,Z7107,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5029 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z5507 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3199 126),Z5960,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z500,Z4684,Z7334,Z500⟩,⟨Z1341,(R Z5243 u117 117),Z1341,Z1341⟩,⟨(R u108 Z2293 108),(R Z5590 u109 109),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3433,Z6284,Z3433,Z3433⟩⟩,⟨⟨(R Z703 u110 110),(R Z4834 u117 117),Z7675,(R Z703 u110 110)⟩,⟨(R Z1579 u23 23),(R Z5331 u93 93),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u116 Z2589 116),(R Z5676 u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3658,Z6717,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4078 u102 102),Z6920,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4965 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5447,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u116 Z2917 116),(R (R Z5813 u117 117) u127 127),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4434,(R Z7153 u40 40),(R u71 Z363 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5046 u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2081,(R Z5526 u93 93),Z2081,Z2081⟩,⟨(R u126 Z3306 126),Z6036,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z546,(R Z4740 u102 102),Z7506,Z546⟩,⟨Z1386,(R (R Z5264 u102 102) u117 117),Z1386,Z1386⟩,⟨Z2401,(R (R Z5607 u102 102) u127 127),Z2401,Z2401⟩,⟨Z3501,Z6424,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4856 u102 102),(R Z7734 u28 28),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u80 Z1638 80),(R Z5348 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2642 116),Z5696,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3760,Z6755,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z156,Z4228,Z6986,Z156⟩,⟨(R (R Z1044 u5 5) u23 23),Z4984,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5473 u109 109),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2960 121),(R Z5830 u109 109),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4524 u102 102) u109 109),Z7227,(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R Z5204 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2207,(R Z5553 u93 93),Z2207,Z2207⟩,⟨Z3337,Z6124,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z583 80),Z4781,(R Z7568 u28 28),(R u80 Z583 80)⟩,⟨Z1432,(R (R Z5291 u109 109) u127 127),Z1432,Z1432⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5633,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3566,Z6504,Z3566,Z3566⟩⟩,⟨⟨Z859,Z4889,Z7776,Z859⟩,⟨(R u1 Z1668 1),(R (R Z5369 u102 102) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5722 u102 102),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3823,Z6823,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R Z6869 u40 40),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z4930,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1746 106),Z5409,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2827,(R Z5744 u102 102),Z2827,Z2827⟩⟩,⟨⟨(R Z272 u5 5),Z4322,(R Z7048 u40 40),(R Z272 u5 5)⟩,⟨Z1116,(R Z5007 u102 102),Z1116,Z1116⟩,⟨(R u46 Z1929 46),Z5494,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3060 121),(R Z5862 u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,(R (R Z4636 u109 109) u117 117),Z7275,Z478⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5230 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5577 u93 93) u117 117),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3412,Z6224,Z3412,Z3412⟩⟩,⟨⟨Z652,(R (R Z4815 u93 93) u102 102),Z7634,Z652⟩,⟨Z1553,(R Z5316 u102 102),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R (R Z5655 u102 102) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z6632,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4022,(R Z6896 u40 40),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z4952 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1788 u3 3),Z5431,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2877 u117 117) u127 127),Z5797,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4386 u93 93),Z7119,(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5033 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5512 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z5980,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z515 u3 3),Z4702,(R (R Z7357 u28 28) u40 40),(R Z515 u3 3)⟩,⟨(R Z1363 u28 28),(R Z5247 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2300 46),(R Z5594 u117 117),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3443,Z6360,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4841 u109 109),(R Z7689 u28 28),(R u7 Z722 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5335 u93 93),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2611 u122 122),(R Z5680 u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3666,Z6724,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u117 117),Z6926,(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),(R (R Z4971 u93 93) u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1845,Z5451,Z1845,Z1845⟩,⟨(R u57 Z2939 57),(R Z5817 u109 109),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4470 u102 102),(R Z7166 u40 40),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),(R Z5051 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2097 57),(R Z5530 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z6056,Z3319,Z3319⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4746,(R Z7525 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨Z1390,Z5278,Z1390,Z1390⟩,⟨Z2407,(R Z5621 u117 117),Z2407,Z2407⟩,⟨Z3517,Z6448,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z819 1),Z4869,(R (R Z7743 u28 28) u40 40),(R u1 Z819 1)⟩,⟨(R u80 Z1642 80),Z5354,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2646 116),Z5700,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3776,Z6773,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4246,(R (R Z6996 u28 28) u40 40),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1070 u93 93),Z4988,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 Z1862 108),Z5478,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4540 u102 102) u117 117),Z7242,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5209,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u44 44),(R (R Z5559 u93 93) u109 109),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3352,Z6144,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z589 80),(R Z4788 u102 102),(R Z7588 u28 28),(R u80 Z589 80)⟩,⟨(R u84 Z1437 84),Z5300,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2454,(R Z5637 u127 127),Z2454,Z2454⟩,⟨Z3574,Z6524,Z3574,Z3574⟩⟩,⟨⟨Z873,(R Z4894 u117 117),Z7786,Z873⟩,⟨(R u65 Z1689 65),Z5383,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z5726 u102 102) u109 109),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3828,Z6833,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z6877 u40 40),(R u65 Z21 65)⟩,⟨Z908,Z4935,Z908,Z908⟩,⟨Z1765,(R Z5416 u127 127),Z1765,Z1765⟩,⟨Z2836,(R (R Z5748 u102 102) u117 117),Z2836,Z2836⟩⟩,⟨⟨(R Z295 u102 102),(R Z4340 u109 109),Z7089,(R Z295 u102 102)⟩,⟨Z1123,(R (R Z5011 u102 102) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z5499 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5866,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4648 u109 109) u127 127),Z7308,Z483⟩,⟨Z1326,(R (R Z5234 u93 93) u127 127),Z1326,Z1326⟩,⟨(R u108 Z2278 108),(R (R Z5581 u93 93) u117 117),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3418,Z6248,Z3418,Z3418⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4822 u93 93) u117 117),(R (R Z7647 u28 28) u40 40),(R u80 Z679 80)⟩,⟨Z1559,Z5321,Z1559,Z1559⟩,⟨(R Z2556 u117 117),(R (R Z5659 u102 102) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z6656 u40 40),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u127 127),Z6903,(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z4957,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1805,Z5436,Z1805,Z1805⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z5803 u117 117),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4396 u93 93),(R Z7129 u28 28),(R u71 Z332 71)⟩,⟨Z1177,Z5037,Z1177,Z1177⟩,⟨Z2061,(R Z5516 u93 93),Z2061,Z2061⟩,⟨(R (R Z3233 u61 61) u64 64),Z5996,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z523,(R (R Z4718 u117 117) u127 127),(R Z7378 u40 40),Z523⟩,⟨Z1372,Z5253,Z1372,Z1372⟩,⟨Z2313,(R Z5599 u102 102),Z2313,Z2313⟩,⟨Z3449,(R Z6384 u40 40),Z3449,Z3449⟩⟩,⟨⟨(R u80 Z798 80),Z4846,Z7699,(R u80 Z798 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5339 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z5685 u109 109),Z2629,Z2629⟩,⟨Z3743,Z6735,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4192,(R Z6961 u28 28),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4975 u93 93) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1850 116),(R (R Z5456 u102 102) u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2947 57),(R Z5821 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4484 u109 109),Z7203,Z387⟩,⟨(R u84 Z1215 84),(R Z5056 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5535 u93 93) u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3323,Z6076,Z3323,Z3323⟩⟩,⟨⟨Z574,(R Z4770 u93 93),Z7538,Z574⟩,⟨Z1421,Z5282,Z1421,Z1421⟩,⟨Z2413,(R Z5625 u109 109),Z2413,Z2413⟩,⟨Z3524,Z6464,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z4876 u109 109),(R Z7753 u28 28),(R u65 Z843 65)⟩,⟨(R u80 Z1649 80),Z5358,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2652,(R (R Z5704 u117 117) u127 127),Z2652,Z2652⟩,⟨Z3783,Z6799,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4260 u93 93),Z7010,(R u84 Z183 84)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4994 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1876,(R Z5482 u109 109),Z1876,Z1876⟩,⟨(R u57 Z3021 57),Z5840,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z440,(R (R Z4550 u102 102) u127 127),(R Z7250 u28 28),Z440⟩,⟨(R u57 Z1254 57),(R Z5214 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2220 108),(R (R Z5563 u93 93) u109 109),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3359,Z6168,Z3359,Z3359⟩⟩,⟨⟨Z602,Z4794,(R (R Z7592 u28 28) u40 40),Z602⟩,⟨Z1461,Z5304,Z1461,Z1461⟩,⟨(R u80 Z2489 80),Z5641,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3589,(R Z6548 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z885 u20 20),(R Z4899 u117 117),(R Z7824 u40 40),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5390 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5730 u102 102) u109 109),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3833,(R (R Z6843 u28 28) u40 40),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,Z6888,(R u65 Z26 65)⟩,⟨Z917,Z4939,Z917,Z917⟩,⟨Z1770,(R (R Z5423 u93 93) u109 109),Z1770,Z1770⟩,⟨(R Z2850 u23 23),(R Z5789 u109 109),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4354 u117 117),Z7100,(R u7 Z304 7)⟩,⟨Z1127,Z5024,Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z5503 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z5870 u117 117) u127 127),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z487,Z4662,Z7320,Z487⟩,⟨(R Z1337 u122 122),(R Z5239 u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5585 u93 93) u127 127),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3427,Z6264,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z689 80),Z4826,(R Z7662 u40 40),(R u80 Z689 80)⟩,⟨Z1566,(R Z5326 u127 127),Z1566,Z1566⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5672 u109 109),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R Z6688 u40 40),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4064,Z6911,(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),Z4961,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1816,Z5440,Z1816,Z1816⟩,⟨(R u116 Z2910 116),Z5808,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4414 u93 93),Z7139,(R u7 Z337 7)⟩,⟨Z1198,(R Z5041 u127 127),Z1198,Z1198⟩,⟨(R Z2077 u102 102),(R (R Z5521 u93 93) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3302 126),(R Z6012 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4730 u127 127),(R Z7491 u28 28),(R Z541 u79 79)⟩,⟨Z1379,(R (R Z5260 u102 102) u109 109),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5603 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3493,Z6408,Z3493,Z3493⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z4852 u102 102),(R Z7713 u40 40),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1633,(R Z5344 u109 109),Z1633,Z1633⟩,⟨(R Z2634 u52 52),(R Z5689 u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3755,Z6750,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4212 u102 102),Z6973,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z4979,Z1023,Z1023⟩,⟨(R u116 Z1854 116),(R (R Z5460 u102 102) u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2956 121),(R Z5826 u109 109),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4500 u117 117),(R Z7210 u40 40),(R u1 Z398 1)⟩,⟨Z1223,(R Z5197 u102 102),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5539 u93 93) u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3328,Z6100,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z578 80),Z4777,(R Z7547 u40 40),(R u80 Z578 80)⟩,⟨Z1427,(R Z5287 u109 109),Z1427,Z1427⟩,⟨Z2423,(R Z5629 u109 109),Z2423,Z2423⟩,⟨Z3547,Z6484,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4882 u109 109) u127 127),(R (R Z7762 u28 28) u40 40),(R u65 Z851 65)⟩,⟨Z1654,(R (R Z5365 u102 102) u109 109),Z1654,Z1654⟩,⟨Z2658,(R Z5718 u102 102),Z2658,Z2658⟩,⟨Z3803,Z6811,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4286,(R Z7022 u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z4998 u117 117),Z1082,Z1082⟩,⟨(R Z1893 u5 5),(R Z5486 u109 109),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u57 Z3031 57),(R Z5846 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z454,Z4614,(R Z7256 u28 28),Z454⟩,⟨(R u121 Z1276 121),Z5219,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2224 108),(R (R Z5568 u93 93) u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3376,Z6188,Z3376,Z3376⟩⟩,⟨⟨Z618,Z4801,Z7604,Z618⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5308 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R Z5646 u127 127),Z2507,Z2507⟩,⟨Z3596,Z6572,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z891 84),(R Z4903 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1706,(R Z5395 u109 109),Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5734 u102 102) u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3859,(R Z6851 u40 40),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z6858 u40 40),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R Z4926 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,(R Z5402 u127 127),Z1724,Z1724⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z5740 u102 102),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R Z268 u5 5),Z4308,(R Z7043 u28 28),(R Z268 u5 5)⟩,⟨Z1107,(R (R Z5004 u102 102) u109 109),Z1107,Z1107⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5491,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),(R Z5857 u117 117),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z472,(R Z4630 u109 109),(R Z7267 u40 40),Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5224 u93 93) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5573 u93 93) u117 117),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3386,Z6208,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4811,Z7620,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u126 Z1544 126),(R Z5313 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2521 57),(R Z5651 u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z6600,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4014,Z6893,(R u65 Z31 65)⟩,⟨(R (R Z943 u3 3) u23 23),Z4947,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1779,(R Z5428 u93 93),Z1779,Z1779⟩,⟨(R Z2874 u117 117),(R Z5794 u109 109),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4374 u93 93),Z7109,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5030 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5508 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),Z5964,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z503,Z4688,Z7337,Z503⟩,⟨Z1355,Z5244,Z1355,Z1355⟩,⟨(R u46 Z2296 46),Z5591,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3434,Z6292,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),Z4836,Z7677,(R u7 Z716 7)⟩,⟨Z1584,(R (R Z5332 u93 93) u109 109),Z1584,Z1584⟩,⟨Z2596,Z5677,Z2596,Z2596⟩,⟨Z3661,Z6719,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4080 u102 102),Z6921,(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R Z4967 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5448,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2921 116),Z5814,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4438 u109 109),Z7155,(R u71 Z364 71)⟩,⟨(R Z1206 u23 23),(R Z5047 u117 117),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R Z2082 u102 102),(R Z5527 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z3315 u127 127),Z6040,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z548,(R Z4743 u109 109),(R Z7512 u28 28),Z548⟩,⟨Z1387,(R Z5266 u102 102),Z1387,Z1387⟩,⟨Z2402,(R Z5617 u109 109),Z2402,Z2402⟩,⟨Z3503,Z6428,Z3503,Z3503⟩⟩,⟨⟨Z811,(R Z4857 u102 102),(R Z7735 u28 28),Z811⟩,⟨Z1639,Z5349,Z1639,Z1639⟩,⟨(R u116 Z2643 116),(R Z5697 u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3762,Z6758,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z159,Z4236,(R Z6987 u40 40),Z159⟩,⟨(R (R Z1046 u5 5) u23 23),Z4985,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u108 Z1859 108),Z5475,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2961 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4526 u102 102),(R Z7228 u28 28),(R u65 Z421 65)⟩,⟨Z1232,Z5206,Z1232,Z1232⟩,⟨(R Z2210 u44 44),(R (R Z5555 u93 93) u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,Z6128,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z584 80),Z4782,Z7572,(R u80 Z584 80)⟩,⟨Z1433,Z5292,Z1433,Z1433⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5634 u117 117),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3568,Z6508,Z3568,Z3568⟩⟩,⟨⟨Z864,(R Z4890 u117 117),(R Z7777 u40 40),Z864⟩,⟨(R u1 Z1672 1),(R Z5370 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5723 u102 102),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3824,(R Z6824 u40 40),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3880,Z6871,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z905 84),Z4931,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1753 106),(R Z5411 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2828,(R Z5745 u102 102),Z2828,Z2828⟩⟩,⟨⟨Z287,(R Z4326 u102 102),Z7062,Z287⟩,⟨Z1118,(R (R Z5008 u102 102) u117 117),Z1118,Z1118⟩,⟨Z1931,(R Z5495 u117 117),Z1931,Z1931⟩,⟨(R Z3069 u127 127),(R Z5863 u117 117),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4640 u109 109),(R Z7278 u40 40),(R u106 Z479 106)⟩,⟨Z1317,(R (R Z5231 u93 93) u117 117),Z1317,Z1317⟩,⟨(R u108 Z2273 108),(R Z5578 u93 93),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3413,Z6232,Z3413,Z3413⟩⟩,⟨⟨Z657,(R (R Z4818 u93 93) u109 109),Z7637,Z657⟩,⟨Z1554,Z5318,Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z5656 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,(R Z6636 u40 40),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z4030,Z6898,Z35⟩,⟨(R u84 Z952 84),Z4953,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1790 u3 3),(R Z5432 u102 102),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2878,Z5799,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4390 u93 93) u109 109),Z7122,(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5034 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3230,Z5984,Z3230,Z3230⟩⟩,⟨⟨(R Z517 u3 3),(R Z4706 u127 127),(R Z7359 u28 28),(R Z517 u3 3)⟩,⟨(R Z1364 u28 28),Z5249,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2302 46),Z5595,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3445,(R Z6364 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4842,(R Z7691 u28 28),(R u7 Z723 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5336 u93 93) u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2613,(R Z5681 u109 109),Z2613,Z2613⟩,⟨Z3716,Z6725,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R Z6949 u28 28),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4972 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u108 Z1846 108),Z5452,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2941 57),(R Z5818 u109 109),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4472 u102 102),Z7176,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1210,(R Z5052 u117 117),Z1210,Z1210⟩,⟨(R u57 Z2099 57),(R (R Z5531 u93 93) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3320,Z6060,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4747 u117 117),(R (R Z7526 u28 28) u40 40),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1391,Z5279,Z1391,Z1391⟩,⟨Z2409,Z5622,Z2409,Z2409⟩,⟨Z3519,Z6452,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4870,(R Z7747 u28 28),(R u1 Z823 1)⟩,⟨Z1643,(R Z5355 u109 109),Z1643,Z1643⟩,⟨(R u116 Z2647 116),(R Z5701 u127 127),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3778,(R Z6774 u40 40),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4248,(R Z6998 u28 28),(R (R Z165 u3 3) u20 20)⟩,⟨(R Z1072 u117 117),(R Z4990 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u116 Z1863 116),Z5479,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z3018,(R Z5835 u109 109),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z430 65),(R Z4544 u102 102),(R Z7243 u40 40),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z5210,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2216 108),(R (R Z5560 u93 93) u109 109),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3353,Z6148,Z3353,Z3353⟩⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z4790,(R Z7589 u28 28),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u84 Z1438 84),Z5301,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),Z5638,(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3575,Z6532,Z3575,Z3575⟩⟩,⟨⟨Z882,Z4895,(R Z7788 u40 40),Z882⟩,⟨(R u65 Z1692 65),Z5384,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z5727 u102 102) u109 109),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3829,(R Z6834 u40 40),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,Z6884,(R u65 Z22 65)⟩,⟨Z909,(R Z4936 u127 127),Z909,Z909⟩,⟨Z1766,(R Z5419 u93 93),Z1766,Z1766⟩,⟨Z2837,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2837,Z2837⟩⟩,⟨⟨(R Z296 u102 102),Z4342,(R Z7090 u40 40),(R Z296 u102 102)⟩,⟨Z1124,(R Z5021 u109 109),Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z5500,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5867 u127 127),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4650,Z7309,(R u106 Z484 106)⟩,⟨Z1328,Z5235,Z1328,Z1328⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5582 u93 93) u117 117),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3422,Z6252,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z680 80),(R Z4823 u93 93),(R Z7649 u28 28),(R u80 Z680 80)⟩,⟨Z1560,Z5322,Z1560,Z1560⟩,⟨Z2560,(R Z5660 u102 102),Z2560,Z2560⟩,⟨Z3644,Z6664,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,Z6905,(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R Z4958 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1813,Z5437,Z1813,Z1813⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z5804,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4400 u93 93),(R Z7130 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨Z1182,(R Z5038 u117 117),Z1182,Z1182⟩,⟨Z2064,(R (R Z5517 u93 93) u117 117),Z2064,Z2064⟩,⟨(R (R Z3234 u61 61) u64 64),Z6000,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4720 u117 117) u127 127),(R Z7383 u40 40),Z529⟩,⟨Z1373,(R Z5254 u117 117),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5600 u102 102) u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3488,Z6392,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z800 80),Z4847,Z7704,(R u80 Z800 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5340,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2631,(R (R Z5686 u109 109) u127 127),Z2631,Z2631⟩,⟨Z3750,(R Z6738 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,Z6965,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4976 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1851,(R Z5457 u102 102),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5822 u109 109) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4486,Z7204,(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z5193,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),(R (R Z5536 u93 93) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3324,Z6080,Z3324,Z3324⟩⟩,⟨⟨Z575,Z4772,Z7540,Z575⟩,⟨(R u84 Z1422 84),Z5283,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2415,(R Z5626 u109 109),Z2415,Z2415⟩,⟨Z3528,Z6468,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4879 u109 109) u117 117),(R (R Z7754 u28 28) u40 40),(R u65 Z845 65)⟩,⟨Z1650,Z5361,Z1650,Z1650⟩,⟨Z2655,(R Z5706 u127 127),Z2655,Z2655⟩,⟨Z3784,Z6800,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z189,Z4266,(R Z7011 u40 40),Z189⟩,⟨Z1076,Z4995,Z1076,Z1076⟩,⟨Z1879,(R Z5483 u109 109),Z1879,Z1879⟩,⟨(R u57 Z3022 57),(R Z5842 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z441,(R Z4590 u109 109),(R Z7251 u28 28),Z441⟩,⟨(R u121 Z1265 121),Z5215,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2221 108),(R (R Z5564 u93 93) u109 109),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3372,Z6172,Z3372,Z3372⟩⟩,⟨⟨Z609,Z4796,(R Z7594 u28 28),Z609⟩,⟨Z1464,Z5305,Z1464,Z1464⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5642 u127 127),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3591,(R (R Z6552 u28 28) u40 40),Z3591,Z3591⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4900 u117 117) u127 127),(R Z7826 u40 40),(R Z886 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5391 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2713 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3835,(R Z6845 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,Z6889,(R u65 Z27 65)⟩,⟨Z932,(R Z4941 u102 102),Z932,Z932⟩,⟨Z1771,(R Z5424 u93 93),Z1771,Z1771⟩,⟨(R Z2851 u23 23),(R Z5790 u109 109),(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4356 u117 117),Z7101,(R u7 Z306 7)⟩,⟨Z1128,(R Z5025 u117 117),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R Z5504 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z5871 u117 117) u127 127),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z493,Z4666,(R Z7322 u28 28),Z493⟩,⟨(R Z1338 u122 122),Z5240,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5586 u93 93) u127 127),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3428,Z6268,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z690 80),(R Z4827 u102 102),Z7667,(R u80 Z690 80)⟩,⟨(R Z1574 u23 23),(R Z5327 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5673,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3651,Z6708,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4068 u93 93),(R Z6912 u40 40),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4962 u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1817,Z5441,Z1817,Z1817⟩,⟨(R u116 Z2911 116),(R Z5810 u127 127),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4416 u93 93),(R Z7140 u40 40),(R u7 Z340 7)⟩,⟨Z1202,Z5042,Z1202,Z1202⟩,⟨(R Z2078 u102 102),(R Z5523 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3303 126),Z6020,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z543,(R Z4732 u127 127),Z7495,Z543⟩,⟨Z1381,(R Z5261 u102 102),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5604 u102 102) u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3495,(R Z6412 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4853 u102 102),(R Z7718 u40 40),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1634,Z5345,Z1634,Z1634⟩,⟨(R Z2635 u52 52),Z5690,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,Z6751,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4218,Z6976,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1030,(R Z4980 u102 102),Z1030,Z1030⟩,⟨(R u108 Z1855 108),(R Z5461 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2957 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4506,(R Z7217 u28 28),(R u1 Z401 1)⟩,⟨Z1224,Z5199,Z1224,Z1224⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5540 u93 93) u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3331,Z6104,Z3331,Z3331⟩⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z4778,(R Z7552 u40 40),(R u108 (R u80 Z579 80) 108)⟩,⟨(R u84 Z1428 84),(R (R Z5288 u109 109) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2425,(R Z5630 u109 109),Z2425,Z2425⟩,⟨Z3550,Z6492,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),Z4883,(R Z7767 u28 28),(R u65 Z853 65)⟩,⟨Z1659,(R Z5366 u102 102),Z1659,Z1659⟩,⟨Z2659,(R Z5719 u102 102),Z2659,Z2659⟩,⟨Z3805,Z6812,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4288,Z7024,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z4999,Z1088,Z1088⟩,⟨(R Z1894 u5 5),(R (R Z5487 u109 109) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u57 Z3032 57),(R Z5847 u117 117),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z461,(R Z4618 u127 127),Z7257,Z461⟩,⟨(R u121 Z1277 121),Z5220,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2225 108),(R Z5569 u93 93),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3378,Z6192,Z3378,Z3378⟩⟩,⟨⟨(R Z620 u5 5),Z4807,(R Z7607 u40 40),(R Z620 u5 5)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5309 u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z5647 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z6576,Z3608,Z3608⟩⟩,⟨⟨(R u84 Z892 84),Z4922,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,(R (R Z5396 u109 109) u127 127),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5735 u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3860,Z6853,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,Z6863,(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z4928,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1728,Z5403,Z1728,Z1728⟩,⟨Z2825,(R (R Z5742 u102 102) u127 127),Z2825,Z2825⟩⟩,⟨⟨(R Z269 u5 5),(R Z4310 u127 127),Z7044,(R Z269 u5 5)⟩,⟨Z1108,(R Z5005 u102 102),Z1108,Z1108⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5492,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3058 121),(R (R Z5859 u117 117) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4632 u109 109),Z7272,(R u106 Z473 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5226 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5574 u93 93),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3388,Z6212,Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4812 u127 127),(R Z7624 u40 40),(R (R Z650 u93 93) u109 109)⟩,⟨(R u126 Z1545 126),Z5314,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2524 57),(R Z5652 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3614,(R Z6612 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4018 u109 109),Z6894,(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z4949,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1782,(R Z5429 u93 93),Z1782,Z1782⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z5795 u109 109) u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4376 u93 93),Z7112,(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z5031 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5509 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z5968,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z509,(R Z4692 u127 127),Z7347,Z509⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨(R u46 Z2297 46),Z5592,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3437,Z6352,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z4837 u127 127),(R Z7681 u40 40),(R u7 Z719 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5333 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u116 Z2598 116),Z5678,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3663,Z6720,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u109 109),(R Z6922 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R (R Z4968 u93 93) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5449,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u116 Z2923 116),(R Z5815 u127 127),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4456 u117 117),(R Z7158 u40 40),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1207 u20 20) u23 23),Z5048,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2083,(R (R Z5528 u93 93) u117 117),Z2083,Z2083⟩,⟨Z3317,Z6048,Z3317,Z3317⟩⟩,⟨⟨(R (R Z568 u16 16) u44 44),Z4744,Z7516,(R (R Z568 u16 16) u44 44)⟩,⟨Z1388,(R (R Z5267 u102 102) u127 127),Z1388,Z1388⟩,⟨Z2403,Z5619,Z2403,Z2403⟩,⟨Z3505,(R Z6432 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4858 u102 102) u127 127),(R (R Z7736 u28 28) u40 40),(R u1 Z814 1)⟩,⟨(R u80 Z1640 80),(R Z5351 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2644 116),(R Z5698 u117 117),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3763,(R Z6759 u40 40),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4240 u117 117),(R Z6992 u28 28),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R Z1047 u5 5) u23 23),Z4986,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u116 Z1860 116),Z5476,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2962 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4528 u102 102),Z7232,(R u65 Z424 65)⟩,⟨Z1235,(R Z5207 u127 127),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5556 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3341,(R Z6132 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z4783 u127 127),(R Z7578 u28 28),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u84 Z1434 84),Z5295,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5635,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3570,Z6512,Z3570,Z3570⟩⟩,⟨⟨Z869,Z4891,(R Z7782 u40 40),Z869⟩,⟨(R u1 Z1674 1),(R (R Z5372 u102 102) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5724 u102 102) u127 127),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3826,(R Z6829 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z6873,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z4932,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1758 106),(R Z5413 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2830,(R (R Z5746 u102 102) u127 127),Z2830,Z2830⟩⟩,⟨⟨Z290,(R Z4328 u102 102),Z7083,Z290⟩,⟨Z1119,(R Z5009 u102 102),Z1119,Z1119⟩,⟨Z1977,Z5496,Z1977,Z1977⟩,⟨Z3071,(R Z5864 u117 117),Z3071,Z3071⟩⟩,⟨⟨Z480,(R Z4644 u109 109),Z7280,Z480⟩,⟨Z1319,(R Z5232 u93 93),Z1319,Z1319⟩,⟨(R u108 Z2274 108),(R Z5579 u93 93),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3415,Z6240,Z3415,Z3415⟩⟩,⟨⟨(R u46 Z659 46),(R Z4820 u93 93),(R Z7645 u28 28),(R u46 Z659 46)⟩,⟨Z1556,(R Z5319 u109 109),Z1556,Z1556⟩,⟨(R u121 Z2547 121),(R Z5657 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z6644,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4038,Z6900,(R u1 Z36 1)⟩,⟨Z969,Z4954,Z969,Z969⟩,⟨(R Z1791 u3 3),Z5434,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5800,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4392 u93 93) u109 109),(R Z7123 u40 40),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R (R Z5035 u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5514 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3231,Z5988,Z3231,Z3231⟩⟩,⟨⟨(R Z519 u3 3),(R Z4714 u117 117),Z7364,(R Z519 u3 3)⟩,⟨(R Z1365 u28 28),(R Z5250 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2304 46),Z5596,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3446,Z6368,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z4844,(R (R Z7692 u28 28) u40 40),(R u7 Z725 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5337 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2625,(R (R Z5683 u109 109) u117 117),Z2625,Z2625⟩,⟨Z3722,(R Z6726 u40 40),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,Z6953,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4973 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1847 116),(R Z5453 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2945 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4478,(R Z7178 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1212,(R (R Z5053 u117 117) u127 127),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5533 u93 93) u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3321,(R Z6064 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4748,(R Z7528 u28 28),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1392,Z5280,Z1392,Z1392⟩,⟨Z2411,Z5623,Z2411,Z2411⟩,⟨Z3521,(R Z6456 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),(R Z4872 u117 117),(R Z7748 u28 28),(R u1 Z825 1)⟩,⟨(R u80 Z1644 80),Z5356,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2649 116),(R Z5702 u117 117),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3780,Z6794,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4252 u127 127),(R Z7000 u28 28),(R (R Z166 u3 3) u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4991 u102 102),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5480 u127 127),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3019 57),(R (R Z5836 u109 109) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4546 u102 102),(R Z7248 u28 28),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R Z5211 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2217 108),(R (R Z5561 u93 93) u109 109),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3355,(R Z6152 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z4791 u109 109),(R Z7590 u28 28),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1443,(R Z5302 u127 127),Z1443,Z1443⟩,⟨(R u108 Z2485 108),(R Z5639 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3578,(R Z6536 u28 28),Z3578,Z3578⟩⟩,⟨⟨Z883,(R Z4897 u127 127),(R Z7809 u40 40),Z883⟩,⟨(R u65 Z1694 65),Z5385,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3830,(R Z6839 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,Z6885,(R u65 Z23 65)⟩,⟨Z910,Z4937,Z910,Z910⟩,⟨Z1767,(R (R Z5420 u93 93) u102 102),Z1767,Z1767⟩,⟨Z2839,(R (R Z5751 u102 102) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R Z297 u102 102),Z4344,Z7095,(R Z297 u102 102)⟩,⟨Z1125,Z5022,Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z5501,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5868 u127 127),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),Z4654,(R Z7310 u28 28),(R u106 Z485 106)⟩,⟨Z1331,(R Z5236 u102 102),Z1331,Z1331⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3424,(R Z6256 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z681 80),(R Z4824 u93 93),Z7654,(R u80 Z681 80)⟩,⟨Z1563,(R Z5323 u117 117),Z1563,Z1563⟩,⟨Z2570,(R Z5661 u102 102),Z2570,Z2570⟩,⟨Z3645,Z6672,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4060,Z6906,(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4959,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1814,Z5438,Z1814,Z1814⟩,⟨(R u116 Z2905 116),(R Z5806 u127 127),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z334,(R (R Z4406 u93 93) u117 117),(R Z7131 u28 28),Z334⟩,⟨Z1196,Z5039,Z1196,Z1196⟩,⟨Z2074,(R Z5519 u93 93),Z2074,Z2074⟩,⟨(R (R Z3235 u61 61) u64 64),Z6004,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4722,Z7385,Z535⟩,⟨Z1375,(R Z5257 u127 127),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5601 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3489,Z6400,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z803 80),(R Z4848 u127 127),(R Z7707 u40 40),(R u80 Z803 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5341 u102 102),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2632,Z5687,Z2632,Z2632⟩,⟨Z3752,Z6742,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z87,Z4208,Z6971,Z87⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4977 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5458 u102 102),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2954 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4488,(R Z7205 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R Z5194 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2125 121),(R (R Z5537 u93 93) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,(R Z6084 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R u108 Z576 108),Z4775,(R Z7541 u40 40),(R u108 Z576 108)⟩,⟨Z1423,(R Z5284 u127 127),Z1423,Z1423⟩,⟨Z2417,(R Z5627 u109 109),Z2417,Z2417⟩,⟨Z3545,Z6472,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R Z4880 u109 109),(R Z7756 u28 28),(R u65 Z847 65)⟩,⟨(R u80 Z1651 80),(R Z5362 u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2656,(R Z5707 u127 127),Z2656,Z2656⟩,⟨Z3787,Z6807,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4272 u102 102),Z7016,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z4996,Z1077,Z1077⟩,⟨Z1885,(R (R Z5484 u109 109) u117 117),Z1885,Z1885⟩,⟨(R u57 Z3029 57),Z5844,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z443,Z4594,(R (R Z7252 u28 28) u40 40),Z443⟩,⟨(R u121 Z1270 121),Z5216,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2222 108),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,Z6180,Z3373,Z3373⟩⟩,⟨⟨Z611,(R Z4798 u127 127),(R Z7596 u28 28),Z611⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5306 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5643 u117 117),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3593,(R Z6560 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z887 u20 20),Z4901,(R Z7834 u40 40),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R (R Z5393 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z5732 u102 102),Z2735,Z2735⟩,⟨Z3854,(R Z6847 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,Z6890,(R u65 Z28 65)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z4943,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1773,(R Z5425 u93 93),Z1773,Z1773⟩,⟨Z2858,(R Z5791 u109 109),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),Z4358,(R Z7102 u40 40),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z5026,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3195 126),(R Z5872 u127 127),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z496,Z4668,Z7326,Z496⟩,⟨(R Z1339 u122 122),Z5241,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5587 u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3430,Z6272,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z692 80),Z4832,(R Z7668 u40 40),(R u80 Z692 80)⟩,⟨(R Z1577 u23 23),(R Z5328 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5674,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3653,Z6713,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,Z6918,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),Z4963,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1818,(R Z5442 u127 127),Z1818,Z1818⟩,⟨Z2914,(R Z5811 u117 117),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R Z7147 u40 40),(R u71 Z361 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5043 u117 117),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R Z2079 u102 102),(R (R Z5524 u93 93) u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3304 126),Z6028,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4735,(R Z7502 u28 28),(R Z544 u79 79)⟩,⟨Z1384,(R Z5262 u102 102),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5605 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3498,Z6416,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z4854 u102 102),(R Z7724 u40 40),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u80 Z1635 80),Z5346,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2637 u52 52),Z5691,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3757,Z6753,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4224 u109 109),(R Z6982 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4982,Z1032,Z1032⟩,⟨(R u116 Z1856 116),(R Z5462 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2958 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4510 u127 127),Z7221,(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),(R Z5200 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3333,Z6108,Z3333,Z3333⟩⟩,⟨⟨(R u108 Z581 108),Z4779,(R Z7558 u40 40),(R u108 Z581 108)⟩,⟨(R u84 Z1429 84),(R Z5289 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2427,(R (R Z5631 u109 109) u127 127),Z2427,Z2427⟩,⟨Z3563,(R Z6496 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),Z4886,Z7770,(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5367 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z5720 u102 102),Z2665,Z2665⟩,⟨Z3806,(R Z6813 u40 40),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z247,Z4292,Z7026,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),Z5000,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1895 u5 5),Z5488,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u57 Z3033 57),(R (R Z5849 u117 117) u127 127),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4624 u109 109),Z7258,(R Z462 u42 42)⟩,⟨(R Z1282 u93 93),(R Z5221 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2226,(R Z5570 u93 93),Z2226,Z2226⟩,⟨Z3382,(R Z6196 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z621 u5 5),Z4808,Z7612,(R Z621 u5 5)⟩,⟨(R u126 Z1539 126),Z5310,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2512 57),(R Z5648 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z6580,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z894 84),(R Z4923 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1713,Z5397,Z1713,Z1713⟩,⟨(R u126 Z2809 126),(R Z5736 u102 102),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3861,Z6855,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37768 ok37768)
