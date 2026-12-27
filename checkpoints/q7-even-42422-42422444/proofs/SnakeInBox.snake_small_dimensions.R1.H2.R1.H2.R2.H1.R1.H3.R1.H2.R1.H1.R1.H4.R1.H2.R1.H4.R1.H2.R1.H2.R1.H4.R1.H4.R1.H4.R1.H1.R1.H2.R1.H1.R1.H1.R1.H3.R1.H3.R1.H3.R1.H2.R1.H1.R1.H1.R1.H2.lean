import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s26753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035944469373550603) (lf 90117) (lf 90117)) (node (lf 1315075282931302404) (lf 8486466149786613104704) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (lf 210014640521278)) (node (node (lf 1155085) (lf 8265105198911463276568) (lf 1155085) (lf 1155085)) (node (lf 96768634470540) (lf 1130525561388253192) (lf 96768634470540) (lf 96768634470540)) (node (lf 135804653084887) (lf 7969759136447480545306) (lf 135804653084887) (lf 135804653084887)) (lf 3227961)) (node (node (lf 29139004497941) (lf 7896071249239915102252) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517749035156) (lf 138002265882656) (lf 99517749035156) (lf 99517749035156)) (node (lf 105784551419033653416149022) (lf 1071965570348154950) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506557)) (node (node (lf 118757524684948) (lf 1116991671688314932) (lf 118757524684948) (lf 118757524684948)) (node (lf 5033746499) (lf 1130525565549002822) (lf 5033746499) (lf 5033746499)) (lf 7315497005) (lf 98965375369268))) (node (node (node (lf 1204359) (lf 9329000538) (lf 1204359) (lf 1204359)) (node (lf 12282290339) (lf 1117004865827717196) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 972854491231813644) (lf 5436465227) (lf 5436465227)) (lf 3178765)) (node (node (lf 385041) (lf 8486313007608072929308) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 137998105378828) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 7305676356389798494246) (lf 66526426882133) (lf 66526426882133)) (lf 3342663)) (node (node (lf 117110136316053) (lf 1116987273641672748) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705077) (lf 1130496976098770982) (lf 8120705077) (lf 8120705077)) (lf 123710025179345) (lf 864774700667502616)) (node (node (lf 10403070090) (lf 105565330948160) (lf 10403070090) (lf 10403070090)) (node (lf 14295867589) (lf 5460866824533992112136) (lf 14295867589) (lf 14295867589)) (lf 811091) (lf 116560447463508))) (node (node (node (lf 9463472261) (lf 819749700382326808) (lf 9463472261) (lf 9463472261)) (node (lf 11812503688) (lf 9150621006130030886998) (lf 11812503688) (lf 11812503688)) (node (lf 15101206673) (lf 7453178241490100633620) (lf 15101206673) (lf 15101206673)) (lf 3244315)) (node (node (lf 3288473613) (lf 8486367050803601473564) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 1130494776001740822) (lf 12953460911) (lf 12953460911)) (node (lf 123709622509781) (lf 7969903260431649685546) (lf 123709622509781) (lf 123709622509781)) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 864790088797077556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124077) (lf 1130517867088445482) (lf 4094124077) (lf 4094124077)) (lf 1851556) (lf 85771235573788)) (node (node (lf 2214846487) (lf 1117019163639873638) (lf 2214846487) (lf 2214846487)) (node (lf 7047012421) (lf 7305676339897124077576) (lf 7047012421) (lf 7047012421)) (lf 958517) (lf 116557561364538))) (node (node (node (lf 1368199) (lf 100065759412248) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 138003608412254) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510599237829) (lf 747680004065984534) (lf 121510599237829) (lf 121510599237829)) (lf 3244331)) (node (node (lf 1812111379) (lf 7527082324569524437036) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 1130507970409906202) (lf 3959840787) (lf 3959840787)) (node (lf 1558297154224275530) (lf 1071961172301643838) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342703)) (node (node (lf 1677910025) (lf 8486457135990288580660) (lf 1677910025) (lf 1677910025)) (node (lf 105565935550638) (lf 1130514569895690302) (lf 105565935550638) (lf 105565935550638)) (lf 1108016365720846502) (lf 94567328858156)) (node (node (lf 87046201075363972919787536) (lf 7114276922) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12101532530699875680264) (lf 7969930263337716285448) (lf 12101532530699875680264) (lf 12101532530699875680264)) (lf 8121032793) (lf 1035933476472012864)))) (node (node (node (node (lf 286731) (lf 117656804606038) (lf 286731) (lf 286731)) (node (lf 1417381) (lf 1035933474257322048) (lf 1417381) (lf 1417381)) (node (lf 59928551710733) (lf 666609717644263436) (lf 59928551710733) (lf 59928551710733)) (lf 3219847)) (node (node (lf 42334217805837) (lf 9150593950447406153752) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 1130485979237498892) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 7969903251635556663322) (lf 118211661586583) (lf 118211661586583)) (lf 3391803)) (node (node (lf 46732801122309) (lf 9150449846254446313516) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617327796375) (lf 138003608223776) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034212566) (lf 972891875701358672) (lf 15034212566) (lf 15034212566)) (lf 3408255)) (node (node (lf 1269787) (lf 117659958689850) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1130522267282505802) (lf 13624713411) (lf 13624713411)) (lf 7449960527) (lf 1035926877187244043))) (node (node (node (lf 1335435) (lf 123154631311456) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 963886874530332756) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 7969759128750899150860) (lf 5302214727) (lf 5302214727)) (lf 3211535)) (node (node (lf 647199) (lf 864791194482769948) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 137998641659924) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 855775195645329446) (lf 53332287348761) (lf 53332287348761)) (lf 3457357)) (node (node (lf 117110136283269) (lf 9150620983040286703660) (lf 117110136283269) (lf 117110136283269)) (node (lf 171531867521048) (lf 1130512369261789222) (lf 171531867521048) (lf 171531867521048)) (lf 123709958062288) (lf 83572212580376)) (node (node (lf 15944730714125) (lf 1117004869988712524) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 5534689829625983565832) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023651) (lf 12214952026))) (node (node (node (lf 10000375941) (lf 819754098428903448) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1117019159478976602) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 792714901499150356) (lf 6107619411) (lf 6107619411)) (lf 3178785)) (node (node (lf 3288604689) (lf 9150539909450900865052) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1130512368188047382) (lf 11879686289) (lf 11879686289)) (node (lf 123709622509721) (lf 7969849220534656024624) (lf 123709622509721) (lf 123709622509721)) (lf 3277151)) (node (node (lf 118209782145171) (lf 7822284277342989189172) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 1130534359763107882) (lf 4362575901) (lf 4362575901)) (lf 1892455) (lf 1035913685531148316)) (node (node (lf 4228112411) (lf 105559156588602) (lf 4228112411) (lf 4228112411)) (node (lf 5436399625) (lf 8191210127429340741640) (lf 5436399625) (lf 5436399625)) (lf 8121147479) (lf 126450682773515))) (node (node (node (lf 10268778629) (lf 1116992773347541016) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 1130485978969063432) (lf 26941055082509) (lf 26941055082509)) (node (lf 990910679573217476) (lf 7674728322658879438870) (lf 990910679573217476) (lf 990910679573217476)) (lf 3522861)) (node (node (lf 10134659219) (lf 9150395803058917769260) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1130517866014703642) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 8191291225207982391364) (lf 15101305045) (lf 15101305045)) (lf 3375481)) (node (node (lf 2214797333) (lf 8265105214304626065460) (lf 2214797333) (lf 2214797333)) (node (lf 4362592305) (lf 138001460822078) (lf 4362592305) (lf 4362592305)) (lf 9076870067985174806694) (lf 94567328989228)) (node (node (lf 2886000675) (lf 136347495776314) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 972852293282758664) (lf 50032947060803) (lf 50032947060803)) (lf 16712122584) (lf 1116998270033264704)))) (node (node (node (node (lf 548899) (lf 1035945568885194763) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 1008911876761583680) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 7010456379322219577356) (lf 114912724082829) (lf 114912724082829)) (lf 3285391)) (node (node (lf 112710479126669) (lf 819749700650762268) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 1130494775330652172) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 972874282441244704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244351)) (node (node (lf 117108257235091) (lf 9150503889449974857772) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 1130494776941264932) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018337) (lf 1071975465952804952) (lf 53332690018337) (lf 53332690018337)) (lf 12214951943)) (node (node (lf 50031738740763) (lf 12214681658) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 1130525566220091472) (lf 14161600707) (lf 14161600707)) (lf 16040730801) (lf 1116991672695062580))) (node (node (node (lf 1597603) (lf 1117019159478976523) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 1117009263874228308) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 972854492306014220) (lf 7449731143) (lf 7449731143)) (lf 3178773)) (node (node (lf 1187975) (lf 100066027978780) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1130507970007253012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332377) (lf 972868785957175334) (lf 53332287332377) (lf 53332287332377)) (lf 3391829)) (node (node (lf 7822230218758660702340) (lf 918834391621926964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 1130525563401519142) (lf 34638576050203) (lf 34638576050203)) (lf 6913024067) (lf 1035911484024225803)) (node (node (lf 10478020867438799912972) (lf 116560447225940) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98531217821735768159698950) (lf 675614713043927048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056403) (lf 126456051843083))) (node (node (node (lf 13221666949) (lf 8486313005409049673752) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1117019159479009382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134467) (lf 1071938082556870676) (lf 14430134467) (lf 14430134467)) (lf 3178789)) (node (node (lf 11879456909) (lf 1116978477548650524) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1130525562327777302) (lf 11879686289) (lf 11879686289)) (node (lf 136903762026649) (lf 7674737351848366751806) (lf 136903762026649) (lf 136903762026649)) (lf 3440993)) (node (node (lf 963870385950048390) (lf 8486367063997741006900) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 1130514568956166192) (lf 1564735) (lf 1564735)) (lf 56631493189671) (lf 810742500255236140)) (node (node (lf 6375858207) (lf 1116998268757737530) (lf 6375858207) (lf 6375858207)) (node (lf 7047094341) (lf 7674728314962298044424) (lf 7047094341) (lf 7047094341)) (lf 16712130791) (lf 9329000506))) (node (node (node (lf 106507) (lf 864774697379168280) (lf 106507) (lf 106507)) (node (lf 90673421238057828838834188) (lf 1130496974085505032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573102740) (lf 765696601867157530) (lf 990910679573102740) (lf 990910679573102740)) (lf 3260721)) (node (node (lf 10403111059) (lf 954863188104085548) (lf 10403111059) (lf 10403111059)) (node (lf 3557187621) (lf 137999044902938) (lf 3557187621) (lf 3557187621)) (node (lf 14832803997) (lf 909835983359918150) (lf 14832803997) (lf 14832803997)) (lf 3506553)) (node (node (lf 5972959257) (lf 1008905279020679220) (lf 5972959257) (lf 5972959257)) (node (lf 12953567408) (lf 1130517868833275972) (lf 12953567408) (lf 12953567408)) (lf 61030076801099) (lf 98965106671668)) (node (node (lf 11476967587) (lf 9150503900445091135552) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 666609712812425228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056413) (lf 1035940071326973963)))) (node (node (node (node (lf 1204357) (lf 126452897726554) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1116998268758081600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989769924) (lf 792710503452639244) (lf 990906280989769924) (lf 990906280989769924)) (lf 3211529)) (node (node (lf 7527046280383705464964) (lf 9150359765465805717532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1130512367516958732) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 130849266532384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 99516339658901) (lf 9150539918246993887276) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986125593821334) (lf 1130512369127571492) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1585320401457315872) (lf 810731505138958360)) (node (node (lf 85232590957989897477251082) (lf 963875885588070464) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5704884293) (lf 1130534362850115672) (lf 5704884293) (lf 5704884293)) (lf 15973613744) (lf 105565331185728))) (node (node (node (lf 1409359877) (lf 819740904289173528) (lf 1409359877) (lf 1409359877)) (node (lf 11812520100) (lf 1035945568885227606) (lf 11812520100) (lf 11812520100)) (node (lf 12396644407632502292496) (lf 8191029990041315360788) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227927)) (node (node (lf 95667176423558) (lf 85767947239452) (lf 95667176423558) (lf 95667176423558)) (node (lf 1369129474381430800) (lf 1130534358286712852) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8120967257) (lf 7969885246033140170794) (lf 8120967257) (lf 8120967257)) (lf 3359063)) (node (node (lf 10256524826167014998022) (lf 1008906384169500724) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11584834534455803985946) (lf 1130507971483648042) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1859747) (lf 774704907143184412)) (node (node (lf 120956816408716) (lf 136351656640602) (lf 120956816408716) (lf 120956816408716)) (node (lf 126458200121478) (lf 74773770272776) (lf 126458200121478) (lf 126458200121478)) (lf 1728691) (lf 136351656763512))) (node (node (node (lf 319495) (lf 864791194214334488) (lf 319495) (lf 319495)) (node (lf 95669055742090) (lf 137999716098084) (lf 95669055742090) (lf 95669055742090)) (node (lf 12544308436063486623812) (lf 8191327227616722354196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260711)) (node (node (lf 14027202705) (lf 1116978477548781596) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1130494776270176282) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454570648) (lf 936853183077679166) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3457387)) (node (node (lf 1677910037) (lf 918833287144243252) (lf 1677910037) (lf 1677910037)) (node (lf 106115691372719) (lf 138000521297968) (lf 106115691372719) (lf 106115691372719)) (lf 135805726941383) (lf 864785695783780396)) (node (node (lf 53330676293657) (lf 117653784674362) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047159889) (lf 7969885227341442498568) (lf 7047159889) (lf 7047159889)) (lf 16577781943) (lf 954868683447631936))) (node (node (node (lf 1155211) (lf 9150503878454858579992) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1130512367248523272) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 972862187813208090) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424565)) (node (node (lf 14161240211) (lf 94564040261676) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 138000118136864) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338139) (lf 936857581124190278) (lf 6510338139) (lf 6510338139)) (lf 3391869)) (node (node (lf 119307280507017) (lf 1008905279691817012) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581232) (lf 1130534361507938372) (lf 1581232) (lf 1581232)) (lf 13355938164705535475754) (lf 918833289358835764)) (node (node (lf 15235080355) (lf 954868681233039424) (lf 15235080355) (lf 15235080355)) (node (lf 112163810721930) (lf 6493920523659648335884) (lf 112163810721930) (lf 112163810721930)) (lf 7986733119) (lf 963886877818667092))))) (node (node (node (node (node (lf 155653) (lf 116557561544788) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 963875880487796800) (lf 1351843) (lf 1351843)) (node (lf 59928820162635) (lf 7674512144379207122956) (lf 59928820162635) (lf 59928820162635)) (lf 210014103650366)) (node (node (lf 24740152582149) (lf 9150548914451132366872) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119165653132) (lf 137997836943368) (lf 95119165653132) (lf 95119165653132)) (node (lf 122610110881943) (lf 8191120065332397817882) (lf 122610110881943) (lf 122610110881943)) (lf 3277113)) (node (node (lf 46731190542357) (lf 8265006130714777223212) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148048020) (lf 138002668584992) (lf 12148048020) (lf 12148048020)) (node (lf 15034212566) (lf 8191327257303536304202) (lf 15034212566) (lf 15034212566)) (lf 3539325)) (node (node (lf 972861642219094152) (lf 105565330604090) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5570650179) (lf 138001997692998) (lf 5570650179) (lf 5570650179)) (lf 1957999) (lf 1008905281637974068))) (node (node (node (lf 1335431) (lf 136348502523994) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 1008918473831350348) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 7969732107153134878732) (lf 5436465223) (lf 5436465223)) (lf 3195149)) (node (node (lf 647185) (lf 810733701947621404) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1130534357749841932) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 8781415882289246978086) (lf 48934106603545) (lf 48934106603545)) (lf 3408201)) (node (node (lf 99516339626117) (lf 8486511174787770613804) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120606745) (lf 1130500274633703462) (lf 8120606745) (lf 8120606745)) (lf 123709890961617) (lf 918817896196046872)) (node (node (lf 1286173) (lf 1116998272918945856) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 5534653800828964536328) (lf 117111747289221) (lf 117111747289221)) (lf 679987) (lf 116560447496276))) (node (node (node (lf 10000343173) (lf 7084324427007554584600) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1035951066443415642) (lf 1400875) (lf 1400875)) (node (lf 123159329734800) (lf 7969687075554907602964) (lf 123159329734800) (lf 123159329734800)) (lf 3375389)) (node (node (lf 2214731785) (lf 864776897476165660) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 1130496975025029142) (lf 1450159) (lf 1450159)) (node (lf 136903762043093) (lf 8191264189316566958122) (lf 136903762043093) (lf 136903762043093)) (lf 3440987)) (node (node (lf 100615582834835) (lf 98963160514612) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124061) (lf 1130522265135022122) (lf 4094124061) (lf 4094124061)) (lf 15168209060) (lf 864776894657298439)) (node (node (lf 4228128799) (lf 136351656640618) (lf 4228128799) (lf 4228128799)) (node (lf 4765294601) (lf 8781415865796572561416) (lf 4765294601) (lf 4765294601)) (lf 2023543) (lf 9060433978))) (node (node (node (lf 1630343) (lf 1008906382290452504) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 138004682154094) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237781) (lf 891795194289324054) (lf 121510599237781) (lf 121510599237781)) (lf 3260715)) (node (node (lf 1812127763) (lf 7896017206044386557996) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 1130511268944838682) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275482) (lf 7674737355146901635140) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3482023)) (node (node (lf 48929945346057) (lf 954862084163272756) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819284142) (lf 1130517868430622782) (lf 12819284142) (lf 12819284142)) (lf 1071983720075411622) (lf 1008900883859898412)) (node (node (lf 1335331) (lf 1117015860944044090) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8191291192222633558024) (lf 1663051) (lf 1663051)) (lf 13872496543863466164312) (lf 1035933474257109003)))) (node (node (node (node (lf 548875) (lf 117657073041494) (lf 548875) (lf 548875)) (node (lf 1482917) (lf 105560230543424) (lf 1482917) (lf 1482917)) (node (lf 12249124496039062568972) (lf 8781316788803793485836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 9150620972045170425880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1130488178260787212) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 8191264180520473935898) (lf 122609976533143) (lf 122609976533143)) (lf 3506491)) (node (node (lf 83417800140907063963435012) (lf 7822338316140471222316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 7852589088) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827030) (lf 999913473465630800) (lf 1827030) (lf 1827030)) (lf 3441023)) (node (node (lf 50029859676187) (lf 12214550586) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161584323) (lf 1130525565817438282) (lf 14161584323) (lf 14161584323)) (lf 13503516619794991923246) (lf 1035926879670681652))) (node (node (node (lf 1597579) (lf 1117015861950873696) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 8265105231896812109908) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 7969786150348663422988) (lf 6375989323) (lf 6375989323)) (lf 3244303)) (node (node (lf 647215) (lf 918834390011314204) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 1130494775867523092) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 7453376409769309945894) (lf 8120901719) (lf 8120901719)) (lf 3490125)) (node (node (lf 6641530511650192507012) (lf 1116987273641803820) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638710399003) (lf 1130514568285077542) (lf 34638710399003) (lf 34638710399003)) (lf 123709823844560) (lf 1008889885857349639)) (node (node (lf 18143888187405) (lf 116560447094868) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 666607513789169672) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 123157517230176))) (node (node (node (lf 11074117765) (lf 7527082313574408159256) (lf 11074117765) (lf 11074117765)) (node (lf 32438747488291) (lf 136347495776346) (lf 32438747488291) (lf 32438747488291)) (node (lf 14430150867) (lf 855765297221861396) (lf 14430150867) (lf 14430150867)) (lf 3244321)) (node (node (lf 5436088337) (lf 963856088204754972) (lf 5436088337) (lf 5436088337)) (node (lf 1450157) (lf 1130514567211335702) (lf 1450157) (lf 1450157)) (node (lf 136903762043033) (lf 8191246178216592326704) (lf 136903762043033) (lf 136903762043033)) (lf 3318163)) (node (node (lf 819738705199775878) (lf 7896071253637961613364) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074925) (lf 1130507971886301232) (lf 4094074925) (lf 4094074925)) (lf 61029942616135) (lf 85771235967004)) (node (node (lf 6375596059) (lf 1008911876090232890) (lf 6375596059) (lf 6375596059)) (node (lf 7047159879) (lf 855758702970912776) (lf 7047159879) (lf 7047159879)) (lf 974951) (lf 126453166161978))) (node (node (node (lf 10268844169) (lf 864774695634288664) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416781) (lf 1130488177992351752) (lf 59926672416781) (lf 59926672416781)) (node (lf 990910679573217428) (lf 8191246163922941165590) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178801)) (node (node (lf 10403094675) (lf 100067101327404) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1130522264061280282) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 936856481612562500) (lf 15101305037) (lf 15101305037)) (lf 3408249)) (node (node (lf 1677893641) (lf 8486466143189543338036) (lf 1677893641) (lf 1677893641)) (node (lf 4362592289) (lf 1130534361105285182) (lf 4362592289) (lf 4362592289)) (lf 8121032807) (lf 1116987274916986924)) (node (node (lf 3422904355) (lf 8265060184905422045248) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 999873891047030792) (lf 58829979623499) (lf 58829979623499)) (lf 2040024) (lf 954875280517398604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010364392734806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 9150593972437638709312) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 7453178237092054122508) (lf 112713566560397) (lf 112713566560397)) (lf 3318163)) (node (node (lf 112711552966797) (lf 774704901707366428) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 1130496974353940492) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571222) (lf 972881979022753824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277119)) (node (node (lf 99516339626131) (lf 8265096202707324796972) (lf 99516339626131) (lf 99516339626131)) (node (lf 855784546461073558) (lf 1130496975964553252) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332689952801) (lf 702645114081869848)) (node (node (lf 50031738707987) (lf 136351656640570) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 138002668781648) (lf 15235342531) (lf 15235342531)) (lf 1949904) (lf 1116991672963498036))) (node (node (node (lf 7158066364012550996100) (lf 1117019160754192486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 9150593983432754987092) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 675621310113693716) (lf 7449862223) (lf 7449862223)) (lf 3195157)) (node (node (lf 1433745) (lf 1116992773615976476) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1130512368053829652) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 7305703380186586021930) (lf 8120901717) (lf 8120901717)) (lf 3424597)) (node (node (lf 7822230220957683957892) (lf 954863188640956468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 32439015923739) (lf 137999850209318) (lf 32439015923739) (lf 32439015923739)) (lf 6913024035) (lf 83572212711448)) (node (node (lf 86322065875085) (lf 1117009268035223636) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044291) (lf 7969669054559328321544) (lf 127008023044291) (lf 127008023044291)) (lf 2056371) (lf 126456052146278))) (node (node (node (lf 13221798021) (lf 810731502924365848) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 137998105485324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134419) (lf 7305676346494193844244) (lf 14430134419) (lf 14430134419)) (lf 3162407)) (node (node (lf 14026940557) (lf 9150593952646429409308) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 1130534358420930582) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930329) (lf 8191246185913173721150) (lf 136904298930329) (lf 136904298930329)) (lf 3490145)) (node (node (lf 1253401) (lf 864790091615698996) (lf 1253401) (lf 1253401)) (node (lf 4362592315) (lf 1130517867491098672) (lf 4362592315) (lf 4362592315)) (lf 61029808136231) (lf 100067101990956)) (node (node (lf 35736342732825) (lf 112156226453562) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436383241) (lf 7969876220142187741192) (lf 5436383241) (lf 5436383241)) (lf 16712130775) (lf 136348502523962))) (node (node (node (lf 221195) (lf 8265006119719660945432) (lf 221195) (lf 221195)) (node (lf 90673421238059478307602444) (lf 1130500272620437512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 792718200034033690) (lf 1761367) (lf 1761367)) (lf 3309873)) (node (node (lf 12013723795) (lf 100067101720620) (lf 12013723795) (lf 12013723795)) (node (lf 3557187605) (lf 1130534358689366042) (lf 3557187605) (lf 3557187605)) (node (lf 14832738461) (lf 8781560015069509140550) (lf 14832738461) (lf 14832738461)) (lf 3187075)) (node (node (lf 5972893705) (lf 98963160776756) (lf 5972893705) (lf 5972893705)) (node (lf 12953567408) (lf 1130522266879852612) (lf 12953567408) (lf 12953567408)) (lf 61030076604459) (lf 98965375107124)) (node (node (lf 12013838499) (lf 7896161332227578953792) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 6051198665889813790732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2048220) (lf 112159515033676)))) (node (node (node (node (lf 1335429) (lf 126450683035659) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 954875278302806092) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 990906280989769868) (lf 855760899175350284) (lf 990906280989769868) (lf 990906280989769868)) (lf 3227913)) (node (node (lf 7527046286980976582794) (lf 819754098697338908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 1130514566540247052) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 7305676355290286866468) (lf 1777753) (lf 1777753)) (lf 3162439)) (node (node (lf 117108525703317) (lf 8486466138791496826924) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220062870) (lf 1130514568150859812) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401457250336) (lf 100065759780888)) (node (node (lf 85232590957989897410068490) (lf 105565330817088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 138003608305758) (lf 117111747289283) (lf 117111747289283)) (lf 1704112) (lf 105565330604043))) (node (node (node (lf 2483101701) (lf 7084252369413516525592) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 1117010363385856086) (lf 96768164659336) (lf 96768164659336)) (node (lf 15101206733) (lf 693635708623208468) (lf 15101206733) (lf 15101206733)) (lf 3277079)) (node (node (lf 1187857) (lf 85769020981276) (lf 1187857) (lf 1187857)) (node (lf 1369129474381414416) (lf 1130488178931875862) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6510288921) (lf 8191246174918057443370) (lf 6510288921) (lf 6510288921)) (lf 3424599)) (node (node (lf 84023517438318590189256710) (lf 1035927981933772852) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584825526706189451290) (lf 1130511270018580522) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15504007363) (lf 810733703893778460)) (node (node (lf 990878240020267148) (lf 1035951071812173920) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575395639430) (lf 6272640657369000624136) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1126035161941164210) (lf 136351656796280))) (node (node (node (lf 581639) (lf 918834389742878744) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 138000118751274) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308436063486623764) (lf 972858890352525332) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309863)) (node (node (lf 936845489248239752) (lf 819754099771080748) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 765696606900404250) (lf 1466419) (lf 1466419)) (node (lf 1117015867454554264) (lf 8191327250706466537534) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3539307)) (node (node (lf 18143619768329) (lf 9150503893848021368884) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550638) (lf 1130534360165761072) (lf 105565935550638) (lf 105565935550638)) (lf 135805726941351) (lf 918828891043889196)) (node (node (lf 87045020344130017658339344) (lf 1117010363385823290) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973352457) (lf 8191246156226359771144) (lf 5973352457) (lf 5973352457)) (lf 16577650871) (lf 963875882433953856))) (node (node (node (lf 1269899) (lf 8265096191712208519192) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 1130514566271811592) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 7010510430214329516058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506485)) (node (node (lf 7748434236364146507923) (lf 94565114003500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 138000520839200) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 8191327255104513048646) (lf 6510338135) (lf 6510338135)) (lf 3416479)) (node (node (lf 119307280490633) (lf 9150593965840568942644) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 1130514570432561222) (lf 1597507) (lf 1597507)) (lf 13355938164705535279146) (lf 954862086377865268)) (node (node (lf 12013887651) (lf 9150539929242110165056) (lf 12013887651) (lf 12013887651)) (node (lf 13691871370) (lf 7010429357724455305228) (lf 13691871370) (lf 13691871370)) (lf 7449862207) (lf 116557561413716))))) (node (node (node (node (node (lf 286725) (lf 1117009264881107028) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 9150548936441364922432) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 7969660049559096819724) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 24740957921293) (lf 1008889885857890328) (lf 24740957921293) (lf 24740957921293)) (node (lf 96768634421388) (lf 1130534357481406472) (lf 96768634421388) (lf 96768634421388)) (node (lf 119311441649815) (lf 7305766421785276301338) (lf 119311441649815) (lf 119311441649815)) (lf 3309881)) (node (node (lf 46732801155093) (lf 8486367059599694495788) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 138003205521440) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034212566) (lf 972888577166475338) (lf 15034212566) (lf 15034212566)) (lf 3359103)) (node (node (lf 118757524684936) (lf 112162400469050) (lf 118757524684936) (lf 118757524684936)) (node (lf 6644392003) (lf 1130534361642156102) (lf 6644392003) (lf 6644392003)) (lf 7449960551) (lf 1008905281906409524))) (node (node (node (lf 1597575) (lf 136348770959450) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 9150593979034708475980) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 7305676342096147333132) (lf 6376005711) (lf 6376005711)) (lf 3244301)) (node (node (lf 385035) (lf 9150395794262824747036) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 1130485979774369812) (lf 11745452199) (lf 11745452199)) (node (lf 6510288983) (lf 7305766428382346068006) (lf 6510288983) (lf 6510288983)) (lf 3195211)) (node (node (lf 117108525670533) (lf 1008900881645305900) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120705049) (lf 1130507971215212582) (lf 8120705049) (lf 8120705049)) (lf 123709958095064) (lf 954846692946640920)) (node (node (lf 18143888236565) (lf 1008918478931624012) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931077) (lf 7969624018563054534664) (lf 13758931077) (lf 13758931077)) (lf 13651122103079349665842) (lf 117659959091286))) (node (node (node (lf 11074084997) (lf 7527046284777389129752) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 1117015860944044122) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 8781343814799604269076) (lf 5839167571) (lf 5839167571)) (lf 3490077)) (node (node (lf 3288473609) (lf 9150449837458353291292) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 1130500273559961622) (lf 12953460911) (lf 12953460911)) (node (lf 119311441764505) (lf 8191327239711350259754) (lf 119311441764505) (lf 119311441764505)) (lf 3473755)) (node (node (lf 118207768879251) (lf 1116991671687921716) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 1130525563669954602) (lf 4362575925) (lf 4362575925)) (lf 15168209060) (lf 85771235835932)) (node (node (lf 6375612447) (lf 918839882200645690) (lf 6375612447) (lf 6375612447)) (node (lf 5973352519) (lf 7305766411889671651336) (lf 5973352519) (lf 5973352519)) (lf 991351) (lf 9328869434))) (node (node (node (lf 1122313) (lf 1035927980054724632) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1130480481410842632) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 82470351667222) (lf 119311307415701) (lf 119311307415701)) (lf 3375405)) (node (node (lf 3422773267) (lf 8264952087519248678956) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 1130512368456482842) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224209946) (lf 7969885260326791331908) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359091)) (node (node (lf 5972893719) (lf 9150539922645040398388) (lf 5972893719) (lf 5972893719)) (node (lf 1581121) (lf 1130522266477199422) (lf 1581121) (lf 1581121)) (lf 1108012517094375590) (lf 1035922479140667403)) (node (node (lf 2617548835) (lf 126450951569466) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 936823496263729160) (lf 50033081294923) (lf 50033081294923)) (lf 2040054) (lf 105560230330375)))) (node (node (node (node (lf 286739) (lf 1008923973335646294) (lf 286739) (lf 286739)) (node (lf 1351813) (lf 1116998268757950528) (lf 1351813) (lf 1351813)) (node (lf 12249124497688531337228) (lf 7969669056758351577100) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3252619)) (node (node (lf 81000833945388945089052676) (lf 1116976278525526040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 137998104789004) (lf 4228259887) (lf 4228259887)) (node (lf 135804116066455) (lf 8191327230915257237530) (lf 135804116066455) (lf 135804116066455)) (lf 3522875)) (node (node (lf 86321931657363) (lf 8265060173910305767468) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322663) (lf 16845176864) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 999917871512141912) (lf 1843297) (lf 1843297)) (lf 3506559)) (node (node (lf 50029725442067) (lf 123157516910650) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 138002266128458) (lf 15235326147) (lf 15235326147)) (lf 16040911023) (lf 98965107064884))) (node (node (node (lf 1335443) (lf 1117015862219309152) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 9150548947436481200212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 8191246158425383026700) (lf 7449731147) (lf 7449731147)) (lf 3260687)) (node (node (lf 81605370723245044590002182) (lf 954863187030343708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1130496974890811412) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 8781559997477323096102) (lf 6510288981) (lf 6510288981)) (lf 3178833)) (node (node (lf 7822122132367603810436) (lf 100067638198324) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064422427) (lf 1130517866820010022) (lf 33539064422427) (lf 33539064422427)) (lf 1859683) (lf 1008889885857349643)) (node (node (lf 10478020867438799962132) (lf 1008922876978135124) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5839118407) (lf 6272559592575707807752) (lf 5839118407) (lf 5839118407)) (lf 2023603) (lf 123157517262944))) (node (node (node (lf 13221601413) (lf 7896017195049270280216) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 9150621011627589025888) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 909808493555613716) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 5436219409) (lf 9150548916650155622428) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 1130517865746268182) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 8191327243009885143088) (lf 136904298930389) (lf 136904298930389)) (lf 3375457)) (node (node (lf 963853893275631750) (lf 864790090541957172) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074909) (lf 1130511270421233712) (lf 4094074909) (lf 4094074909)) (lf 61029942616103) (lf 1116978478555529244)) (node (node (lf 4228112407) (lf 1035933474257109050) (lf 4228112407) (lf 4228112407)) (node (lf 5973270537) (lf 8781505937789120135176) (lf 5973270537) (lf 5973270537)) (lf 974935) (lf 7114014727))) (node (node (node (lf 684626317392527492) (lf 7527136356769936703512) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307651620) (lf 137997836353544) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 972894631594852500) (lf 8191291199919214952470) (lf 972894631594852500) (lf 972894631594852500)) (lf 3211569)) (node (node (lf 12013707411) (lf 864791195556511788) (lf 12013707411) (lf 12013707411)) (node (lf 819754100241744018) (lf 999883787524096026) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101304989) (lf 8191327254005001420868) (lf 15101304989) (lf 15101304989)) (lf 3424633)) (node (node (lf 2214797321) (lf 963869283418030132) (lf 2214797321) (lf 2214797321)) (node (lf 35738356162593) (lf 1130512371275055172) (lf 35738356162593) (lf 35738356162593)) (lf 61030211084363) (lf 100067638829108)) (node (node (lf 6644129827) (lf 8486421113790339317824) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 5534689831825006821388) (lf 58829979639883) (lf 58829979639883)) (lf 892989) (lf 112159514902604)))) (node (node (node (node (lf 1106053) (lf 1117010364661170262) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1035933474525855808) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 7969687071156861091852) (lf 121510062301381) (lf 121510062301381)) (lf 3514795)) (node (node (lf 6346382602072256233604) (lf 7084324429206577840156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1130500272888872972) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 999917870841004064) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309887)) (node (node (lf 117108525670547) (lf 8486457131592242069548) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161190) (lf 1130500274499485732) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332287299617) (lf 774702708119928856)) (node (node (lf 85231410240267290920763402) (lf 918839889314283584) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 1130534362313244752) (lf 15235375299) (lf 15235375299)) (lf 1949872) (lf 12214288391))) (node (node (node (lf 1089541) (lf 136348770959466) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 9150621005030519259220) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 6272568606372032331796) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 1433739) (lf 864776894657544220) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 1130514567077117972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973385241) (lf 7969786166841337839658) (lf 5973385241) (lf 5973385241)) (lf 3490133)) (node (node (lf 7822230220957885309060) (lf 963870387895713844) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834534455804051498) (lf 1130534359494672422) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1892579) (lf 1116976279532273688)) (node (node (lf 86321998758028) (lf 1117010367546851414) (lf 86321998758028) (lf 86321998758028)) (node (lf 117661100425350) (lf 8191029983444245594120) (lf 117661100425350) (lf 117661100425350)) (lf 1859795) (lf 12214952042))) (node (node (node (lf 73735) (lf 9150395792063801491480) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 137999045009434) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 963886882651390098) (lf 7969885233938512265236) (lf 963886882651390098) (lf 963886882651390098)) (lf 3211559)) (node (node (lf 11879456905) (lf 1035913683316555804) (lf 11879456905) (lf 11879456905)) (node (lf 1581233) (lf 137999044313114) (lf 1581233) (lf 1581233)) (node (lf 1117015867454570708) (lf 891817186803892286) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3514795)) (node (node (lf 18143619768341) (lf 9150449850652492824628) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228341791) (lf 1130522265537675312) (lf 4228341791) (lf 4228341791)) (lf 131407143526599) (lf 94567328596012)) (node (node (lf 53328528777241) (lf 112157300195386) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973254153) (lf 882780300735184904) (lf 5973254153) (lf 5973254153)) (lf 16712130743) (lf 136348770959418))) (node (node (node (lf 352267) (lf 8486367048604578218008) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1130507969201946632) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 855768595756744730) (lf 48934106488855) (lf 48934106488855)) (lf 3375413)) (node (node (lf 14161207443) (lf 1116992774689718316) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 137999715434528) (lf 4094074917) (lf 4094074917)) (node (lf 1826911) (lf 7969930297422576746566) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 84122774184073) (lf 1116991671688183860) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581246) (lf 1130525565414785092) (lf 1581246) (lf 1581246)) (lf 58830516477995) (lf 864790093561856052)) (node (node (lf 15235063971) (lf 8265096213702441074752) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 6124985642184786214924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986864223) (lf 1117004867103031372)))) (node (node (node (node (lf 1597573) (lf 126453166162010) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269638) (lf 9150539935839179931724) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 990904631520952460) (lf 891789696731185164) (lf 990904631520952460) (lf 990904631520952460)) (lf 3260681)) (node (node (lf 7527046286980775231620) (lf 810733698726395932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 1130517865075179532) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348821) (lf 7969759141945038684196) (lf 53332287348821) (lf 53332287348821)) (lf 3227975)) (node (node (lf 99516071190661) (lf 9150548925446248644652) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 137999715991588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401054597152) (lf 100065759813656)) (node (node (lf 10470252682) (lf 1008911881861857344) (lf 10470252682) (lf 10470252682)) (node (lf 13758931139) (lf 1130534363252768862) (lf 13758931139) (lf 13758931139)) (lf 958547) (lf 105565331218496))) (node (node (node (lf 4630585349) (lf 9150287705672744402968) (lf 4630585349) (lf 4630585349)) (node (lf 11141415048) (lf 8486511197877514797142) (lf 11141415048) (lf 11141415048)) (node (lf 123709085556881) (lf 6272586620770541846548) (lf 123709085556881) (lf 123709085556881)) (lf 3293463)) (node (node (lf 1140957193) (lf 7896071240443822080028) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 137998775877654) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 891806191687614506) (lf 66526963769369) (lf 66526963769369)) (lf 3490135)) (node (node (lf 10256777027746147745798) (lf 100067638591540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362575931) (lf 1130512369530224682) (lf 4362575931) (lf 4362575931)) (lf 15504007331) (lf 810733704162213916)) (node (node (lf 120956816359564) (lf 1117015865104990304) (lf 120956816359564) (lf 120956816359564)) (node (lf 5436399685) (lf 7305658325498614562824) (lf 5436399685) (lf 5436399685)) (lf 991349) (lf 105557411708935))) (node (node (node (lf 1122439) (lf 954863186761908248) (lf 1122439) (lf 1122439)) (node (lf 95668988559498) (lf 138000521404464) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544308434414017740820) (lf 693636808134836246) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326247)) (node (node (lf 1204243) (lf 810742494819418156) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1130496975293464602) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 999903577860980798) (lf 52232909840411) (lf 52232909840411)) (lf 3285391)) (node (node (lf 2214797335) (lf 7896161325630509187124) (lf 2214797335) (lf 2214797335)) (node (lf 12886466742) (lf 1130511271360757822) (lf 12886466742) (lf 12886466742)) (lf 131407143297191) (lf 918828891312324652)) (node (node (lf 87046200935750735069642768) (lf 123151745499194) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047094281) (lf 891787499989942280) (lf 7047094281) (lf 7047094281)) (lf 1117028512710705334) (lf 105562445135936))) (node (node (node (lf 1400971) (lf 9150539907251877609496) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 1130517864806744072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511405016791359471638) (lf 7305676349792728727578) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3522869)) (node (node (lf 1220629) (lf 1116987273641410604) (lf 1220629) (lf 1220629)) (node (lf 12148162724) (lf 138001460477984) (lf 12148162724) (lf 12148162724)) (node (lf 6376087639) (lf 972886378143219782) (lf 6376087639) (lf 6376087639)) (lf 3441021)) (node (node (lf 84122707067016) (lf 1035926877456089140) (lf 84122707067016) (lf 84122707067016)) (node (lf 4765294659) (lf 1130517868967493702) (lf 4765294659) (lf 4765294659)) (lf 7315742797) (lf 963869285364187188)) (node (node (lf 15235113123) (lf 963875879414054976) (lf 15235113123) (lf 15235113123)) (node (lf 112163810721930) (lf 7231790286609372577804) (lf 112163810721930) (lf 112163810721930)) (lf 210014640652382) (lf 1008922873824018516))))) (node (node (node (node (node (lf 155659) (lf 1117009265149542484) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 1008911876090445888) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 8191020978444014092300) (lf 42336231399437) (lf 42336231399437)) (lf 3195139)) (node (node (lf 24740957888517) (lf 1116976278525394968) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 1130484879725854732) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 7969876230037792391194) (lf 122609976631495) (lf 122609976631495)) (lf 3359035)) (node (node (lf 46732801187861) (lf 864785693569187884) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 122053643190304) (lf 105015642841239) (lf 105015642841239)) (node (lf 1835231) (lf 8191327260602071187536) (lf 1835231) (lf 1835231)) (lf 3383707)) (node (node (lf 118757524668552) (lf 116560447045690) (lf 118757524668552) (lf 118757524668552)) (node (lf 13356277955) (lf 1130517869235929162) (lf 13356277955) (lf 13356277955)) (lf 61030076833871) (lf 1035926879402246196))) (node (node (node (lf 1204363) (lf 1035951066443415563) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 1117004865827848268) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 7453250294686092181516) (lf 7449747535) (lf 7449747535)) (lf 3162383)) (node (node (lf 385055) (lf 100066027585564) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1130488178797658132) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 8191210143922015158310) (lf 66526963769431) (lf 66526963769431)) (lf 3391821)) (node (node (lf 117110136348821) (lf 9150593961442522431532) (lf 117110136348821) (lf 117110136348821)) (node (lf 171528109326360) (lf 1130511269750145062) (lf 171528109326360) (lf 171528109326360)) (lf 123709958095056) (lf 963853892201398296)) (node (node (lf 18143888236557) (lf 1035940076695896140) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295801989) (lf 630578721601978376) (lf 14295801989) (lf 14295801989)) (lf 2056439) (lf 117659959124054))) (node (node (node (lf 13221568645) (lf 9150359763266782461976) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 126450951569498) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107603027) (lf 765693303332274196) (lf 6107603027) (lf 6107603027)) (lf 3522845)) (node (node (lf 5435957257) (lf 9150503880653881835548) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 1130507970141470742) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930391) (lf 972870984980430890) (lf 136904298930391) (lf 136904298930391)) (lf 3490139)) (node (node (lf 118209782161559) (lf 7527136372163099492404) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575917) (lf 138000118644778) (lf 4362575917) (lf 4362575917)) (lf 1605796) (lf 1035913683047514123)) (node (node (lf 2080595991) (lf 963875879145439290) (lf 2080595991) (lf 2080595991)) (node (lf 7047094343) (lf 7674701293364533772296) (lf 7047094343) (lf 7047094343)) (lf 8121147495) (lf 123154631229498))) (node (node (node (lf 9739988966106397196292) (lf 100065759543320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 1130484879457419272) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330671253) (lf 7305676347593705472022) (lf 121510330671253) (lf 121510330671253)) (lf 3457325)) (node (node (lf 5570256915) (lf 810742498040643628) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 1130514567479771162) (lf 12148170899) (lf 12148170899)) (node (lf 1558295504352788506) (lf 891820485338775620) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3252619)) (node (node (lf 18143619751945) (lf 963869282344288308) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592317) (lf 1130525565012131902) (lf 4362592317) (lf 4362592317)) (lf 1108016365720617126) (lf 1035922481624170540)) (node (node (lf 2885984291) (lf 1117019159478976570) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 8191327221019652587528) (lf 58829174317131) (lf 58829174317131)) (lf 16712122584) (lf 105562445267008)))) (node (node (node (node (lf 548883) (lf 1008923973604081750) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 8486511185782886891584) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 6272586616372495335436) (lf 114912724082885) (lf 114912724082885)) (lf 3260675)) (node (node (lf 81000834017446539126980612) (lf 6641602571436743295004) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1130493675819008012) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571270) (lf 972862188887408666) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162431)) (node (node (lf 99516071190675) (lf 8486421102795223040044) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322647) (lf 138004682096672) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018385) (lf 8781650096957661364312) (lf 53332690018385) (lf 53332690018385)) (lf 3539327)) (node (node (lf 50031738724379) (lf 126456051843130) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 1130534361910591562) (lf 13624729795) (lf 13624729795)) (lf 16040902830) (lf 98965375500340))) (node (node (node (lf 1597587) (lf 126453166194790) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 1008922871206723668) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 909804097522712588) (lf 6375989319) (lf 6375989319)) (lf 3293455)) (node (node (lf 1187979) (lf 1008906382558887964) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1130500273425743892) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 8191327237512327004198) (lf 66526963769429) (lf 66526963769429)) (lf 3375445)) (node (node (lf 7822230220957885309074) (lf 864791196093382708) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638576115739) (lf 1130522264866586662) (lf 34638576115739) (lf 34638576115739)) (lf 7181492323) (lf 1008889888743620632)) (node (node (lf 10478020865789331144716) (lf 1035944474742407252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6912925767) (lf 7969660047360073564168) (lf 6912925767) (lf 6912925767)) (lf 2056419) (lf 126456052113510))) (node (node (node (lf 11074183301) (lf 8264952076524132401176) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1117015860944126048) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 972858889278324756) (lf 14295916691) (lf 14295916691)) (lf 3293473)) (node (node (lf 9731940489) (lf 85769021243420) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1130522263792844822) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493337) (lf 972874283515314224) (lf 123709622493337) (lf 123709622493337)) (lf 3408225)) (node (node (lf 963870386017198214) (lf 8265006135112823734324) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094009373) (lf 1130512369932877872) (lf 4094009373) (lf 4094009373)) (lf 57731273252903) (lf 1116978478823964700)) (node (node (lf 6375596055) (lf 105560230330426) (lf 6375596055) (lf 6375596055)) (node (lf 7047012361) (lf 7305793433487435923464) (lf 7047012361) (lf 7047012361)) (lf 7986798679) (lf 9060565050))) (node (node (node (lf 1138699) (lf 7896071238244798824472) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1130494775062216712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990909030104334484) (lf 8191327228716233981974) (lf 990909030104334484) (lf 990909030104334484)) (lf 3244337)) (node (node (lf 14161191059) (lf 918834391085056044) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1130525562596212762) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 972885278631592004) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 48930482233353) (lf 9150548929844295155764) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362477601) (lf 1130514570298343492) (lf 4362477601) (lf 4362477601)) (lf 59930564976683) (lf 100067638861876)) (node (node (lf 11208532131) (lf 918839884214009920) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 5682263784414951669772) (lf 58829979607107) (lf 58829979607107)) (lf 208914994790460) (lf 1008918476045942860)))) (node (node (node (node (lf 1138821) (lf 123154631229530) (lf 1138821) (lf 1138821)) (node (lf 1324083581831888902) (lf 9150620994035402981440) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 114912724033677) (lf 765688905285763084) (lf 114912724033677) (lf 114912724033677)) (lf 3178761)) (node (node (lf 7526974222789667537028) (lf 8486276978811053899804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1130507969470382092) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 118754235842592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 117110136283283) (lf 954857686116761644) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 1130507971080994852) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1585320401457315920) (lf 810731504870522904)) (node (node (lf 85232590831888008332066826) (lf 954868686333313088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 138003205652568) (lf 1613893) (lf 1613893)) (lf 15973613744) (lf 12214951994))) (node (node (node (lf 872488965) (lf 6641530511643681980440) (lf 872488965) (lf 872488965)) (node (lf 96768164659336) (lf 1117009263874359380) (lf 96768164659336) (lf 96768164659336)) (node (lf 6510223437) (lf 7969669061156398088212) (lf 6510223437) (lf 6510223437)) (lf 3211543)) (node (node (lf 1433735) (lf 918820090991296540) (lf 1433735) (lf 1433735)) (node (lf 1369121227842879504) (lf 1130525562193559572) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426865689) (lf 7674737340853250474026) (lf 66526426865689) (lf 66526426865689)) (lf 3539285)) (node (node (lf 1237015) (lf 100067638460468) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 1130500274902138922) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1859779) (lf 1116976279800709144)) (node (node (lf 120956816408724) (lf 12214681690) (lf 120956816408724) (lf 120956816408724)) (node (lf 126457193447558) (lf 675614717875765256) (lf 126457193447558) (lf 126457193447558)) (lf 1859763) (lf 136351656640519))) (node (node (node (lf 188423) (lf 100065759150104) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 16845283360) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 8191246162823429537812) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 14026940553) (lf 9150620974244193681436) (lf 14026940553) (lf 14026940553)) (node (lf 1450129) (lf 1130493676758532122) (lf 1450129) (lf 1450129)) (node (lf 1008925627905638552) (lf 8781541996272953114686) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359083)) (node (node (lf 13745439023113) (lf 8486421107193269551156) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893935505438) (lf 1130525564072607792) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 127008828350631) (lf 864785690750451719)) (node (node (lf 53330676293661) (lf 1117009263874179130) (lf 53330676293661) (lf 53330676293661)) (node (lf 7046995977) (lf 7674737322161552801800) (lf 7046995977) (lf 7046995977)) (lf 16577781975) (lf 954868683179196480))) (node (node (node (lf 614411) (lf 9150449835259330035736) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1130511267736879112) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 909811792090497050) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 12013756563) (lf 864785690750566444) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 137999849668640) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 8191291226307494019142) (lf 53332690034775) (lf 53332690034775)) (lf 3375485)) (node (node (lf 119307280507029) (lf 8486511179185817124916) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953567408) (lf 138001863475268) (lf 12953567408) (lf 12953567408)) (lf 13355938164705535475786) (lf 864790093830291508)) (node (node (lf 11476983971) (lf 8486457142587358347328) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 6272559594774731063308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986864191) (lf 963886877550231636)))) (node (node (node (node (lf 1138823) (lf 9060565082) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 9150548943038434689100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989720716) (lf 909804095509102604) (lf 990906280989720716) (lf 990906280989720716)) (lf 3293449)) (node (node (lf 253969) (lf 7084360458003596869660) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 1130525561656688652) (lf 11879702695) (lf 11879702695)) (node (lf 5973401685) (lf 7969786163542802956324) (lf 5973401685) (lf 5973401685)) (lf 3293511)) (node (node (lf 117108257235077) (lf 1035922479141044268) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362510361) (lf 1130534359360454692) (lf 4362510361) (lf 4362510361)) (lf 123710025212113) (lf 83572212318232)) (node (node (lf 85772310036618) (lf 1035933479626129472) (lf 85772310036618) (lf 85772310036618)) (node (lf 14295802051) (lf 138004682096744) (lf 14295802051) (lf 14295802051)) (lf 974931) (lf 112162400985164))) (node (node (node (lf 2483200005) (lf 6641602569237720039448) (lf 2483200005) (lf 2483200005)) (node (lf 11812520072) (lf 9150593984532266614870) (lf 11812520072) (lf 11812520072)) (node (lf 14027432081) (lf 7010456383720266088468) (lf 14027432081) (lf 14027432081)) (lf 3195163)) (node (node (lf 2214731789) (lf 864776896402423836) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1130493676490096662) (lf 11879702701) (lf 11879702701)) (node (lf 8120901657) (lf 8781541985277836836906) (lf 8120901657) (lf 8120901657)) (lf 3359067)) (node (node (lf 10256777031044749778950) (lf 1116992775226589236) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124085) (lf 1130514568553513002) (lf 4094124085) (lf 4094124085)) (lf 1851588) (lf 100066028249116)) (node (node (lf 2214846491) (lf 126456051875942) (lf 2214846491) (lf 2214846491)) (node (lf 5973270597) (lf 8781397851398063046664) (lf 5973270597) (lf 5973270597)) (lf 958549) (lf 112159514787898))) (node (node (node (lf 1237127) (lf 963870386016665624) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 138001460928574) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486509076) (lf 6272586621870053474326) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195179)) (node (node (lf 1543675923) (lf 7084360466799689891884) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 1130500273828397082) (lf 3959840803) (lf 3959840803)) (node (lf 50033349713947) (lf 8781650082664010203198) (lf 50033349713947) (lf 50033349713947)) (lf 3309935)) (node (node (lf 48930482233367) (lf 8265096207105371308084) (lf 48930482233367) (lf 48930482233367)) (node (lf 12886466734) (lf 1130512370872401982) (lf 12886466734) (lf 12886466734)) (lf 135805189808295) (lf 954857688331354156)) (node (node (lf 87046201075363972919820304) (lf 126450683035706) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047159817) (lf 8781541966586139164680) (lf 7047159817) (lf 7047159817)) (lf 2039929) (lf 1008911878707740736))) (node (node (node (lf 1663115) (lf 963853889181499416) (lf 1663115) (lf 1663115)) (node (lf 96768634470564) (lf 1130522262853320712) (lf 96768634470564) (lf 96768634470564)) (node (lf 122610110881991) (lf 7453250302382673575962) (lf 122610110881991) (lf 122610110881991)) (lf 3178809)) (node (node (lf 46732801122323) (lf 7527136367765052981292) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148162708) (lf 138001997414432) (lf 12148162708) (lf 12148162708)) (node (lf 52232909938719) (lf 999907975907491910) (lf 52232909938719) (lf 52232909938719)) (lf 3473789)) (node (node (lf 972861642219094152) (lf 9150620987438333214772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5033730115) (lf 1130522267014070342) (lf 5033730115) (lf 5033730115)) (lf 7315742765) (lf 98965106933812)) (node (node (lf 1351717) (lf 8265105220901695832128) (lf 1351717) (lf 1351717)) (node (lf 13624688778) (lf 7305577262904345001996) (lf 13624688778) (lf 13624688778)) (lf 210014640652350) (lf 1008922874092453972))))))
set_option maxRecDepth 524288 in
private def p26753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16942f78d270dc938e63008e378bde349c3824e3596fa380c5c84e339532380c54f46098cbe182432a8d828dfb1bf42f74e3181a638be02580948c1b18340564e2d9b863882306c62b0c1a195c10e4e2b8dea197a714c0591c25389e0df81a7015a0234712c6270de61882711c20904fd388603c80410129370e02f85f11b8617c402080430375387e216843116f5387631580ac9c371b9c34e4e198a0e123a70bc65b0d961a7a70ac05900b62ca2709c1e9043138460658afa9c1f37f402c8daf16a2142c70184731c1b2d3c705c55307020ec26d7c0791b5d38260a9806c9c0f16cc2d3831906f20d72702c02d04b9380e245850a9c0318ac6ffc60d0cae360a6fec42d086237ee5a88d43169d37e60b08d969bef350c5c04df58c7204e26f9cae51a862b9a6f1c0e31bc5181602b80c502c202b4313862b0c0a183430b86391be3019c00181389bdf188c336c6f50cd937b603f80b89bd737940564de39bc602b26f4c6e70c71379e064836f1b39379631c86e70c55378e3168d3d0271184e30986729bc3377c57781cf1575377e0e381cb15a12d661e78b589bbb01cc03a8adc8cff015c17b8159064e04e433f8ddb8de618d26cbc067015a365c30b4dc18b1202b26cfc1f704b936561b28dc08c2334fc15a42cd8c220b345ad82a1058e0d7a166cd9f1b2a01e41668611056609fc153825d004602e26ecc28b1baf01643a04dd58556361a6d8cdb10ca5374e0e381389ba3363405c4d9f9b3e2c3a6e5c05d00d9367e6cf82ab1b962cd26e7c36f0569372e6ca861104f22d240f4805904f62d6c064828904be0dbc6e0c2b51a7e085a6d4c6f30ca5367e6ca861104f6361a6cac6111b2a0a841af8611058e3656140828500fa0a9c0f8825c859b1844059835f059a0de26c9c0ad0c7e362637a86289b03181432481dc8c232c3c6c08611034637046df837915e60d7c0598d929b0336845a48dbd1b020c2c59a829103d201645878d951b1a01d40a9816902e205b455c8b99150a03a40a68483173a36446c48d9f0e8302b46d4862e8c2336845a48dbd1b020c2c59a829103d201645878d950c2202cc05d835f06ca372a308cda1169218443a08dbd1b020c2c59a829103d22c3c6ca8d8d1b3e373405c82a116b51d062f8807900f606e43a582490e81373602c836f1b97085c0ed86530de619226e4c1db1b8f02b46e2cd970c91367e6c08b0f1b1a17c405f80c315462a1403c80411b3e02546e1c1b702ea01b26c0cdbd161e36542d985a715a6015c0ae831905560d7c1b283791b0204e431a86050c9237040ed80c304662a126e0c1a31b7e2bcc6c981a701a22a8a6dfc07b0339364e6c981a700f22a8a6dec35d06c60a841bc4d8d8b66169c02f8061063236326ddc6050c2e019a6dcc2171b6f18ec36e86589b6b04e40338db38c6a36c637986169b4301f46d04daf88220fea6c0c0dd01c636026d6c07f07fd36ae31e81e91b53085c6d3c6130cb5369615583189b47196c05686130c5d368615382589b2b06fc0e08af315a6362e03d8d9e9b0707a410b46119b060d746c58d95016a0a1c15582a1054e2cd45ad8b4900b201d43088da115e606fc5874da1834203c458781c115a5367e07881a08c230d943088b0e9b3b0ad46cdc0ad1b3319ac6cbc6f30c4d184606482b50cd619c430286110c4e19340568d91173a141c28681df0346364c0ce8af29b2b360c1b14d93834606940d38ab91546012404a4d91885e10ac6c7cb851a862e3a6c6c0b706c5362e05983629b1302cc06a8d8786f20d7a6c2c5c50bfe346e68d85e29b0716bc2a0853f1b062e7c2ca8d35046a2e141e78a849b0716bc2d382270ac136066be8af29aff082c17e4d7d80f606826bdc2af06bd35e61ac8d7785aa35d62c785949ae713bc2344d718986179a048c4f30121185630a86f09adf0b541bc4d6d80d606126b5c1d50a3135a60a383189acf171c2b585e29acb171430046778df619da6b1c5cf075e11e26acc2e305fd146e2f7851b1ab21be26b0c5d50bcd357e0f980329abb174c26585e69ab7145c3588d598df61b3a6abc44b098a19e6278811b08d507d62f781f50cf13556223845a8d671bbc3594d538ba217926a8c6af0d7f1c1c35f4d4f88f21abc35cc7070d710b1616c82c50171024604881b89a5b16bc6964d4d854a095a6a5c6ed0dde1b426a4c5bf093e111422c4d47803200bc1d44d45854e095a243c48b090e03ea6a1c07f071e0ffa5f0cd4317c20f1c5ec4d43878a2f941e58bd69a830adc69fc6530de619aa347c6f30d1d0f161ec83c517b90ed603183b70bae0ed269ec6dd0c7507d637786fc83e707cc0fa85ba9a77018c1da4c598ba6141262bc5930b360a8c05c4c3998b230e423a8c568bd317442f44439884210e217dc02f07160e3409982fb0b75125e275841e87f301fc1fc4491892e16ac2484d3994f613745404d378416151a698c07f071234c269ac063070e0eda699c05d01ae01b2698c40f07f134be1098205006534b627985f29a570fac2be84e11a5317bc35f8d278e0e1bda692c2a904b115ee2be83eb0af5199e2f786670dc61bfa691c4eb0be534862dc85ab044e0c6268fc3eb09cd34762ae8d169a371ba468cc7070e09337e226844f0065329e66f8cd30aa6329a68bc1f7054a08b268ac4ab097227fa689ca05094a284a2f1c5bd0bc5) (q (ReplayFast.packedGroup 6 0x3a542ca855d167a2d3c57f8b5f05260314755c36d057136d602a8df10d96196c10b800d000a36d26f8c0550c3e18f46f84d9188663642754c35313153a9e5808d4315fd3a9636e86929b8b02b46e281e09b7736ec3134ea3885602b2750c1c11b7e01ec0d080eb0be206f406880dd03460a440f48075027218d431d86f30dba1924316865903ba02b410f850d00f6068401085870172141c1518d9117393a7e15083629b13004c0568d890c0d3a76151858e84eb07c413a4e9b80be120c0a646a18d2e1a8213bc07904ee0962712ce2501593a6615185929d2f2cdc1988b4a9d2b01f46e3427580fa09d412d4e5b9cb6076a52acacf14a93a4e30d86249d23038c09c4e8f889213dc2714e8d85420d7a744c075049d2c1658280ac9cff35f407581bc8d131bec3444aa580aa030c0e081db027237a432541679afa03ac6c58e7f154a059c55e4e7988e614145774e2f8b66169c18a427b80f2034413d8e2e9b8f07dc152825c9b3f17bc37586fb0df135e600c8041037a067a6a5cdc703bd2c1636e862c959f2b3c55e816f14d12b3e0b1815f14d929565678b0502b629fa387c35106e9185630a86b48ddb352c28c46c18e121ac637d86c08d0f1bbc37646198c5e02b2133cae11b162b1a0cec6fb0d6100fe01f82f10d0e099c6c58619158e2bf40e0805716961c3c2f881a1033a00b4010802f01d606f46bc8a551b3d36f61ff8b609b3f02e4069859a94ab2d2c59c828900ea032438783ff16c229541568b2503d2390c1284a5596962ce4144807514aa2daa6bccd8b158e070402b865304ba024c14382a907f62dac5b0807714ab10b46f346199b16186452a85b30b4e0c5a30cc5b30b4e0c5c6aa42678d0e2b8413386191aab0d9431889908c331a1c30c4a5586e623ca133c2670d0e16cc2d382230629099e34382f1007e29541338ad894ab2b843878d9f1c4623ec1a98373120d23ce31889ce84cf0bc4343821506e6099a387c07d00f20a043b4426785e22b7c3438ae104ce1a1c57085b30b4e0c5431846879cf20bc616a803f05e21826741835e85e318242d985af0b4e0bc4570870f058e1a1c318470f8b6616bc2d388f30d0f3a2418a463186a62682178cd8b0b66169c18b82f1058e23ca178c5b30b4e0c5c4d0860906a616cc2d383170c1223cc10489b714be0cf42d985a705fa2c5c49e82f705e20c8418f83371386219c34385e709a21c1c24d89b10d5e3552304c8fb058e0af44e7835f0c6100fe304803f0def3a0c33ac2d506bd00fe304803f0b66169c4c88633045e0c52318c5b30b4e264418a822f05fa17944a1832113d1182601f8e790c12362c2d985a7062e2642304c03f1cf22b8456f837304cf0da44e742458c12095201fc5b30b4e18c4741803f1b1636f418c835f1d160de201fc25f0c62368456e803f0d0e1c1c37b8341048a099c33a46838b9a13ec300467594aa17ba122c25f0c62368456e824514aa3a0c01f86870e0e19d41a08ad70e1e0d8c1af830b15b201646c1865b0d96187c73c823515aa29ac0b680c30d06019c16e803905f11c3e74185b30b4e0d8c1af8319044e35e2318c63115c235f43188ae11b162b1c02b825f0ca62ce41228e8d164a360c32d86cb0c7a00fc34686990e1e03740758ab102b204e409e81cf0b9a1802746cd8b0b66169c18b8e8b16960dcc4d0836f15f93a2e2d78e89845e1502742cb61085a2daa329c07b04b600b46be403f807e18c61a8863106a6186631985b30b4e194c11783150c31194e2d985a706e6268418a8227142a1794578856b143118ce2d785408c630d441a98d8b0b66169c18b861986ea268201fc341066e0ce417082dd048a1864742803e8217098456b403f95c229d46c58ac70c662a5c0d98ab115fa05546c58ac715fa07040d98ab100ae04e431a863b0de61b7431886590216360c01f8b2504622c5a319c26504c62c5c11a8b4a8c333a145708afd1b162b1c061815b1d0e015403386170c321bcc37a86530c66360c592810b152e09941318b17045e2d2a085c07b03662ac408581a3033906ce03d81b29d0f01ec01b8039152e2ac40d9c0eb0366067a341c05506ca0de456a80c302da0c9c34286830d961b7430f865900ce360c01d8ad9045e2b5a742ce831ade0d7a741c2af1d030a842ca4e7f82b6055c5544d658dee17ba382c7070e0a359273ecadd0ae62b9a69ccd3914d539ee0718e509cf3165473bc2af1b0d39d62d785a71ce715942c74e7185120a2c5904e53885e10ac7294e6f819e3882736c0eb1af92a9e7368aa7150e06945454aa78356069c5534e6d95522b540d48a8c9c8b391455d81bf157939760568d890cbd390672e8e41152539ae59f8d43167939a603e82a704ba078c6ec4e6787f610442008037011939960f48553043d398e02c8d83043a154c59e4e618dce195a72fc1570271397613482631625396e325861b8dce186a71fc0591c7d39662b98b2a9caf056c0ed4e55885a10c4729cb2b1a862ca2728c057015a37940a04e4f88e611dc2858b309c9b03340564e4b8e0e1a1a208c07f1a860fec54c841116f9392606480c514d9391e0f282189c8b07040e38ad49c87197c33682b69c8309845474e3f8072019a71ec5b30b4e0c641b14e3b9656154c5bd4def9bde023a6cdcd9b056d38062a9854d1705349e70080ac8dcb2ca42a58b328b4b) (ReplayFast.packedGroup 6 0x2dec69a83d716dd0b6612582af05b23c3c1e48b6285b3092c1568287016a13740e5807305b2182c6a183ff071219cc1e483d316d919ce5be83c316e1182e02a8b871656031c2128d2685b3092c15484dd05b1092e26e81cb00e60154125860b0b1e16442a486231d8e2d8459f8b5106be03141448365057219bc33986e70d96195c3178e13015a2cac2178eb316f5182e2f8860b0326092c26e85f116c22e1c1af859b1dfe149c5808f0d8a261f1a77fcd8d0589092e26e8193049616443118f0d1d8e389e2c886231c4e3bfc05c806100c639d277fceff16a13c3626e8e6b0c4b0f3c5a3462380fa09740118622849717c4125860b80fe18941fd424b84960a4c3054eff80f22a6c14082630ea9389e5a88b3f06a2034c58083771c4b2a6c1408d8784c63bb2311c07d04b2097405c81f11e71182e26e81cb00e601545c380c7084a02b431586e70cae163c2a483c916f63acc7098b2a849713740e5807304963cdc16cce271cd5092e59f807d1b8e09740f18f32832706440c7819304960b6431180b7055e182c5b3462395a2188c5b3835f06ca3bd458446238662182c5a28023003e097216cc18f032201cc02a82d90c4610d46c3828705460abc1548eef16723b745a580bd006e098c712808a9b0f188c6c38ec780fe0fec1ff843f1bb3009405c4d8785b213741258b61171a38f475983cf16f5188e16c85f10c4601fc1fd83ff0712107c0408d87055e3bbc1e48f0e9b0f188c03f83fb0be218961ff8389083e009405c80d10b35188e16c84dd0496064c0c78f1b16c20abc1af83651dea2c0216cc4dd06623c74011801f004a02dc12e8efe8497064402a805f0496182c5b382af06c60d7c185836516620b642c785910a92188c5ab42d9855e0d7c02a8b91018e189416c8b8a8c4b2e4403984210c4a3d045a2462597221084039807d04b239a41638b568c1701cc1988b4500fa371c15482591e6e09745988b8b03c607c414b860b1e762e42305c055018e1084798424b80be015426e8f1d04963c3c157836306be0c2c1b2860b1e8e163c6a185910a922cac5a88623818a0a2c763460b80be3c741258f0f055e0d7c26e819100e6182c31182d980fe02e416c8d868c472e1c2128f428c17092c02f8f1d09ba06446ec8f0d084a3cdc5c3424b80be3c7426e8193031e06440398055075610bc79f8f45086a3d1c7778b61017a00dc03f83fb07fe10041bd808d0c4a188c37386f50c1618a4009824b01593d1e2d785a7055e0d8c2c7830b0ac93d160c884dd00be3c741d5842f1e7e01cc2f88f4300fe0fec1ff8389083e02047a282af07923bba7a2c073032213742178f4300fe0fec2f883ff0712107c02f80b901a20f246c38b629e8701545b08b87055e031c1b1830b16563d061488d269e7f017c6ec8f2f167e2ce403f83fb055e3cf621f80b89bb3017c2f88dd900fe0fec79b83ff16720e24157841f017203446c34dd980e62cfc5b08b8700fa0a9c6e3825906be031c12e8b2b03c637641638b509e3b13740c8807306623c74786807d1b8e0aa412c825d03c607c479b8f331e7702e42c88f3981a60a1279bc07d05523cd612e803107fd3cce02a8b871656031c21282971e63163c796c5491b453c761988e27885e0eac26e807300aa3cb421a8f2f167e2be478f807f07f6030c01b84011c4e0a3478e4f2f8b5e169c03e8dc7055239ca796c4dd0be23cac03f83fb07fe00c41c4841f01020f2478f82a904b93cae1e48b869e533acc5a7859116f93c9e5ce847715a53c9659c8ecb9d962d12791caa31b5e2e52790c5fb17153bbe5b38b63152e13747774f1f968a2a4c5a084dd1b5e2cfa78ecb370b222d02781cac715963bec1fb4eb18bf63ac2530c3310ae6137426f8efb04a609541f98a610bee0d3c7814f1b95a213745654f19973a13746c74f1795a610b45654f159d2a2cf47598f109e273c4c149829516be3acc5b54f139d2a2ce459e8eb31d5d3c46735842d16913c2e7578f0a9e1f2d7c5b38d4309ba2d82786ce6b09ba2d12785cb39052a2daa784c5fb16893c1e20083fa9e0b055c09d4ebd80aa056c09d4b1d879e01541178b1d1d7a2c32781c1ed03d616042d24f01807e39f457943f78ae60fda757c2931d5d3bfe1ff8b3e9dfb0d3c2d24efb85260cc4007801103360fbc12a4ef98bf62d5a77bcd43171537d60ad80e30dce37d275ec16d1d793bd60ad8aa49de7056c7484e1f9c3e2e142148b8e9de3189c0564eef9b5e2d82776c36d066223da775ceb5051a2ce2774c0ad1b36189c379866b1d562ce41308b169dcf02b431386f30cd60dbc15c4ee59bba2b74771c1e91b4537ce215842f1be53b86056836d1b33366415c4edf8662277276ec42b085e2d8476dcd4316bd3b6676c829905362c9276ccb35052e2daa6fbcdf717153b5e12e81e304313b562fd8b389da315cc4f0825107ea0fdc19683330bea3b42769c57313c1368e6d182189da316041c183850b493b3e365865b04313b3621080ac9d9717ec5a44ec982c236d2753c42d08623a9a763cd3f04393b162b98b389a7f34fc15c4ec382c23a42760c0551d793afe19883568c37186c3374ebd8076019a75dc15b01860a2c6da4eb98a92163a75bcb4904ea2c7a6ddc0551b753ad6149828916953ace2ae858e9d6315cc5c541b3806e00e454881b315553abe14d8b489d5b))) (q (q (ReplayFast.packedGroup 6 0x188c6f142018c4e1bcc3288b1900760802547c29b00e6072402a80ad0c561b9c32b83ab151e2cac71d821c951f01cc1f48507079a0f24305cb2f0a422cb21f4c38100aa02b431586e70d3a3d6a045c07d00e601540568193053a09d413b825904ba097c01181e301160ff41f48b7a87fb17c42858507017211fc06c852a87d318a437a86070c4e1bcc310807300aa2c6454c803b07d1022e0398055015a18a437a86070c4e1bcc310860b00760ff45958a910702022a1fec05507f9182e31486f50c0e189c379862100e6015458d8a8f070200dc045c60b01153d5614d807303920154056862b0dce1a7459f8b211eba2cf47018f5515853d7602a83811eb7154c7acc3b11eaf11cc2854f5383263b5c1a885b30b4e2d245c7807d1b8e3d4c70f83ed1c060c745698d5501c62c3c4c8818f1de93d4e5a4807d1b8e0d4476c81c900e63d4c5c28e0315a63d5628580e308e639427a9c3cd07922e645ca8f518a42141a75bc62b0dce195c5a4807d1b8e2cd41a88ed900aa3adc7a7c1e5042d3b5e76b8f4d9d2a0ab4759862516793b5e28581c91e663cec76b8f491c0611fc7a28b2116862b0c7a5c1631b693d2679c8f2f16793ce61d584291e713cee146829716453b5e79981c900e60154056862b0dce1a7432b8f3b1e8e2cf476b82a91d713d1e2858473039201cc7018f451cf62b0a7a2c2a90c46166a76bc05516522cf403e82a91dad3cee28584730a0e015479d8381076215241e683c90b1e0aa47a1cb410a422d0a79dc3ab1e733cbc59f4f338a16141c779c5f10b5e169c151858f0b2215946f1c47f0a5537865848ef315a10ff62a98da283270ff412283fd0326030c5844b77853e02e2530cb31173a16bc2d38b810ad219ce2a989e484ef0a7413b419383260ff45ce8b8b085a01cc0c480550ce62d9c5308b45052a2ddc59882ab06c60c2c584816d1bc2378c78d4b7783260ff45ce8a61168a0a540398055161206fc6934a6180e6015403e8dc7054e2cc412e829903c6085c32d86cb0c5e2ddc056467383260ff45ce842d00e601540e4829b015a18a437a863f0cbe1a943398e95168a15cc1988a6104aa00340ca467383260ff45ce842d00e6072402a829b015a18a437a865f166219cc5a28573066207a412a467387fa2cc40c98b9d085a01cc0e48055053602b43398f1d16ad3c8e2b885a49e3b01f414d8eef815a18ac37386571d03366c5bac25f04b6078c10b467380fa18a437a86070c4e1bcc31083fd00e6015414e827704b2097454f825f03c600dc1f4cb7501160fa4305c18d00250ff60c9860b0ce60ff47408f1d018602f40638eef0556107c6ea4f1d8ce6064c30583fd1d022dac14a807f1b22072c0398055015a189c37986211e3a37545a58f0f07923c1c7774f1d8326364403981cb0ce6182c1fe8e8116d60a5402a80ad0c561b9c31c86270de6192414f8dd91e8a2d8c1b1841f06163a460b68e9115993a060e580731d020a7c79d8e81053e3c72740cf391d023c762fd8d910526015405686270de618846a18b8516b60f2403f8f231e0f098c7838b749d0317ec79943fd8326182c1fe8f1d00fe0ffc1c48e811e852c9e2a983c3164d3d0e7a18f0e9e7302f406385fb1e450ff630583fd018603140638f39083f376458143fd832616540c98d9100e6072c33983fd16d60a5402a80ad0c561b9c32b86270de619243058d431bb2107c7a2cd4309f20f245af835f06ca2bfc7a0c16d03c1107e20f8b7c9bb301fc6ec441f852a01547328b2c87fb064c3058673039601cc19885fb07f9104e1c480d1083d0ff61fe80bd018e3c8a1fecb3503d20a4c6a1807f1b22015405686290dea197c1278f3316b6377c13183891546104c1fe4f339a862e1403f83c9172a376606c8dd907fd19ce799860b00fe19cc7a082a707fe3c3c1c48f4387862d727a0c6730c163cfe03f8f3496d70b345b546738c1601fc1ff83890ce53cee06280c71e732dbc6d78b529e67064c3058f1d9a8601fc1ff83890bf6377e5c283c316f12dd601b808e8c1713743058ddf09ba064c125460b832613745c7860b167e0a546c881cb00e601545ba80ad1dc7030c5804b75832613745c7860b167e0a540e580550c561b9c31c865704962d841b182d916ea2caa305c19309ba2e3c6c881cb00e6182c06280bd16a209dc54d4ddf9d062d825bac30b1e363bcc580460b80aa01f46e3825d1656008c01881e30532368c2a483b71c750b6602a8d82849717ec5c741938496064c122c07f1a860ffc5c0838907862dd20c9c24b032601cc02a8b8b05b20a1c15182ad055e0aa45ab8b3116ce2d1406281e90392182c5c08ddf07da09126efc0551b46152469a8b7507ae2e6a305c4291b46153c5cd42d985b2092c5c5819300e601942c88b570c462e6c5a2860b0392377c5b383630cc30c2c11f460b851203142c7854900aa0f3c5c08eb3166207a47098da30cae0fb4373866104a90b661258b8b00e601545c880c708420b6414382ad055e0aa45988b67168a072469342d984962e4416c8b450c162dde0df8b088c17163c2a4824b17161084063807300aa0f245c08eb316620a4477142d980fa096412e802301720b442cd424b85b2092c05a84dd0c16350c1fd840f16ee2db41eb8b8296ef0f3c1e18b7696df031405e8a948ce7137473583c31675182e2c68b8d079e) (ReplayFast.packedGroup 6 0x3ace76c8e669ce7141c28585f10b66169c15083630a56120c18c4e67811a064c2858473011601cc02a8e4596be380c23f8ac716ca038c0e38163172702b46f2813a96e7064c5b98b75886a141c28585f11bc607aa34dc3dd16d102360c98507011602341e4869b1baa0f3420f4b1d879e2da234dc08d0b2a0f241d581930a0e022c2d785a7079a107c1578e72883f2d8c2908b64811b0eac0c98507011601cc02a808d17120a7c1e4818b16d6387c20f829511261a6c0564893831206fc7228afd06160d8a34dc6270de6185c58e441f9d2a141c28585a70b622d0459c852106c60c2c24a418b8b220f3c5c9408d8756022c0c9807300aa07ac5b5843107922dd4305869d0dce18ac05681bf011a2c0457e82a1083d023604583ab03d62dac218807307922dd402a81930c161a74373862b015a062c0c881bf0d361bcc31081890be20f8c44987cf010200dc04683eb037222ea305c5070c160dec1c08dad03d92dd6143829505323b645908b2d00fa03646e8460b8862142c239850700aa0ec41e685530c15022e0c985b30b4e0d4404580bb0186031405e80c715f61f3c1988a8d00f22dd454e841116022bfc0318e031d5a0c745878b778ae626425bac08b018602f40638a8d00f2031457d87cf066202ec54e88931b5e2c0a54ec06116ed224e1d585af0b4e07ac2b48b01161e2bdc2b986728f9f2be413b8a8c87cb2a7413b8b4083d716bc2d38b74811f18fc32f86a503d5022e0c9808b06620f941f1807f1a860fec283808f0f9e224c5c48b731e623cb42c48d8e96e710d42cd489380fe064c1ff83891a862db42838025048606242f88b731d5a2d3c1e984110102098c1408aff0372069c4494b7380fe0fec6a183e31b1e109c21d8b7c8f9f023c0c983e508460fce03f83ff07120fcc283418d8a420f341e18b72811f064c1f2850700fe0ffc1c483fb0802350c0458293039201cc02a80ad0c4e18ac37986e70c4218e43e78b6d007a06345978b89169e0f4c2088263011d2e2603f83ff071200941fd829f1bb202e40688496831b0f9403f819307fe0e246a1850706f6142c239808b052601cc0e48055015a189c37987cf16da00f431486f50c0e18840f48a5900262b240c684831cce2dc61ed8b7e8f9f0f241f9c3cd07862dcc2908b7087cb022c19881c9032601cc02a83f30a16141c239850d1bde0f945bd80631c0611fc5658b8901c6058c09d86350c721bcc37386490c8206543e78b0103c2069c1b68a9b16a201e414f83fc93ab0ab475947cf95960a4c6da8b2a87cb064c04583f31bde141c198842d08420f941f689d50f9e3cc421d8b949e630ab479482b31e2d1f3e3e887cf06a216cc2d38f311d5a387c701831d13213cc61a885b30b4e3cb4701831d1aaa0ddc4e74f2d86a22d3c57f83771e570db44e74f178876166a756c5af0b4e0a8c2c783fd0ac937be283842903d90fce04582930392064c0398055015a18a431586f50dce18fc32f86a50c720fcc6f781eb16f6380c565850b01c611cc23f813b02c62e226f7c3f301160a4c03981c900aa02b431586e70c72189c379866b06a2064c71a8def1d270ab42c78b831d5938d6285847300aa2e14594847f01c604ec0b18b9897070a7c1598f291d660f745c14def8326022c149807303920154056862b0dce195c31c8d83165d2b3671a8acc972f01547964b29970a380c5694a59839201cc73d4a5380aa3cc21f9c08b052601cc0e48055015a18a437a86a50cbe18fc0c98b2903d6094e28381ed879a0f245c48521170d07ae1988293039201cc26f8efb0ae60fcc12a87d104a610042c0800d03ce07b40f5825f0bee06540d1834f011216945298a5900960272594cb2901160a4c03981c900aa02b431386f30cd6064c1e48507079e0f346f78521172d37be5a98eab16052ca6045833116520a7c6f78b8f1c4e3caa6f7c08b052601cc0e48055015a18ac373869d0c521bd432f863f03263bec1e4820096530eac2d785a716522e3c5bac2a31ce52ca6045829300e6072402a80ad0c561b9c34e86290dea197c31f81931df60f24100850705462e54328c521079a2e62100c0550a16141c23983b1079a15242c78b950a422e62045c1c9032601cc04583e300fe350c1fd83ff080200c41c4865103e23cdc12e825b053a097c5948d8f169e2db4213803d082237bc1004b299a8610c46ef4b279d26023a328c50b08e601fc1ff838906f600c46a1835100aa07c46e38f3704ba3b6414e80ad0c561b9c34e8ddf164e19445944b2780aa2c9c1d841f187c607c4735408b8392064c76b8f53011610c470f842d1e22018c701807d1b8e3c5c72a8b011d762d4414e83fc81173d4c14d81c9032601cc02a80ad0c561b9c31c808b1d2a2a3c59e8e031586142c071847308fe04ec0b18b42951f3a540f8c507079a0f247a1408b9ea60a6c0e481931eaa022c547819303920a6c0398055015a18ac373863903e22cbe02a8b291c062b0428580e308e611fc09d8163165d07c603e829b00aa02b431586e70c72189c379866b03e202dc28584730ca2380c23f8b1b16ea096c12f82b696eb18ac373865700aa00c40f18219843215241db4b1b80aa2d545628163027d194603e862b0dce195c31386f30cd60a6c02a8b4f16ea080614d82b506da2bfa0f8c07d0be2096412e825f03c607c4100850b0a0e)) (q (ReplayFast.packedGroup 6 0x1b9c352869d11262b3c122850717122a3c0f68381070a0802567c07300aa039474a829f011a062c78580ad00c2022c5678a6386621f142fd80b901b22e52449cb3916c62dac6ec838516c1100e2b8856d0b490236072829f011a0dee0e48892811b10d4072829f1d2a01cc2f8808d06a20d8c18583c906f63cc416684030a16141c2398e7a880701cc02a8b4508060a546f5437b87920234072829f06c60c2c1af836506a210d474a808b0be213d41bd852716d627545318afe94bf144c40b408d81ca0a7c030808b00e601541e48f13015a189c31586f30dce19ac31c808d1d2620645b58b6716be350c1fe89d98bf22d8240cc29f1d2a018404583330a16141c71a8b8910320cc44f087c50ae60ff45bd481988e6015459e848b08fe2b0c5a180e302c604ea199cb81168a2e746a183311da62e2a046c07300aa039414f83c91e2602b431486f50d4a3a540458819011a297c59c8b6b16be350c1998b6090332e0c0724245811601cc5ce8b45048a0e145c5408d89ea17ec04645f5880a1fb2201c0551bc10dee039805508060a5405686270c561bcc37386490c723b0c1bd440380aa206457c8ac31bea192a1c2c38107ed0dee1bd8abc8707277427d89d8866715cc76f89e107ea0e0c1c28333065a17d420185a4959f17ec75b4acd8392072c5b340e58dee0392531c513102e3bfa529c5530c19247e1488d8290332be41bdc5131e810396045837b01ca2d8c06c88190b223a140738eda90330dec0728b6301b2022c039805510322d9c57e81bf0b22142c76c80e708e602b45af862b1c061b9c56386391d6520661bd80e516c6036452f8b25011601cc02a81cb0b223b645b580ad0c521bd432f86a501ce2d7c0318d4316c217e405c829d167207a476845f980fa3b1441040e796d62c942d785a70756154c2b48819103a291c4ef80b9053a2ce415f8249123d03961bd808b0b66169c0e480e501ce142c2838f330a1a17e43288e0308fe0c747548a530b1226da529c0651c6a2e6431a8acf161e1bcc77946518a0e387c5be8d310a422db41ea8b7e8bf3141c1d584311c3e2e540c6cd310319039e0738d91173a10c42168ef716e5039e0f58d430b222e442158b8681cb03941bd81c900e601540458f331db202b431586e70d3a18e4073860b0c4e1bcc32486170a0e1434285847309ea01942d985a714b22b3429085f91c060c7455e8a551d5207822fccaff16fe05bc0ee8ec10346069c58c827b1531039e2838b950ca238d2072c1c906f601cc5298d8d039201cc02a837b14a63b64056808b01ca0eac6a180e70bf20cc475889e08bf3018c2fd8b91168a154606c8e6681cf07240398055015a18a437a86a50cbe18fc0458b951d6e363c06c833103d23bec1f887c50332093c20080890346097c04d8aa281cb3b6404585af0b4e15a45b980e50aa620644ef83310bf63c845a240e58c521bd432f863f0392022c0398b9d14c63adc19881e913c206640cd824f13be17e407380e5069e15fc2a885a494a707ac15180630b2209645968b41052e07a4529457583d227840cc819b049e15bc2ba85f901ce039477e437b86f639c45b8837b00e601542858b7508e63b641e48e4496e30dec5b88e718846109c2108f331b1d2dc61bd84350be2142c2838f331db2378c5b84e6780fa0a7405c4b718a1611cc1e48a591592120c5b8469b80fe0fea1bdc3c916660dec34d4b33884a10846fb437b87922ccc76c8b731b1a350c03981c900aa02b431486f50d4a022c1bd8e671ce202321bdc06300e6072402a80ad0c561b9c32b837b00220862733c6290dea1a9404580731cce3ada790c29d04b12cce0f582a30b1e018c6a1854904b23c8459981c9011601cc02a8297015a18a437a86a507ba2e345a383f1080a0cc455087c501a202e2790cf2116670f74599425980fa096479bc2d101713c8600881c900e6015414b8da29dbf0fdc1f88b39080a09dc54b4e7187ee3c82733c5fb17162d141f88277080a2a7a6c6cb310bf62cd25b9cb810bf62e12046c4350be2149c0458b9d161e3adc2898ede8117022c04680bb0186031405e8afd15f6064e54682a100f23742046cd8d032637540c98d8d1d2a02340458b5f1696350c4ea8eeb1d0a399a0c9cd8d16e602340c985070a16062403285f1053e39c41b1830b1e6e148406c8a55030a2a7403c871f0372063c3894f378be2378c5be4e71856602346c68b73053e3ca40c985071712022c7428f369b1b39c46c68e729de719240f04eb381c63af2739c5830b293636759808d0326141c28581890be216cc2d38e730542148406c83631b1a0c6405c848b028e01e457f8b7f153206e40b781a70e253ace7388583011a022c5af8eb31a863a12738c1930a0e142c0458b6b1de639c473bce7716d539c60c9808b0a16141c5b98ef3011a1434239807300ca2c945af8b4b083e2bf46a18e031e8a39c456781bf16c22b1c59c8e6707da038c0f48ebd0c6a18ec37986dd0c92198c0ee818f04a92dce046808b16e63cc45b584271e8637545a5828f1ccd3d0e04581930a16141c0468b731e622dac2138e95086a11cc03985f1053e3d0c1b1830b112639ee295847f167a2b2414a8e7a9e87022c0468b731e622dac2138f379e26399a798c435055a27545af835f1e5b0b542cd4b73886a064c0458b7316d6109c7598e730b29) (ReplayFast.packedGroup 6 0x2345a98333055a3ca4763842916a10cce0468b4b001e022c2d985a706662d3c6fd842b16ae380c1bb831d06ff3aa44cd4333801e224c0468429085e2d441f98b56832f003c449808d011616cc2d381971b2207c41008431085a3c4403e8dc71bee19441bb8ea71a86380c18e8b61048b0db44cd42018b66169c5b58b4900fa371c1bb8b0f06da0c544cd41f19bfa2d6a0cbc00f011a3d1459c81971cd60f8c2158ed71689065e2178f3903e22d12072cb53166e0aa4311400f811a003c2ca40e1855e0d7c1b280551a7e360a007c08d001e160c1a88e76801f0394449808d011601cc02a862504023a5477580ad0c521bd431f865f0d4a0dfc1f8824501c22d8c5b58b5f1a862d842fc857307ee0fd400780110802065c12881a304be098c54b80d301350386775862500e60cc44f087c5033606642cb800d01c2038c0d1824f04be098c13084110a023c0c2fd85730666380c5bd424587e20dfc449862500e60154072808d04023a5477580ad0c521bd435286270de61884045824516c62dac1c28b6100fe36bc7838a96848b0fc41bf862500e60154072808d04023a5477580ad0c561b9c34e86290dea1a9432f863f01160cc44f087c503360664007800d01c2068c127825f04c609842cb85010bf616147ac82448a032ae45518b1f009e29721f8c62500e60154072808d04023a5477580ad0c4e1bcc3358b391dd60da415c437f8c4a01cc02a80e5011a080474a8eeb015a18a437a865f0c7e3d341bf89d5163a2d7a1bfc2ad00c20234045807306621f140cd800d049e098c2cd80b901a62a844ea83cf1531080631280e5011601cc02a85751db202b4314862b0dea1b9c31f865f0d4a195c305820107e22d7c5928b6b1a862d8470983f70a920dfc232cd3516b90fc604588931db21894039833113c2066c006824f04c6104416c8e591669080630588930c4a01cc02a85751db202b431686dd0d9218a437a86a501ca0234045820116c62d7c5928b3900c6350c3118b610166119469a8b5d06fe0fc41ea840107722d94221847308fe14342808b6688cb01f42a489d88403182c312807300aa15d476c80ad0c561b9c31c8201166a2cbc54742018c16189403980550aea3b6405686270de619ac072808b0402119430680b70a922a942c28acf13c12a965c28d3516f20f541dc8aa517310806305857501162d2473583e31eaa0802232c07d08c9182e312807300aa15d476c80ad0c561b9c32b86290dea197c31f80e5011a0eac2cb860b16220cc45928e6516d52c462d385af0ad2022c03989e10f8a066c0cc89df001a03840d18585049e2ae46ef825f04c601445518a5d81a60252305c5751db21894072807300aa182c5928b3916d601f42a989d99b46078c12d874184be366a305c8930aea189403980551db202b431586e70d3a1d0459a860b151d1d062ba862500e6015476c80ad0c561b9c32b80e50e8201f474047418756398c5a4446588ca09722bac625011a01cc2ba87411d6a29744ec8b5f164a07a45cb8d3516ba0f5c5b449d980e6015405686290dea197c31f80e501160cc43e2819b033200340d1824f04be098c13089d914c701546934a5d912618940398055011a1d0475a80ad0c561b9c32b8d8316591d0604687411e8a2ce23a0c62501ca022c03980550b66169c14680ad0c4e1bcc33582b9062a3aa2312c1c9037e2bf22bac5750c4a023475a80e5011601cc02a80ad0c521bd431f865f0e822c9419887c50336066400681a3049e097c131826113b32a447188b108e8318ac373865705b118960468893011616cc2d38b6306620c541b98ea9139115d61d58f2f0c4911960f1874081cb02342ca80e503170d4404685831ced0396046807300aa2d2c0e4846516b60a6c056862b0dce18e40728b4f16962d6c0e48a6281cb02345a581c900e601542328b5b053602b431586e70d3a18a437a86a511262d4c0c58e9501ca0f341228f5116a9062e5ad860b03151196046889308ca0ab45ac8f2888cb02345a581c914ba022c03980551e762c8c05686290c561bd4373863f0cbe18e42328b4f1bf63d144ec8b371d2e15d45ab4465811a2d2c0e4808b00e60eac7978e97033606641e683c301ba038407181a316aa2d345578ac502ee0144232812c96330cc44c54acf86a60ae2552c473090a29645694a8f8bf62cc23a0c07300aa1d02531cef913b3142c245847308fe2c6a449c4350ce920661ee8b468ceb02342cd418b96963be45ad40e5969617ec5ad408d81160acc07280611d2a0a7c046818b0cea3c547948d9110322dac216837b01b202e42c48820903336440458333066219443e283fc8ceb062c14f83ab085210bc1bd8dd90b22387a1bdcb91170e2e24283418b8846109c2108b331b1e141c4ea8b8916f50236072829f06f60234072829f1d2a0184159808b00e6062402a85f1031619d41af836306ca0c2c79482cd11260a54056862b0dce18e440c80d91bb202e403c8821037215cc3a28b01034e2a6a449cb4115f22b0c06c815b01c602e45528079034e2a4a40cc0551d222c0a33ac18b011a039414f8e9500c20acc045807300aa3ca478980ad0c561b9c31c88931032298c33a489396c62dac06c8dd913b202e233aced5169108062fd83328317039414f8675011a039414f8e95011601cc02a818b1e1602b4314862b0dea)))) (q (q (q (ReplayFast.packedGroup 6 0x6ce09e80c707f6362c28080c7027a0fec03d8d8b1b7e0b640d0802101d61ab415480dd1e7601540d9850b08e618845908ac115562cac03a8157027618ec36e862d066602b2310c0c7027a0fec03d8d8b05b2068401080eb005e3cec31283b70c4118960d9850b08e6031c09e83fb00f6362c6df82d90342008407586ad0552037479d80550a921a94709807503d2196c5cb86cb0c7a0ccc0a08aca866716cc2d3831d018e003c01f83ed066506ce063813d07f601ec6c58dbf05b2068401080eb0d5a0aa479d80550c4a2c840d98ac115562cc403a81571ca6365a312c0c7027a0fec03d8d8b1b7e0b640d0802101d61ab4154802f1e761a9431083b70c4a07a403a80550a922e5c709842b0cb62b4455b86cb02ae37c2356c0b90432166a310cac90c422aca10cc5f104311a96556862115850fee79d800f15be2b9c5728ad9018a0fec285848b08fe2aec57581cd1e950fee0078f4515ba01dc56f80c501162bbc6f98a62827b031c2f883fb00f636fc0d0802101d604f42cd82ad0172086606981bc827b0fec6c58501018e0b6403d81a101d63cec10c82a9027a19d6595862595962ad4310c1571b6914060e681c315790b6606180c515f504f621480771e7601ec0d080eb01ba362c02a80ad0c4e18ac37986e70c2e18e432b813d05b2104e5608aab1c9e3c1209ec07b034203ac6c58aad158604f459043fb801e0f3c5784219875639d20c9ceb51dd62cda09ec1571c7d039657483c915c9031e007803f018e04f45708b6b00f6068401780e50ae636f2072c13d01ca0a7459c413d818e17c409e8e95053e0634280860b086a01fc1fd83ff08262a7209ec00f032604f403f8d4307fe2b9401781a0827b064c0638ed9001e00fc02a862500f6362c0d0818d004200bc06e80eb053a18842858473087219d42b98b2b16f62b2c55a81e902ae086409e46759b162cfc56181cd0ca110e602a8ad316922cd45c281cd03d210e410cc63b0dba196410c4621853a003c045862108ca194603d81a101d603746c5800f007e015403b842d0ae62ab45618157027218ec36e862d015a030c57c4621801e022c03d81a101d603746c5805516922e7421c80751b2218ec36e862d0c4202b2312c00f15ca182c0318f208327003c0c9807f07fe00bc1c48d7d07862b8a0c9c1930a1611cc28383ab018e3b64007803f0b4e16c41aa8d8b031a125414e8521031618941e481ed0ae62d02312c1671b16003c01f805515a62d2459a8ea1161d0d561d58e1f001e01545798ad915ce182c2a9838104ea0ec456b869f03ca3b3a0c9c0c7001e0d5403f83ff005e35f40c94355818e0eac76c800f007e387c1aa818d053a3b2c03a8eb10c4701ec0d080dd1b16003c0458ad31e4e3944310c0c3161d06362f8818c8c17003c780459780ea39422bacac31dea2be2280c00f007e2ba45798dd91cf911962fd8df6887301545698e5f157110460e68ad315960ff62b98ac287eb2d242a98b2086ab003c0c9caf30bf62bba063c00f0be20a8c1aa85910546003c2f88193018e1644151800f07ee10441fa81eb0872018c1fe8b3288730a8c2c78549018e16440c5800f00aa16cc2d381eb00c60ff412c82c501160dfc18e8d8b15b20a5c772441187560fd40f543f78be201ec03c807f1516106c2fa8ae687eb0b5c54e43f388ee3c121f3c2971641031e151800f0be2031c1aac18d15c1031e2c882a3001e17c4063819395d2063603d8dbf03420084075818d0171031e00785f10792031c4ea819315c9031e15185910316163c2a480c70526090c007803f00aa17c40f58d4307ce01ec03c8ad915ce106c21083eb0f7e0d5477243e78b22062c0f58d4300c60f24063829300ea003c02a8ead01162ccc05686270de61ab41f383dd17190f9e2c8818b001e00fc1f5843907ba2e6c2898b0c832f00e40ab8066818f164400785f1018e3a5456e819380f636fc0d080eb153a063606881bc81cb003c5708b3900f60232063c2a303d6018c12c88191681023670281a0811707340e88ad11b162bba007c00f0176022c0468b6f00f216541578dd0811b022c00780bd018602ec0c9408b801e03140618afb1d16065c045800f018a02f406380e5031a02ec0468a9716d601e46d78b610ae6207c1f2c2c301710dee5928b6b0b5e169c2b48b5f0aa6291a046c08b032e0cc40464197801e03140618afb001e02f406187ce831b16bc2d38b5316c62e541f283310bf627842b98585170e277c6a1837b0ad103960c68591001e03140458b4b066606342c8800f018e03140728b4b0662022c05d8b6f00f21f0c05c82ad1c5d0636007818b818e030c581408d8b66169c18a898a801f02342ca818b001e02340458197031a07c41f3833113c216241bb8b0f07e30db44e443e7801e06346c888931d0a2dac5b38d43086219420c6c197001e19d40c6806113aa0ab476383e716be10a45b043e79d8e022c1988e2713c21f141f380b9087e274a0c6c197001e02a4055805500ca06341f88edd164a2d9c5af850b15fa122c23f8473158e29540718ebd0c6a18ec37986dd0c2e19640338e13007a152423243f1811602341c2ce2f06670dcc1bf418d8cea0ccc0cb800f085210bc1c28b6716c206342834385801e10bc2148893011a022c198838507e637ba1c2c243171636bc1408a9f04c623e2199c00f1126) (ReplayFast.packedGroup 6 0x1f4426e808f01722c2437a8629015a02fc0708a9e832f0cc470183ab01aa017c5878f190f8a02e46e180e11172069c551418d973a17c40cb40e78b4e16bc2b4817f01aa06345b08b2516be2dac07385530ae606ca0c6c5a70b5e15a406a805f066206345958b7b171e154c3e583e4831b0cc42d385af0ad206342858483043215cc4f28e010dc908665c28b9907962e7a0c6c331031a15cc2fd8a60831b169c2d78569170a2e7426e818c832f149c0cb8b94836727940c78dc311a9065e19885fb13ba144c587418d866217ec4ef8b350317153c5cf417f801e16bc2d38a6f14ea29ec54283310ae6278469c8e030ad219cc53c41679bfe1a420abc5910546017c00785f102ae00fc5738a6b15d22b5406a81eb0172380c03c83f70a4e2bbc20d83eb0a261fba0abc5910546031c0528ddd03d6163c701854902ae2cc45c58b09172201640f484210196368a0abc5910be2380c29383ab0546017c00781571a723c3c26e80d506622e1c5808f0d0171055e2c885f11c06149c151805f001e055c1988a7516c62bf406a8513102e02e20abc5910546017c00787c513ba0e0c05c848501aa29fc2878a7c827b2d8c0658afc81cb003c53680cb14f9031e052800f14e22cfc5908059018e2d242168f251c06142c59e847307020fd41d8869f0d9608d432d8e471625038606a8dc3057a3882063c59116820a8c0078a7101aa2b7459f805f0be22be479980b90a4e2d1426e8a5e814b02941498291164902961f38b38801f003c063813d1ba9003e0ab807f02fe055c03f80c7001e029456e82a71e690296072800f15be2b642ca80a5013e029c07080c682af055c0728595018e362c1578e3c82af0394052809f014e031c007805515b22b7c0ab807d1b420a9c12e825f06be078c6ca4157801e029404f80a7018e182c0708adc81cb029405380c7001e16cc2d382a101ca0d8c18c8d8b15aa07145778e0315ca07ac7ab8354814b059c05240e59a86031c00785b30b4e0a841b18dd90632362c07240a5818e003c01f80a51d2a0aac1af836306ca0c2c0c6818b1dc6055c03d8dbf03420b640d180dd0b2215d42b982cc831b031c05282ab1d2a065c6ea818d018e0d7c007803f15ba0a24126824715be3bfc1678754832f031c05282ab06be065c1bc80c7055606320cbc0c7014a0aac1b1830b1d2a003c573860b1bba2aec0b0819715be181421489d515c9065e063835f06ca003c02a859115aa2ba421080ad0c4e18ac37986e70c9218e40f0813f0a1a144c73c40a5818e16cc2d380a502ae362c16c83191d3d055e061800f15a9029606385b30b4e055c1438363014a362c18c40a5818e02940078ae715b20a2c148829915be2b74579827504ee36842c88ad515ae2a2c12f8ae902da00ec7608405164d055e06381571d06362c71e80c682af04f40638351001e2b7c5738ad902ae10b473b4157801e2b9c03b80c700aa02b4734862b1bfe2b7209ec6f7018f003c09e8ae100f606840178dbd001e04f41338ae100f606840758ab102ae031c16c8e87007e01dc0cb8b251d2a2ce40c9857316d608040d980551b2d080621489d516bd065e007813d04ce065c0d9c1c115f9065e063813d1696003c1338ae100f606840758ab102ae0b6471f86170de618d4313828b00ee037402a80ad027610ac239850b16cd04f60b3813c82ff068401783fe82cf350c0078dad005e0e246be8ae307862b9209ec00f007e04f40d98e950c16362c208813d03663a54305807b034203ac06382d91b16003c01f8eaf02ce01540bf8d8f15962ad459f803902ae01d46dd8dc082ff04f40d98e950c1601ec0d080eb018e0b646c5800f007e07b4757805500ca01dc1998197015a387c215842d07da2ae45ce81570a1611fc1bb8b0f02fe0db44384197801e00fc74a833300aa189c3798617040215cc0cb8aac8403189c379861700aa065c55c41b382ce04f40638ed90366362c28080c7027a059c76c81b300f6068407582d91b1619d409e8ed9018e059c0d9800f007e0864121825303e210b41f6820084a7194c03b807b034203ac06e82d91b160154056862b0dce18e4129807700aa1d02129c055158a397c557421980f6068407580dd005e00846c58651087106ce0078af30c162b7c5738ae515b201dc21681b3039a022c7018aba8367031403e80551ddd059e09e80c7001e00fc0d98e950c16362c16c84110c163abc1d58e1f0432094c03d81a101ba362c757800f007e015403b8333015a18ac37386390a1611cc0b3813a8433182c03d81a101d603746c583ab1c3e003c01f8055043201dc056862b0dce18e419983e90ae63c9c7828ab887d3015455683f316890cce1fe8ad28433015459f8acb156a2e2c03a815708ee2e4a0f6cb51166e15cc5ad41b3827a031c76c81b31b161404063813d1db206cc2d38d8b05b20eac70f85b10432142c28384950a420f240f68b95165a01dc1f44219827a3b6406381b300f6362c16c81a101ba03ac1d58e1f00aa0ccc056862b0dce18e4209813d018e3b640d98d8b06660b641d58e1f04310cce2d885a7075612642d7856900ee2e3c5658b8b1c7611dc408421980aa294c31141b38756387c0078af315ce2b640d981c315a906ce2a98077001e2b7c06280550c1904f6063800f027a06cc030859b055a2754572807b1b7e068405c80eb0431)) (q (ReplayFast.packedGroup 6 0x1640e480731e3906561238b9c831b091c58440bf9e76072400785f114e62c8c57d81f116b601641238b57017e010406785070a1611cc0cc852b031a06547018ac501c636e40a041958b4e16c45a784950aa6383c70b8156831b01f40f181e504b609e458a415780b2087a05fc059039201cc54a80bf015a18ac373869d0a1611cc52c8ac51c063832040c02306ee012415881ed03160174040807906550206011804906ee07b42f882810372063416c808100460ddc79d81570a0e142c286824e831b0a045a48a5b15f22a4c1b681a7117e225445a88c309be15fc1a0832f0bee3c8a0c5c00f150a29c4536857306623caa040c02300920ddc0c5808104a6086479d8195031a2cc20f6cf3b0b66169c0f68b23166e3a5c0f88b5b0f9a27844e785fb011e35545ab86f5063a19547018e65169d01260118f4500910cae06780b885b32bdc6c38a90859b0a040078a7105b229ca040c0810365062e0118377164202040c54049804616cc2d3804916a22cfc198831506e60da44c1419980ba066215ec9c9001e29ec02e85f1171613f427c89c7139606642924197967e38945a84049832e008c79d81c900e6003c1bb82bd14de2c845918af700ba035c198836d01921ef44e789c907da13740568b310c4e141c379850d0c92077c0f081a5034e054c5558a91009201b215ec02306ee065c79d80590102141c285850d049e0af4198832b070a0da4166432b8046065c02c80811e760ddc28585070a1a093c15e833115f60e141b582cd939e0fac21d89c4857b141c290850d06ee3cec59b8af916860db40648385057a273c1f583ed138a3d1c20b8b3d077e2cea15ec1c900e616cc2d3818f03be193436e862d015a0fb47a4863104eb380c18e424f88e601640e480730be20a040dc82bd066207a4166827506562a3413180c111f6093c1f68e5c86570b6419882750be206e41b680c91dda273c45a82631c820fb4553804514b22a240ba8d3285b3003c5368d8714c90b361988afb152a069c1b588b4857b07240398b3715262be40d380c106da09de0ef88c3117e19341f68b0484b318b4056408180b2008c1bb8f3b039201cc1298081066209641c284dd16120db406489cf07da02b431686dd0d263afa12cc24716ad020604084351e3e0e12129c5f1050206e4129833104b209d426e8b091b0e2a7a13ac9c911f20db41318a8c84b32bec54a8b57034e137445c4253966e2a4c57c8b45034e0db426e88be8433003c5388a7314da34e419883f08367091c598419784322c8419880231646065c02e85f106ee055c57b80cf00820db44e484dd03662cc2126c4211c99091e26e83848433008c0cb805d1e7617c41bb8157019e01040ca81b38a0e142c2958199899201b20cac0cf00b20724039818b066207a410c86290dea18fc32f824f04be38840d981a3033206540718f1a843307ac5a98b031722032475141eb884202b40668e108367033c716418b8be2149c59b8af9168a2d041b684dd0a26281a0abc02306ee17c42d985a7083606e40ab85070a1614ac241831d0315055e14085f10a4e06cc198815709ba22e44e989dd139223e404481d7151906ce2f88527166e2a4c57c8b45168210141b6851313d5065e79d81c900e6003c5378a7d14e229cc02c80cd084202b431686dd0d2607240078a6d06da3afa0c8c2350c65063626e85fb0319062e2f8841b0372062c19880e083172d0457c8a93080a069c4554157953e2c245c881a7080a22da070c99113160fac4c240c781aa02e2045c32f065617dc2d2408381b202e2011c08300fa0a7412e802304b1020e2d785a70106022c78081c9038e2b345b08b2516722dac5638e030ae615a45af837b0aa606444f2408b81c22b840e6808b018e2aea070c1c9038e2b3456380c79c0607aa041c0a51bba16cc2d380c7063a038478081570316020c5b08b2516d62b1c2b980e300b20eac4db8f0f0a1611cc6d58140810716cc2d3831d014a0cc40418b2b15962e3c02c81e901c626442fd85851716087c285865b08e61b2c31e8140810716cc2d3831d014a0cc40cb80d506621e543cb898b13220fb426e83330ae60fbc0718b35173a07a4285847314b2050431d86390dba1b9c30786630c82004c1278195006a020c12f81a3012a2a8a0c5c15701c216cc2d380c7063a16bc2b4818b16c22c945af8b6b0aa615cc4df418b8b4e03842d7856902ae3c042d980c7063a0cc40c58b8f1c76263a0c5c15701c23c042d985a7018e0c7419885a70b5e15a44c8898f0ae62cd40c58b84832f003c5bb8a8482af038478080c7014a003c5388b3916422b0c5a4805901c63c242858473028218ec36e8659046a3d3c58940e7865e0cac26f85f7080503862d985a7018e0c7400785f105461644073803f15ce29ac574805d01aa02e403c80e107ed039e2c880c70be2039c0f580630756055c2838de30a15055e2c882a30b66169c18e85f102ae035405c8079083605fc5b08f0f16c617d454b417f86621e5a0abc5b30b4e0c740078a751a722c62073c591054616cc2d3831d001e17c45388b3f00ba035405c80790f6a1ea4070c41b07d61e7a063c0c702ae3c040738e03075605fc06a805f014a065c5b08afd1e1e2dac2fc85730172370c07088cf034e2a5a0cbce0307563c046ee819708ca0cc470180d500be10b42b987cd13c2) (ReplayFast.packedGroup 6 0x1261f1804883230e3c69d418d80c2345a007c00f1501062e0078a7e8313003c53d4167801e299a0aac00f150504f602080cf1b9504ee15780b881cb396c03340e181c2069c0d28c0081c3307c0d48c4c818b0a34064836d056902fe336865e815b008401783b6814b018c1dd408f8d961a52046c0c51d9101b614b80590392059c75f40498dee008e00785b30b4e008c0c48d8b00920dcc18b803f00da29ec5b08b5106d2260c0478e95167e09240c5808c811f01b4580806d00922d4459583730b66169c0118d8b062e2b2c5b0836913061e6c0e68057051a062401f80c9011e2cfc329825f1bce16247a28b8e811f360c1248610811b23b41a988ea81030ab405c406d80ee008c0c485b30b4e362c18b803f00920dcc09d806d04ce2bf45a58057038202045928e950462064c59c8b170ae609845b582011bcd02061b7818904ce070402b8077007e0a2c4cd898307da379c12f82490ca62ce2036c023009204ec03b81890b66169c6c58317007e0dcc1bf83ed00da3a541188193011a35f40e68193031216cc2d38d8b062e00fc1b980dd01d6023c0408af515520da433f4081839a015c040408f839a2bec58a80bf155d023603b8d8b157a2b140aa836d027901b601185b30b4e362c18b804906e601b409d408181920db46ce80ad130618ac12486e7155a18e4052406d9b16062401f80811e7602341bf83ed01ca017403d85f10b5e36fc0d080dd01d606f406780930ca614fc20b806d02a6023c0e681391bca0382047c08f158505566c58abd158a2afc0e180c906da367412f82610ca62b0a09dc00f14ea29cc146813a827b3a5402d87e515922754199413b9b16003c5398e4914d229b40e6836d1cda299c06f8155001e362c534805700ee36fc0d181db0c96193437386dd0c7218b409d80ad08e610ac2858a808217032403b824d0a2a360431340e180ee07ac0568b5301922c0a052c0df02aa04e2024c02303120124178823300923a540078a7b14e202942b98a84814b27542c880e08093008c6c5808d031200fc024826716c22bf40e080a50596194a052c077164a029459c8d830ae6196c5b586cb0b2218bc5b1813d1d990206040837e8093008c0c8804881cb010c03d85f11af102fe1b5867e811f2af41b58983049223b2040c3eb01022652046c05700b22b02024c189007e01ec0078a6f14f629b414b81c300922a142b98a71053a0232024c07700b2003c151859114fa039421080ad0c561b9c32b8049043e078c0f4825d14e101261518eb88047008c74a804915ce3c044ea8ae50852023c56f89d515ca016c5708e9515ba0a4c0078a6b1bba2b540e180c906da08c40858d9c811f0124011800f046629aa024c0231d2a3774024808f16c216545a58afd019206fc0078a751d2a064c4ea820116be016c1188ee8811f01241bb80231d2a003c0478a7b16a22c0459f819706da0cc402080cf057a16540208e9500c227542cd80bf031708c413f417b828603ea047c02300920ddc04785af01cf08c42a040bf81ae01b406b85f10b4e16c403c8e21013206dc6e1843b02f60632047ce95001e29c45398a6d059a0cc40c5836d13aa273c4e4859b14f20fac4e28a83082e0f0453b40498046003c05f8023001e012407380231d2a3774119808e831b1254282408f83923a54785829f00c2003c5428a71085a15cc19887d113c21f3404786f50c5202b404180e481cf008c4ea8591046603860078a7d14f20f1c54140bf846629d2024c23314f5008e0248ae700462b8479d8adf06ee2b5405f8ae115b200fc2d985a701c210a41f68ae504ea0912070c0770192070c02c8ee0818301f469240bf8046012456f8ad501922b840e18ad900b22b9c03b8f3b15de37cc770408b808e34ca024c04900462d842ca8b4b15fa03240df8377164a0a2c02c807306de02fc5b380c101c202b42148b5f001e29d45b180d70516016404540e181920a2c6cc40c196962bf40648d9903d502fe039842b09ba36743ee89c91416097c1248d251671022e06481bf001e29d4283850b1c06143420f8473158e038c0af813b0c6a1bcc324866b03ba0adc0d181a704be388454b408186a60382024c02306ee012479d81c9001e020453d8b2b16a22e3c580805906da03241258b8b0116141c0ca864d0dba19c4755408b96a22c0406480730be22a6c0dc81a71186141c2c4850d1a95020601183770092020405f818d018206641b48b0f14ae16cc2d380e71c060c741bf88f309be15c42b6808b1305039e5878a5715ee16bc2d3856915fe154c50489cd01ce28520cccf3b039201cc007836d0192066459a8a6f1caa141c0ca864d0dba18b405680571c2a380c560419981920db40e4807300b2066421680ad0c4e1bcc32481b3032a141a0d9c1c900e6032402c842d015a18ac373869d001e142c2398a5914d2380c7058a7883330164064836d039201cc0078a850a0e142c23981950c96193437386dd0c7218b405684291652038c0a041958a1a033c020805d1c120782060c4f51e76072403985f10372141c285850d08e6065457b8b0f1d4e2a3402c80c1015a29643158abd0dce380c34e8e0b15fd06560e4807306da03240ca8a91034e1d0c13b4195839201cc02c8277034e2a8c2168a59015a2a243158e330dce0e042a9869d076106360118049031a06cc0ca80c9085a))) (q (q (ReplayFast.packedGroup 6 0x111c257835504ee1ed403f807d00f615f41f58cc119120cb412247558ff612bc40b47478f4612bc3d6474380f201ec27681b88e831e74190876e8e63009c0a5870702a21c3e34c87ba8e0f01e403d8177036919ce33986fc8e0b1a741994703987e06ac6084701834a069c5fd46ff8352308237bc147089611a469a849483fb15fc2c2822d0e121bda0fdc1fb03fa16ea37dc6cf0a311be603a82890c310e0621683810aa60e0a071c0e30dc1074614b81d11c391bde2e585fe8deb1c1437446f38ad63444658855319f9058e602816317d91b0636084e28ddf15740d946e785620912372c07d054e02e2371c0df01c62fba370c05717251b7e02980328dbb14ec36cc5d90b7502fe14482b5017e3a2236bc0f102a11b5623f81928da734642fe46cb89a617aa363c445093a0d5235dc4450d751b0e24e84fb0d061af628c82b10e191aee24e868306aa1acc38546b189d217ca353c4e908d104d62ea85e4825f04d400c812e84cf099c353467f8b6a14fa133c81b04ce20c403980770d7a1f8c36388270cfe0a0438686b11002130c408870f0d051ac627c849b00ee01cc33f86b10d9e145c361832f0d66099c418844706661aec40886c98ba6179235dc49b0d751b1e133883110361af43f1807300ee131c26688111002173427e863505021c3438786008d7b099c418807300ee1af441384c7099a204440085cd09fa18d4140870d0c020d4c3e446bd8936099c418807300ee13e433f86c30d621acc19786cf0a32145c0ec873109a2132c4008811088e352435dc5cd077a11e235ac38f032d1ab62d385f28d5716fc354c69d06fd1a9e13385eb10611a961c483a88d3f16dc2a2469d84ee091234cc5d30bcd1a5e27c85188d2b083c18144e5874211ba133c26709ca209a345c239055a163a342c5db093119b62ed83168cd30b542ca464d889611b22f6c20b060509c627a85fc84cf17b43f8826704e213a4326881b10021b0c22383990d660cca138c7f104e219a42a042718b7a01c403a81ff041608243c487650696160433382708cd316bc2f9438b8b6a150429f805307160ea2133c267093612cc2558801102213a4331c44b08d517b6133843b0b360b543f183210f1235643d844e787421512133c0fd00e601dc038881b04ce17b427381af0e8e1f24334868b050218d4336465f8bb6051c18b44e78c86392c13385ed00e601d440d80770d7e198c27342678cbe206c07e85bd00e601dc0388d65048a1afc1338635035e1a14400466d8cda2002334c07300ea0ce41a883530cd11a4e29b853e8d23067427d86cf0a2d1a362ed8147098a124a272c4b909c91a16336874689cb139440d46818a7200ca336c12702361e24191873089cb01cc03b84f909ca0a04358870d0d9e19b428c40eb81d6065233fc4f909c919f622386758d8619ce35983548cdb1714300835106d619a61ba87e28cc7168c19d87c88cbf1f241a0833f0eca1e243d8865b840e182a092c12508dd189629c86248caf095c6b24653857e3cda326c07300ee13a43264651859e0de2326c81b0c6a2002323c33b1c96190a322cd6505ba392c19d46419b3e178a31fc2dd067518ee16383728c73110405c4635888e139a318c0590d3e386c6d38e1d0c5f00240ab409189e6024405c862d80f206e2315c04d012d18a634d8dad0712125a313c0f10329189629b803284a309840f382508ab315542ac85ba87270e4c1c885ba8c470ff41d446218262184627881b88c1f112c234460d8b521792305c2e305f9181e19087e68bf30a440f480751bad17de27785f28beb03546e545ef80a60ea22bac05f027515c62a481968ad305340178d3a8a1f0e1c69d450183e2137e6db821c88cb122c0c9445f85ba0cd222ec48b1a75116e7258d6488b30e1c23f8d3a88730e1c1d4441f851615346a08156882711dc0a04411870e0292202c0e9029509461448e4304a1100e1b2835a87ff05ac03343fd871a0e2c2dd43fb80ce36cc0f843f79c6e17f21fac24507e70ac428b43f1808a372a18dc15b03e10c4e18985ad06350fa60648dcc87cf01646d143e380b2183217dc05105f5010e0218dca878b0a3475543bf80b639921ddcd151a250ee60318082876f070475e43b183823aea1c2c3db0789019e02a8066842f016410b425180ea09420cdc07303350e0e02d83b08437016410d421d80b208720a0c057028104fe02b813e8273015c09c42f98b820be21bfc5bf08bd0dee2df845c86ab16fc22d425580ea0952199c5bf08b10cbe37786ba845b1bec116432b8df61a9a18ec6e70d010bc63798ef085b31a6434642cd8d3219f215ec6990cd10ade34c864685631b5436942818daa1b1a13cc6d50d7909de36a86b484eb1b5435542678daa191212ec6e30db1096e37186a884af1c1c36b42538d2e1b82127c6cb0dbd0936365868484971b7432640138dea004a123c7030bdd091638085ee845b1be42f7421f8dfe17ba009c60700250396061805501c9086619881c905260d5a100c059123d07c607180571ba507b62e98d7083d701f46a641e380fa351204ec0790139026603c809883bb018468e41b380c208b20d0c07d04b9067e03e8256833301f412d419780c60eda0a5c05f0295053e02f814e82a3017c0a8409780f2025a04ac0790129026e03c809a829b017c0a6419580f6067a0c9c0630771) (ReplayFast.packedGroup 6 0x10a46ac43511a922de1e788b6902323cc47c419b8396066a1e2c1cd02710efe06483c4852b0a541df44918fe61242377c2ad0ddd128e2c0881087ff041425140df85660de201cc16101be00e41ff8139014e027c503c21d1b62019a1ffc0390c7a34f46d3861d043a02841ff49eb81a6026a4f2c2610189278602781328dff0d341a788e8834b069437f8c7893bf13a423548d58792262a45cc8b917c10e1645c8be5070a2fa245cc8d5117127766db813e8a7b16ec1fe853d006527662e28d1b0bf927560fb81ea93a70a5c1f149cf81f235f24e6c4ed0be520360f781b2809b013404a47fd975e058461b47f7901a1ff425387f6901b12bc250880c939313bc23749c7888e0cca4e2c1e50f4d26fe0d181948a07148428149b78a4617ca0d2c1ab034a3052248c05f00c6141c248498b93160f4c1eb8cf89317338c1ee8ce6930b14fc48fc5b508dd22de1e388b691f7018c02f85b50b52126230ac6150bc523e647c8ce507be339a47cc3d507ae33f2479c3c3079e0f3467748d5879a0f241e78d08919f07a41f346f7852238a20c4c5db0ded01260248188917322e41ed83dd19f922e667a83df19f122de1e08bd0915714d42a045678b6a16a424a45638ace16a42b1489397e207045f644e5889613bc27241c78b8a17f2071c1c701c5003e00785e518b220ea438c4451ac520ee031805d106e33fc1ee8bda906f0f241e38bea90632f6c0b08c6a904f1114199448180c6017c02e8be7176a11d45ed400f8bd61204007481f82ba2ea23f8cbb102b22eaa3d7c16d02d6058461947ad82ae36dc0a044818a1212042f2400f8fe2017400787ad01621ebc2fb84428f5f017c02e87ae8fe31eb40a986c909ad1ebe636816117c51eb63d687f08da71b4c36647ad8996134424d81351aa61eb43d748198fc618023f8c1350e351f8e1f9870c8fbb356c199469f841e1a7c17e47ad8f561e943d687a08f9314d42b247ad888a358c28b86b90d991e9e14583e68f3f12140bc814c88db0074012802b0062337c2364789907a20ec19088368edf02cc2c7473f87120fe2388c1c306d637220cdc4dd03351b9e0e681408d8f154c2b9825383d2055c32e82530b151b1612e86c48d4b171c2f1469d8b8a178a263c34f098d13de2a0853f00a61a92263c5810112096e10f825b081911ee2ed848e88b70b9c08b830088af13e427043ef809a02721f6c07900fa0d6a037c06f0f2d0ce603c807b03690b8635786b908f50af608184a284db13ec27e8816810f10dc28b406f80de02443dd80870f5201e403d826d0e7e184415e42df8dce146215ec26d0e7e1eb43a98789068201e403d87a30b7e0af43d382df037603f434e86c685bf1eb43d384f70a061e8c057802b002e13cc3cf8443075210dc1cc8ce8857b1e8c3d680af0056005c6ae871d1b960af4279879f08860ea421b839918d205845e842bd8b7e1e241a0807900f606ec07e82818d3a1f72136c7ad004e005c03d81a3031e09b40f68d5d0f461c7409681d5020630ea136c7ad0ea61e241a0807b0a061e9c74784f705022bb4122408780de1eec3d481ad0e861cfc0438752835b131c34c4087831e01f403d87a70a1613f440c8c8280df02443a981ad08ae01bc39f408589d61fc2037c7a9031e1e2438883410b7a01fc03c806f00fa01ec12382b7057a0b643e4876f08b61ed41248c0f067631fc62f833904da021404382e105be0fb41f7828d039a362222dc18f068207fc17e830305b603f422d8265035d1f263c4834105ba206422d44578e861eb20d6c753035a115a3a3c5810fc5115e28683410b7a01e403d87890e7e115c3a387a3048a09dc0da80fd0f91115e03c807b0c2106b63a983410b7a024403e807b08ae1e243d182471aca0adc35f87a9031e3a3c3d384b9035a1314640881984921ed20d6c07b0e3a07540d6815918b917b609085ec8fcb160c2ff44578ea6115c0d18027002e206417781330fc92066257881904ee1dbc2f6820b01fa0bf41bf85b7072e150a40dc5b705f920661a085bd0f120912408c57d0ed12006104827c8fe713a426086628fe301fc03c843b08351f9e12487cd80fa1f343f381a70352311a3f3c7cd00f201f45fb81a5182d1f9603e807b0e7e1e8c3d487b50ede063c083824918791f8e2bf87f28fbb12c422383548f930d5422387a88947111425183548d6f0b3435b462180f2009c00b807b0c4206d2387c18f1049024604880270296054438784cb0f751c3e013815101221c3a22dc07d00f60cec56d845a81231e5c048835106ea1f223e7c2d506e51f3603c807d00f6303c63881ab18791f261a9879c8f8714d42dd47bd8cae15e23b2ce370bfd02463de80908e071d442bf878e880f20bc2bf8766812301e403e874101221e243a9835b840e0a0a048c79701221cfc3a083430b7a091412382d906b60bfc16d8337031e1ea21adc28104ee1e5c3b280b506b6024439f879d0e82009c0a5807900f603f40bb81210f461c0c27587a90f3e063c2238635080e3042381c7470f5a075c64947018e021c0a203c40706f51ef605a87b186c60dd2380c701189606a460d47038e0631d23b2c0b506c61d923cac20b04791e262bf87b48ecb01fc398c0230be51c1e27c84e281231cc42de802702961c1c0a88d570f2e02d400f807900f602443a181b501fa1e8c3d6879f0f52)) (q (ReplayFast.packedGroup 6 0x11ee03f8b2e872b16d42d4853908f6126404888b884d30e546d6426584d232d46158265193d09a659b826104d230a259bcc2304c6327219ac24906692cd6591876f0b292cce3b78b228ffb014c29f41598ffa05ac0ac8bb2966339fc0dc4b2f871200ca22fc33f08bd2cb60cb8494965736b40114b298b720bfa566c4b91599295e2e08a569483173452048fb855e163a45cc5a90b6a22e447d4b27933613e44ce4b25832e386257bc3c117b123ee47d8032911f2bdc4478a309647110c2cd4b179a5e0b9c58b4b218bb22c342dd4b1f81de268a58ec9e309f6276a12bc2570af12afe25c8abe949f07f45274b1b81ea16ea58cc0b306bd2c5e08982fe962b33fc41b8d0a94bf176c52f481b90361502173c2e505ce00ca22dc39f08b52c361748b0c9627018405b894a9623249c2568918961f176c0a38ade961b0bac0194acb939a16546bd802293cf17f430185cb13ce0d4c50b445b824e116a519c4370a3928a627d8a3a910328a444044b5896a2b2c25d8a3296133a34011445b88b60c04172803293d327a42c289e6960b176c22982eb0b7511ae2788cdf0066045423549f592be0c844fa4b038956217a567c1470625046608c830293130d4c4c44a2f92be27d41908a2b959e26ca4fac9f513f612b450949f5896627d2442c36906d63242440ca2b09fa28ba43fc87f110a13f444040ef86a6264a076c0ed01de16ea560c4f3083925364ca89971582266a4a4c94f129a251c4a48b0189f22b024a5c05f06be0c4a480c94d09fa252a471c90111c527ce25589f295ff052c24a4aa195422b262ef8ac9064a24ba520c5cb14812bf6059836095f708fc1f8823888171714384840a94b32964190893c94b329644a94ad995b23592360c5cd09fa112436085fc95f3134c2f34af7888e1124516443d887a02e257ac4f108d51b163628d1e91130c7c4444af3895625a2578c325109d2bbe1cd846e8a7b175c29e49018642240241fc325107d2bb655e893e95d30f0423c4887910e25d2573c5db1ad12b964cd8321126d2aae2e6844909fa1b0430048e59556239235ec6bd0c01138e2cf84e28da71b4c28c487f89f213ec43f49fd89f227f2571c06301712b861c980a495bf141c24942e1888a0b8256ec4510b752b6e1b58e38944734a45114ad98d7e138a348c4ad0d22352256bc5e50bd6174c26b4ac1873210dc2568d5b138d286e1cc8704922f0e646a4490b921616042be89169217286c2bf890a8fcb1f9456088e69447111c271401b803600c41d449258b3e1c1236cc5350db11c1e2238706921b24942be857f12192496511858112492b56106854695a70e742a24aa7954e25541a388e8896b12d456549af8b8e26ba568c53904061512567c4ad137927d625c89f492bf257c4bd84ad12c9257e25c84b312bd2b3625989ac95972224256887c95932af44244ac780ba017c0c24ac5958e12b425c8ac4958f2b242598ac68daf06dc36b8180959328ac2558a32958f127c51f4ac5894a28b2561c4bb094a21324b3c4fb09f2259a47dc50711f52b062c08958957f12fc2558880837701ec03c81ba957b2af41b28aa1063e21a255ecaa113452aee6d6841c9573218c18f899c95570d1455543f3848a13ec25283f2944f289c2be857f1221289e4958581144d2ade2ec82270a6a15824fec4fb13f92ad64de832113392ace69d8564956313ec6b54aaf83aa0b7a556c5c70c812aae1a58902910f283418f888695530d2c44c4aa7868a0d2c4844aa589fa13e451f4aa3864a2142472c8e5068e253a550c3210646216254fc11b130919062de8640953714e41018540952f14d429f4a958afe2462549c447111f111451d42b7856e223c1a3889e95230d141a6834b11292a3e296853e951b16142e585fc9517111c3824a8985e61692542c4fb0bf92a0e19088b28d03151c2a083a50d012a0674c859a94c33a742cd4279856209e413b85cd088a13ec5304a7f8bb20c6253ac5350bb229d2382c5bf0e0929f6162837894f70c844764a798876164a1f2c2d707c929de025809c84bb16b42f2421f843e097429785850aed1f962bf857d11c1102e3f28592856f0d3c1a488de8363091c04482b7036109d6044824504ea102a1cac395071214fa504c9b3141224ca53ac2270ac929ce1658e2288f71a1423d814709b529c66228c51034e302a415c4fb05bd1f7e41587de94df03641bb4a6d81663cfa535c32310e529a608a803294a7173427e8e38911b223450c48c39186294a092c4ef0746049252dc76d14b61e62533c02f1b5927461a2833f13a128261908996911b0c7c44648bb91762822532c03f0be5298e2da85a9091d115e22b8447095e19d2514c4f909f628a222bc44708ad29861998479077a145a52fc4530b7522e624c848f028a136a1c2c8b9070918d622386351aa20cca51ec4fd14792976257837e8c7f0cfc31f4a5b86421ee252cc3211341280e1908a0284230e94108854494af16f42df896490570c8441549d98a9e276245dc33f069a22ea52ac22d0dd61a72461c34d068a230a44ec89d12820d0c44f4a5391460d244a94a4798920da46254a0b8166068401681948c8b0cfc32248b5867e0d341a288b48c8f0b7432381ae913b0d2419e889c9413250c1a188a28d8f0a2436341d180b207420c4c4c5031123e60648dce811b0a2c04648f381ae) (ReplayFast.packedGroup 6 0x542538cfb195e31bc4ec80e5034604ac0ca8153191a07c431e8da70a02086c050800507f5039624886f5094e017c63784810e2e056c0e083211dea000c07247178dea129c64a44918902003c37a805f0f22129c63784910e76046c38b44918efe00840d18195191a063c3b840fb81f6174c00786f50baa240207dc0fb1ade1bd43f084a7095e12443ba87db0fae176c3ef44918dea03ec3f084a709220c843be44918f421bd407d87e1097a12bc24d8021002a2b1c09584910e491e8607d87e10b561e8437a84bd094e126c3fb86790e4d1e8637a80fb0fc212f425785db0f42355c38d47e18dea03ec24d805f00ba1f8440984a91523061439a40fb81f635bc007894881f703ec37a8a8f152217542e989009523204c3f0c5db0f7103ee6b787e101f61bd454884fb0fb52a462ed87988fc30c8407d86f50eda176c27d877c81f735bc030805f0fc20c843b685d9062603ec3c347e180c2017c3cc85d906261f8407dc3510ad603ea41dc83b10310cde16e833f066d2a3e27d86f494bf111423c4a4586a20c4c3b6471782c21c5a4ecc55313b1277e1e18cea9013202437a49a189f61c9a404c4fb09f22022480c4fb0f491f7e02f805d06461c6c26281848f07041c1bf46f58f56018402e823d0dea082c3ef87829023018402f85b70b520c623d5c06100ba0b5411f473185c635fa37ac1350f5507ee0fd81a08de7024c56042b795220ada359c5d515f10fa614583e88b4b196430e8067000a055a071c07301c514f602883a8883b2684192886685e7133c4ef42c1899e14920dbc2c106e104565308592821b1bf435983550e0a0bcc1cb8a8f0b4903ee37a869c804b0094076c20b10350096012853d12920094076843b010a033a076c0250c6613cc54d853d01da0e841dd853f0b6a11bc08a80ef129200ca077c07900fe1072076c0250a7a252401284f301da2a5c29f8537032e03bc26d8abb027a03ec562881117a62bdc5f440fb8a7e14dc2d485b509b62c92076c0ef004a14f41ce80ed0a6a16a42da84db164a2b1428280a5021a343467d8395078e022c68340ed95360094319853d01de0e7407d802709b6253458681b706722b1407641b7945e03e62ec822702920c62076ca9b004a03bc07c853d0c660e7407d84f301da03a40db410d90fe28a41918325120103b61ce84db129a009c19c80a50a0a15041cb810d16320fc40c58385086a23ec1ca86f310fe0c340768158872b343467d83cf17cd04364a6810d06250ce622982698bb6052459641bd961a297a07cca9b004a18cc29e80ef073a03ec0788541004e136c07c894d145e0294086831316320d7c1618afa821b08c41118f3d070903e607c80f109b62b7c2ed894c81f700cc522833881df009427980ef07422a7a077c0250a7a2524134853f0a6e16dc2da8a971536009429e863309e62aec03c8033021a2b241ca80fb02860514052850509aa0d740778ab5037a33b468683c119f50e56086853f0c6603c43988537152e065c2838394959316a42da849b158a051456f4aa582860c62134c02509e618b413449cd8f760c843ce462d80f618b2134c0250c662a6c1ce8033021a13cc13481b681df28a44d180ef19b509a6012863315360e74019810d01e209a4398c4d503011bce56284d514521bcc1908ac88de706f43794269804a18cc54d839d006603dc078853d04d21cc4304866c8e6313cc1ae87308c670e9456a453d89e60b54696859b0a7e105c5984025804a082416588ab0a8216bc5a240cf8b360b5c62b4025804a1a6c6b789cd159618ca012c02509e214f454d8b4b0776033a52dc7370fd20c7c3c9446b864a0c8438c40cf929213c459c803308d604540db80f101ee033c4a684d9168e2c6433640cf89e2033a517c5d9044e2aca0decaa513f9033e0de817d0133033c04c49499626296a29ec2d516790eee29b839f0a7d009654d838b16022a5c45585350872083427b80251ade0d7401189cc804b0ea41c3802b004a351c6b7835d05da008c29e84d5145e0d74584888512920eea584c4d5046a08bc2b185910709126624c89fa910b2214664836f19252c065848abd15da0ddc34d8acb9596273411a804886ef0b541bb4aed95da2cd255acab512712bb616b82c3166d1bce379897695931bcc4fb8a0f0d22280255ec5470a8214dc1d4494d95da2af45644949941225241908939126e2c04498494992922ad4593894c9613083456a804704820b545848ad5008e08342a085b7048208f414f8a9b03660b5459f82d7003a110c0cb8384967f136c59f84d496970e9c56a43778cd223ec1bb472f897212fc3974b498b6e16a418b4b47813206f21ddc3bb14252d164e68b34948317145204025802a00941d44b0989da17cc2d784f71611215e1a988569687088c2c74439915614d41138b3b041a10e25a0c35f159d2cfe0a3835f0cd92cf6591859b01a62cc259dc5d90ac928ae5668a2a88b70e9c22d4b3989e206ec08d8620954b0c844b34a4580a204c2514caa51452291259bc4430b1e164a597ca350b0a28da58bc69b00452b762ed8adc857f0a0c14282bf03410eee5538955121227c450283bb0b8219162c0843709f60fd2109c213162d126624f8a04837309243224113837a06e4089849891bb0cf446e49f3896627ca4f7c39f089a11ba45cc5810afe27ba24cc07b0065))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc01b85bd0cae01e409680170052007c0158131022613cc27680af0af6160c221859282631884096c12d0262009c00b80ed02561e0439e87790f1e0fac070412d826200dc2ef8079004e005c03d8085025a1c6439e812b0f0a12f40d280ef09b504b601b80850e5e177c2b5808500f2009c00b807b01de04b426d81a504361d220d2c1a50c3504c61778027002e04c414181a30256038416c80ef0e521c8c1f5873281c301fc03c807b01c20d6c63b81ab18250a0e098803700f201ec19186110e2504c61778017004e04c401b807900f606d414183230ca21c4c39987150fce1c7a1adc07f00f201ec0708c40865b0d2c39c40ef89de0e8407742d9864600da141c32106461c820bfc46b0e420c8c3bb406f8e8e128c1c640378506209401b83ed0e6201ba01bc283006e05fc310874e82ff0a0c41a8283006e1cdc0bf882d03aa01e403e807b07f631c416c87d504920d6c3b542d983461cdc013801700f61e4c0958101187500de0bf850705b200dc01583b51a76112c262868d0122124a16cc28302fe20d441688070b7e01fc03d88250a0e13e422382d90fea0fac645832d0fa90b66403844709f216fc03f807b05b21d3c20687d5031e0d0c645856f144510363a7807d00f6320c1fdc18f0fa90cb603f807d1a560fac1968cc285b313cc256807f00f2106c0778435072e1f72141c0370056354c0cb425780f201ec0da807d0fb62eb20bfc037005605fc0d68d3a82ff05fc3b580850fea01f441a807900f61d0c3a780890faa09243878c0e82ff05fc01b825704df0b2c2ca42578aaa1cea0bfc0370056065a01bc0370e62103201bc40d14ea05fc01b87d70fd105de163874c806f00dc0bac2cb0fa502f6113823e806f103453a817502fe1dac03e883305b200dc41a87d504920a0c2c883cf07ba32da01bc17f10661dac41a82d9056608bc3fb817502fe1e4c1a2836500fa01ec12b80bd006e0f7c1e78c9b197231f452d831f05ee0fec629817718cd095e297857f00f201f41378c250cca152c12b42d982ea05fc41988350a5e15fc3c987d5049216542c185790db60b6422f836900fa0f3c659440d82fe1eea1b0c089081905fe09a863b0f3a354c31d80b5026a0d840bf802900f606cc3d984dd06a61e5a26ecc850a9e31ea0bfc135016a18ec1af807f00fa00a42f285d10ba606cc2c7850b0f660a0c343817f194e13743d447df879e262a31dc0b5026a0d8c31d47db80fa1f346238c3502b61c4a0d4cc19035231ca141c2830a9a152c650417582ea1f6c05a8d748faf02d46bb4283850632fa0bac2d502e90a0e2a78ca282eb1f6c141807900f604d441a883305961dac3eb85410b6e16a430587d504922004119831914b605d43ef4801816a01f45e0854b0b1e2f0a3ebc283026a1f6c165876b106620d403e822f046a1f5c3fbc2490fa91f862a78bde8fbf1f340da874e8fb729d414147d79782153c5dd428380f201f4037820905051f4e03c807d100118ee31d806e85db00c401782ec8233081c08c47b989de0e8448f84e68f4b15f411647a1840e09fa3ccc34f04591e4630b80668f0f105c315477f92d20c844ff410591920414452477d8586088c11f47758b1a165219dc2dd04920cea3b8c47f03211d6e19088728e9b0824142473b8412150239ac4ef074211a20dec1bd00650ad615a8ec08e4f112c392c5db028e125238dc4f9038d026627681948083010404c438996560e24011468d88961a3238bc7f309d2130402884688e17209c2228d4e8deb13c423746bf852e08722fec2a90341138e27c8d190d7e138c2fe468b8b7e08b2343c6871956152c65646878a9e153467941b781ae34ec01580b906b206da30dcc051886069c62745e7849619c22eac3cf18b50ad630d82b482d305a43d7881e83cf0c2c1b840bf83ce098405f4565806200bc17683fc8a030a2415c449181e205321f3c38f0149002e005801107cd12064ca8321126111ee0a38184871b0e34488847b0ad6243c54b853511de28bc1dd843888f711ec2ed88ee88f70e3448880ed11c21d6c3ae856b121e22ac10688ef0646089c4228413831a2c34573438d8bca1754477425d8416097417e4337844a02e210dc20b1155063629d83b30ac905661058a9b1a6e1504180838d00a2043c019410d888a043207dc2d511561a2c2ca40e5831a08e205bc05308f5028606b805d017100e603e82a5017100560e78412801f1c6c18f8798800b0054007800501f61bd401c80b709360284408876c816f018402f8a448143018c03086830e161a1c2b28d670f0d00e605b8061064235bc4a58798802b003c002806100be1e9418983510b8a1bd424d8509101220ea007c00f102603ec2f2400f8dea13ec002801502a6003c26c40158dea018402f8015007203f4547800f0f221ee418983510d061aec3e98709100a1a2408d83370e9a063c4114039802a017c02e817c802b039437a40058a1203ec37a805f00ba00140c1801500720284072c7351342003a050c4a902b100e62f38812802b017c02e8183002a1c9c25e8158802b017c02e818300c6018425381591342120467d8caf18de30e44ec8038800b008400a8005158e04c2002c809001e00143be881300be017419181850e4d0016404800f0a121bd402f805d0902001454884a902c231ba002c4810dea018c030805f0042) (q (ReplayFast.packedGroup 6 0x10cc2168bff0487301c3b88c0083f30f7460141eb87922ffa0d7c061061216ec1fe80f519be1152062c0c51806016c5f881c102ba108c06581eb17ea0dac0fc82430c7a37a4047824d0c96186c194832703c2076c17a8513035e01cc12c828d0df106be0d786431a32392c31f83570536071a121cbf10382016c09c80070dc6096403d828d17f2035454e41f997e2032c0ae81c11a7a092c09c81db01ba26fc37141eb83ca0a5c10b86591cc234f470e8007027103165f8815d038203145fa81e5052e085c32c8d3d027e11cc23b8610818b2fc41b58351026e08cc5fc8371018a1c440fc8b4911da09840f58bf6818b0324146836b03fe05740e0825f04fa0314121866f0cd619c46f4831d0d1e092c0f8832706ae076c17a86468e2307fc2a046f984662fe226fc3d1180512d600f82ab0171103626f813e849f0f5c0cb838717f903366058427019a15241438473081a2fb402b81cd0e1e2fd41528bf70df2093c25a470f839a015c0048e1d1ca2398433d4009800e00243d6440d87661032381c07503d21e9a235cc0b086210b42358bfe8dbf0f6c5d046db8382070c5f6830b17f51aa6185815101e62c6a201c15302b6052c5f642b58512098420182b48ccb0aac332468d9bb61a341858bed02c204fa346c1dd0d0f2ffc1c9c3cf18110b264e782a706c62a1c182830d02170e4c2dd8557032d00c603186e5017600c45fc80d51742042c14ccec917e9042e16489d480631b940188a6d180100c637282a70216301423f8d3b00620682085c05702be042c0d18a0a843b11cc4ee821d0a9a302210ec299043919ee0068156818f0174063467587920f346018521180919b606c8621180511b60e1828d05e10a4e1b581c300ea0a4c12c87111d4a068c10c846c8ccb07dc0d0461b80ea0a4c70e405f80be186c0c3465787be302230dc05f1742051c30d8c0308462ffc31dc50f0c430f4c5fe461b80be2e8405180ab028e054c2a88bff085e18462818c068aa32a1c28781931a762ff42a485d9072600f41848a0717e9017e0bc805e861f0f34602429185160a445fc855117ed017e0a38a870c22300c02f8bfb060e0c3c30d8bff0862028605082af1815186e1c98d3a8c23051c211842117fe0644600405f80be035c0c3405f830e2fc40a3814300be054c0548c0506d606dc5ff842908623004605807f01720ab415482a317ea2fdc5fc81e907d30fa42f4c06d0933068c236c19517dd06de0db8d3b0a1e064c23689f30bd21262303c3fd0dbd17fe0308a871d82019c5f9803503de00f401983fd17f917ee0e081bf17da2fbc0bc84830921162e60281791d3515ee1b781e087970f2c60443c187822ff22bcc075119d115e0e281c1180e115c5f6456f80ea1b945fb4555843a0f8c6d480010f2114be14c85530862160c10a83ab008a035c604856304ce0f2c6e58c0502f22fc45f680c903820f8a270c3c71811028621484231802300c03f80a089bb103c5fe44b58b1615cc235cd43180102360468bec82c72fb40b18db488bf0ae41b78bf088af120c281440d880e34ea1bec55306fa10c41c14407891617ec60343fb896a12cc25f84b910f50b6616c83fb06460c7c4f843fb928e0c944ad43bd85961e821dac32d06820d1c4a0438d933e0d4c4c7435b8186395a1aac80d04810cee586866c865b0d141a5833f11ed0b6643c884b064221b2141c265034a221444a405180a204ca140c85710b109b6223867509c105d61a9898c82d31ebc0b487f0825b0f241de8bd4806f2f8c1e78cf6803f05d46b78037003e15ac20388ab041600a6381812d0afe181a00fc0ed003e00dc6b78740803f35bc00f80b5005600a429a8227168228ba014c0371ade177c0128175056e00a42de8d651c9615ac136882e80df01bc3bd41bb824e06ea136c1310ece1d243c587cb031e0cea0ddc4f1037506d60eb8a32805300a401b856b04362072096c3210eb100a6014828101fa00dc3c0826d03fe0a0c0da867b04ee0b6454b812c85b31fec07e802b072e297440b80850a790a0e19f87c4850300a407e8781003e046c3a280ef0fda0d3401b85bd104215f413681ff03ea0d340da426d806e22ac09641b585f20b743e2413182620d3419641318e7a0d3c3a840e181c21284257880e81c31fe425387fe805301e403d81b50e8a1e041a680e10f9a007c01b85bd104215bc2b9822d0e12071c014826d101613143f98131034909b603c807b036a1d1413684ab099e0692014c07900f606d43a287cd01c220842b9834d0ade16f411687090b8a17fc1a8824504ee02d43fd810714e200a42c7880b0f52089c56741318972205a096c56b1039044e05a858e80df0c843ec4029888a12841aa401f8506208401b812d002e01e4014801f005604c408984ed050620a4279807b036a049c07e85bd07da1f44401873300de1da41a08280850704b400b80790052007c0158131022613cc276807b036a049c07e803705061f043e287c705b21efa141c12d002e01e4014801f005604c408984f307da13b403d81b5024e03f401b82830ec20e343b1875f05b30fac22b4283825a005c03c8029003e00ac098811309e60fb403784ed00f606d409380fd006e16f41a082d905061c8c3f582810fdd0b662de87fb0eaa1aa41cb8d36850709241a0812d002e01e4014801f005604c408984f307da) (ReplayFast.packedGroup 6 0x445f680151bd202fc5fa81cf08ee015c1938e510c362fdc152802c817f03c45fc80ad17fe03dc6058553017e00445f681cf08ee0c9c06e81a10012394205fc0ad17fe00445f680dd053a2fdc05f801481ef03c45fc801117da073c0568bff08ee0c9c06e82a303423944016c02d00ea0e42078c01117da073c0568bff08ee0c9c06e80c917e203c460580f70337057437040f7805a01d422a40f1819200445f681cf015a2ffc23b83270aa6002e318800b0705038e2818c04815b00445f68327005e006469d819708e615240788c03015a2e8419b80d717e2372c0e0822502a610345fa40ad815a2fe40178d3b08a611cc0cb801117da03740cd847f180e073c0a08d3d02c203242a4801117da0c9c54385a517ea0ff42ae80f718162fbc21980e28337195c60240f1805e34ec0088bed01e2301c23f8c050dbe00c40af8bf081eb301c23f80f387b63012078c0cb005e065c2a48d3b08a611cc0088bed064e037454381cf084a3944039800917de2fd407b83fc815b00445f680dd005e02b414f82a1053a2fd45fd8bf71a76065c23985490dce02fe6db86f6815b009c1dc80c71806023e17a8ba080230c9c06e802f01e22fbc0398011011e02b460582a3055e0aa41568bf917f62fdc5fa80c90662016405f80f317fe079c6038dad1802066c2158d9281e700440568c0b055a2fd41548bf7040200440568c0b055a2fd402c80f117de0a8c5fc80c9011e01cc193802f1cc20d5c70e40bf802202b460582ad17ea0aa45fb82a317f203241578bfb01e22fbc07a80f3150e15242ac81c917fd02b600880bf17f20a7414f8bf717ea06fc32a80ad0a921bda056c1bf0caa004405f8bf9053e2fd414e8bf7015a0a545ff41bf81e22fbc00880bf17f20a845fd829d17ee0cc414f8bf503d20c9c0178e2b04aa15cc14d40bf817e2ffc0df8bf5002200bc1128196817f06fc5fa80bf174201540788bef00220aac5fd80c9011e01cc19384310c32184c1b480c9052d02fe0788bef002206fc5fa82ab17f60a945fb833117f62fc41b680c9017e08c45f941bf8192023c00880f117de01cc193802f037e301c21981cb17420f9c5ff8571019215e45fb82a713a62fea1f3c0c90aa627145f984e10a5e300a0e5c08f01e22fbc039832703962ffc2a983e28397072c2b483119812121410cc3df1809072e01781451a7506fe01781bf086211745ff41bf80b20324047801101e22fbc03983270c32369c0df8bfb011e03c45f78073005e117418841bf854e08045fb408f81e206fc5f740118022299c600401180222fec047814906c5023e10c8bff07ce302c2168027004202e405d808f17ea03c45f78327005e02942a481cb08cb142c603421987ce302c0478bf50aa608621f3c027004202e40088bfb01ea03cc0178a8711f615242ac8bff1812086460083f9087e0f1c6014219804e008405c80bb011e2fd40788bef064e10a40df807307c5072e03981cb07c5004600881a101e22fbc0478bf501ea03cc0168a87043215242ac8bff072207260e48327005e15e41abc429053736b460042198b1e00420f3c48b01490686010802703cd0046010802703ce302c0788bef0392023c5fa805900e60c9c10c829b0c3238746d38e1b034211cc2038bff0aa60e0c0088156834303c45f78073064e07240478bf500b20a6c30c8da7005e06842a980a517fd06860478bf5005a068437b8bf686232ffc2a989d2853703cc0788433086210b46038bff1802121c1f342199816152414d85d901e22fbc0478bf5064e00b40d0821917ed0a6e07a80f3150e1f0a10cc1c900b201cc19886f7132239842c48e1c811f0d5c1138021004e023c0f3c0bb0171023e1888bff00b603c45f7835706162fec0e48073064e0a6c60581e71806108c30c808f04320dac5f84219805a086422ac5fd17ed079e1ab830b17f60c445ff8143029200840138bf101720dac06c80d703ce2e840b68875075e21ba14dc05b039201cc1938021004e00b42188619011e184c2708c03017203645f88bf911f20dac12f821905350c461ab80f301ea2a1c18885bb029200bc2ab80a486af03d4079802d150e06cc1ab8bff07fb155c2af85ba872306845fb43578042009c05c83931742138406b8c02837f06fc5f843378042009c06b80b8864f0a1c0108027005a02e40d08bf705120b5c5fc430797e2070409c42f587ba30220dbc0d700ba302400f80b9036e0b0c5fc41b7981206dc1598594836f017406b801f017206dc602852117e217ec0188bff055a0aa45fa8bf70a12153c37b8473090627745f641b780620f2c5ff40318062302209fcd7d17dd00c6018838717fa137c0188391005e2fc402e8a87027e301417a8bed08ca122c0a881b70dba0dac1838bfa85eb00c409f80d7003a372c09b8180827f11fc281403180ba065c69d847f180a00c45fa8c09003e0f6460180d7066d00c660482f5027e300c5f8801f00620a1c14580c717f100c60cb85491a7611cc2458bed038208745fd80cb0af2038c5fb803117dd0bd65f88d3b09162fb40e08473032e1524055840c843b277435f413f97e234ec2458bed038211cc0cb854900ba035c10e8c0b1812007c05c813f055218f45fb82b99b4e1bda10ecbf117da070410e40cb81962fc2064c0c917e10a6e0cf8bf6852f0a3c15c425997fa34d45ff424d8862))) (q (q (ReplayFast.packedGroup 6 0x545f84083849a302c02f8bed01022ffc004845917fa020c0108c02810700241e98ba080bf02045ff80091742004402f83110299017e0408bff00122e84008805f06220542040c011011a02a4040808308e6053402f8150811b13846018009174202341e68c0508ae2fc2046c05717ea023401c828b00122e8406480110102020c239814d02a61552041c08f085210bc6008083180d023e01c805717ea0a2c064800b801602362a78c0881071384601800917420f0c33a84dd0885020601c805717ea0024046405780ae016e02d8c0280af02041528bf7055a302c01c80c900122e84604805717e609442b98c011a620f5c5fe4057981207bc0048ba1010202d4030801107ae2ff40298033070e015a040c061013e02e2036c00907262e8202dc009011d00e601c8bf880b3100c5f84039981200245d0801f007203745fa40398072007c2a6854f18162ffc1518ae2807300e40048ba100c6015a01cc0391816007c004805900b62fd42b18e6701722fdc05182a100ea1bdc5fd8e6100122e841eb83df17fa301422c824d03a2301a02dc0091742015c0048ba1053e007c1dc81f880b300245d080570012093c5d04039803e00245d0808303f100c63548bfa801300245fc823317ea302400f805d01aa2fc40088e67018e2fdc1508bfb06d601b409f40099812007c5f8805d0192002460180d700b602e41438081181600e411883f117ea054c02c854d06de058c0188297180e19bc30984331cc218bc30c403998120204605801f00ba002460180d701720a1c06482b317e22fcc0508bf500720aac112837117ee09f41b7816300ea098412887571b36161c48240a198120a1c0648bf10a9a07940ab841f1cc209843378bf7077e0a9c5fd40819812007c02e80091806035c05c82b3055a08e45f88c09003e01740048c0301ae02e41578bfb03860db41568bf505522fdc0f4801107e2054c1f4405b8012300c06b80c91812007c5f8805d00222ffc040805b0142302c05c82ad05520abc5fa8bf717f61bdc1b681c30cb2092c2f481de8143016c5ff8009180630245f8828f0782022c0a981b7180e07140cd85e702f9016e0048c0317fe0204604850d00b6054c04583c08103035c604801f00ba153c2a58bf50102302a02dcbff01422fb40048c0301ae302400f805d018a016c03a826717ee02e401c82a90ac5031621781b7180d016e5f880c517f60a3402d80c908da19ac0cd40c580b6035c0648c09003e2fc402e856f0aea302c1478431033619ac17881c50a0e301a050c0c905662fc41b780a117f60dc4065823117e603141e58c0481972fec5f881c1026e30245fa83130a9e1e6c4e983ad043902865f881c10012300c06b80c90566302402e856f01962fd411c82910a9e14bc05083e28197017406b84b5181100266048bf100122fd41b780cb17da07040ae819501922fc40af81e10c9e184c28083bf05762fdc5fd825f03ee078a0afcbf10a2600c460340cb97e200245fa836f181200440af819f02961b6c1858bfb051a032c0ca419f981205e40cf4009981200440048bed078e2ffc3cf819f87b230120cdc0c908bd00266048009032b0f1c5ff400997e207041458059019200240ca8c051dce10842128242832b0f64604400980ee30045f881c10516064435a84730a9200220bec0c90af5058e5f881c5180e17ec0db81711809032e5f880cb086a00440a6848509163014603852902e21094396872b1b89057e5f880110a2614542c58c06828307145f840f78daa03ca06ec0bf1539030e5fb8bf901ee2fec1b6816d0db6032402a806500220dc414980c310d60cc45f781950346076c327861301b903c65fc836f02da1b6c064801100fa05045fd830b061a0c140788bec8283089c5fc814104ce0884111836f02da1b6c02a806506a20a341b8819f10ea097c0be805f1bcd0506110822306de05b407b8bfb051a067c12f88f90cde0c74194856b181103de1b7816d0db60324032801106160c341828bed02fa37c430980dd04ae03c62ff86170c3a376c12581f101c712641ad40dd86de032428040c380be05f205fcc0901b207e2056cbed039a058a055c3cd07aa0962046c08d1741028e5d080c317e1015e1e78bfe80432e8405180a90156015c04f802101070a8c041409f803e302202bc061053100865f88ba117f2005431c8506802b0ab41d88bf48023009c010802f00222fb40568bff002a10c421784290846302c6038c0118060fe42838bf10a4210f460282ad0546057c5fa8bf9036e0ec45d04015817e00540718bf5015a2ffc0088bed064e027c0788c0b0aa61c3c5fd82a717ee138437b8c030cba1a841c0837d00ad027e00a80e317ea02b45ff801117da037404f80c917f20a8c14e814118162fdc31e8553057103c600a801117da0c9c06e82af05522fec5fb81cd0b2d0056239801508c9038e00a8c07017e0a945fb8075064e0a7c5fc80c900222fb41558bfb039a03745f88f57033502fe05f80ad09c22ffa05fc015180e06840568bff00222fb4010802718062fc405c81c101ae2e840ad80bf08e611d407140bf815a2ffc0088bed064e037437080770786015e6008d3117f9005605f8bf5002a0aac0088bed039e02b45ff8477064e03740d08e51005b01d43328bf6802b02fc5fa801501922fe414f81a0802b2fec0568bff01ba) (ReplayFast.packedGroup 6 0x28c29084410fe6112c38b80ab0cf2372c0c586b08157028c4b980a90a42147c45180eb1286063c57585f28153028c28f809f130212ac25f84b312da214c4b18d57014f25cc4518943031e2992051c78d0f1e033a050c3a1152d027e6a985eb0a420452047c4ab0c8102361a780890cce09ca041c5810f31020624a80e915fd01ce16e833f05f101b626685ea80cf0fac362857680c70d4c341405f8c4a083c2a240398bae089c6b48acf028e16e42d985b7092a2c641d980b916420a840348039046d016e4c4899880b313e43694057895e190202ac2e7060100f62a185b7060100ee1d189c88073013c0228182806b00bc00e812a806328e427d8a42805b16ac2dc8316804317040dc401580c2015a008c44b0e690036262866280170d3c2c082748013034c04a40078b6e16a418a4003841222aa000c00117ea002c5f6800917422fc40ad801501760044001822f17e600ec03386171bb635f43718306800700245d08bf900061a1a000c001002a02c4148805a800700041468bfb05122fdc1478c0b05162fd4053800b17da005405d80af00122e840088a870aba0774182830d15c2058423985ff0d1a185a000c001001200c400a80db000e30045f8802117fe002c5f68ba1006a2fd400186171bb636a40c886b508e6152433d83b6800f002c5f68009085a10ac006400397e200d45fa800b17da00245d0815b002a00b4000802117fe02ec033800700062ff469a850f0a9211cc2d28d3d076d00d60048ba1005a00040108bff006a2fcc0f786ef1812302c1268218806b002c5f680091742056c0188bf9005a005405d80b31d82187c309803517ee279415a8bfa806b187c309803117f200b4000802117fe005405d81dd18160a5c1df836515fa2fea018c0010152002c5f68015017600245d080d9180600c414c402d800202a40058bed002a02ec0048ba1053202a40058bed002a02ec0048ba1005a2fcc0188c0301b22fc40ad806d1be2030c3718613002a00c460180d917f22fc40108bff077e0b245fd403180422ffc0048ba1084a109c6038c0b0aba03da016c22f17e200245d080f1018500860058bed0012108c218842f180600366058021180d00060058bed00122e840b08031000200345fa802d002a02ec0048ba100aa365c01a803d007601645fe40318016224a006c00b17da005405d800917422fc40e08ec88003005405d8009174201540058bed17f607340008e1d1cc237a417886490c2e00c40038bfd00722fd41f1821700be152400683c90dce2ffc2398410807300c40058bed17f607340048ba100aa005405d800105e2185c0038bfd007200d401d805997e607bc00a80b1015e00245d0801100660e1c343403980162fb45fd81cd00122e8402a8015017600046fc400780122e8401e8038800300c45fd800b17da00245d08001000e00e430b8ddb02c20f1201cc015017600245d0801100b2019a018c00b17da2fec0e68015017602c40048ba1002200e45fa803100ea01dc0038bf7180207dc0318bfd016e2fcc5f8815b00db04e46d98ec080c700540048ba100c62fe406c83d31805018e018807317de001c0058bed00122e840088bf106da26fc77a405f80162fb40e6801500122e840088c0301b22fc45fc831b06da038a018c00b17da07340048ba1006218145fc405783de181a018c031002900e60058215062500c600480bf1741002e00a800b01b2300c018800917420f6c602848503d5002e018800b17fe12146028bf900722fd414580091742005405d805717e202ac125816f0a92169202bc03100162ffc2458c07090a30145fc800917422fc40b781c50a2205f2005c00917422fe401c8bf5006211cc0058c0709060c3a005c28b085e050400a80bb001500e601c806d17fd00e6008803902960c2401885db150e12240854039806200240368bff090a061a018c00917421a1c00a80091742143c018866d01b500c6008814d02a6054400a80bb016200245d08a8701b215445fc8d3b03260a44146853b0bb200c45fa4015802a017c601808117fe002431d8ba0802b005402f8c0301022ffc0048ba100722fb40e780f48073017c601808117fe00245d0848501e5005602f8c0300122e84310808117fe0e1c00a8bf700fa017c601808117fe018c01c81970dca02e469d8bfb0552033200ac0150072015c5fa80c90bf1017e00a808117fe018c01c805717ea0a2c0048ba10192017c604801f01720aa45fb80830af21524127408380be02045ff80631812007c05c82af0105017e0408bff00be15240c9808d011e0504603408f8916224a02fc05f1802302c0408bff00c6023404186e517ee15cc02b8bf5002a00e41458252811b017c6008077011a00e402b8bf50516032402f8c0100ee00245d08055002a02045ff85491a6a064c0558bfd180a00f42428d9717da056c5f8408d802a00e402b8bf5051603241f1408397f6070c5f8405f81022ffc35a85491816017c5fd808117fe064400a80390192015c5fa828b08e61c3c2038bec80bf02045ff838f002a018c0048ba10072015c5fa80c90dca2fdc69d86b50a9234c43818bfd07aa3014242877117da073c603401588d600e402b8bf5051603240048ba100be00540568bfb01022ffc031809f0275005602f8bed01022ffc031803900122e841268c0b0106301c2158c011bda)) (q (ReplayFast.packedGroup 6 0x8bc035859a835f007c0cfc3bb0742071429f85390215062e2628010825314dc0cf40bf802a007c05f839d074a077c57382230cbe01ac47d8592817f051c2ed8015003e151c29f85b715ce0c5c111822f00d623ec2cc406b887e02e200ac5df004a007c2ec8a97115614d4029801500d602fc26c8abf035e0eec55982290462062c09441af80d602a205fc0530a6a176400f80bf07762acc0ef822902f700cc0e7810b1b7e05ea05fc0530a6a176400f801b0752135456283870f9208c40c582fb035e060a035c24f002b177c1098a971156014c29a801f002a01ac05f83bb08960fe40f5838916322c8c6e58048802b084c54b88ab00a6007c1d0839d03be01ac26d83fb002a0e240c58b1907e1005629a85d9003e0052127ca970a6a0e74517424d882a17ca05fc5d907520e2c26d83b31c31005636c8b05002a02fc18c424b90ea0c8c4a8421d868e0d2410e421f8afa0fac10f424394f210ec5304239869a041c05d421d843a228211bc32115450896190896a843b196c44b421986d6146210bc359003e02e46b680d70cc1085653784428427007c0ee41d1803e07443ba80b88253073c0f541178252045a0d5c4ef089a073c08583a308e102fe2da8489167502f605f846e80d7089c5738acf00d606ac2c6835e80d70b5405e801f042601ac1ac80b882b70d240ad4213844e176400f83150356163405c81f700d602f2100c609165502362c0808c822f045c01941fb85d62a920b7c4c102dd029e21d80a680bb01741bc41f9847a08e402385f481a3049c594407581a2026a002c00500e90036002800c817f001405f410b800a042a0bfc00502fd032e00280ca83ef00141f24055800a015202fc00500bd00e6002803883e3001420941ef800a0cea0f5c005164107a6002862482b300140ac41e7800a084a0f2c00505cd0786002845a83bf001458641dd800a29f20edc0050d0104ee002813a83a3001416240b9800a02e2019c0050065073e0028cde839b0e6c6b941cb976e05b463241c982c205745dc4093888a02ea030c20f103500163d5800480bb3a7c1ba400f81260a12002c00500c201743ca400592922c4c12e876d001e17ac6ae84d3000903ce0798be513be33e20e3c1210d2903ce46a80f317b907161d084ef1309070e1a6812c83830a144ea41bf945206dc19089fc836f259c0db8970825b1e0c083812c835306a438041bd99f6341c1e38d0c835f051c0d74077831e2aaa03ac5db092a159c2d885b9037901c603a807100ee309a0decadd037901464f080510a8906e6190897683530dac1a883690352291a0dbc4fd12d10136275843b0b36106c068804c835716b42db8560809b106c026841883471cd42da84e68343172c27c8600801b112c00684c501c6042c1c3846881a7082416585470b36034c1424133805e0074099419f832e159a0cdc10704d905fe05a8b0d02fd065649688a7020e261a0c8ca83113506366a3805082ff176c6d2833a82fb02d41af416f88961a9a082c16f020a040c080896482df21f441e810710a9058e444897a82bf1a2c36785bf073210dc25686ab0a3a06ac12d415b83ae0b7a0abc1a502a31e240a888a5064a227a0a8c78906460c7c462414b93ee16144fc41418d3204fe24089a8826f0dfc35b8072825b1adc17c41258b5a16cc2dc81fa823f112427e84788217044408f803281ef127c13c40f58b9a2a12079c3c7025903c612f83b481d713bc57740e3898a1c9a06ec5d70319036e225871681a7034c3c340d9838e279a06ac5bd14a9033621886c6818f05fc52d40c395ca26e205fc04f1abd029e275852a814716a42db85af15c100fe01f89790186029c4c080bf0bc2033401f89790a32029c4c085c5018e254c3668d190146180205fc0a7130200fc4bc80bf12da129c27d80d4817f00fc4bc80bf018603560538981019a00fc4bc86ed0d39033e4928056819b031c4a9803f12f2075c45180a70049032e1d083bb0a7e16d429c86f5024a29a2064c2d306f1031e49e8135130225cc01f89790cd2160c38d870d056213e425c8517086a3cb2062c18f0e0d030e27c8972817f00fc4bc84b9097626046ae8852817716fc33940b7831e2b62056c35314a5028e1a98942813f13a4293403f815a260404f849b007d027e05689810146027c29240ad815a1b2c42940ad815a029c4c040ad8bbe12fc01fc025007d029e09a893c807f029c01f40a988722a5a053c8a30146029c4a9809f12860d4c054896312e6063c555896d09821492054c9730732029c4a9894306a6228c20088c3064a2a2c0c789c71b7e214c5558635033a25b4204840b099202b4220862b190d028e05384e909da13ac4b188c312b225cc25983991516271c3f282770de2359c05140a7814e13a427684eb12c625644b984b30732111c45d87050d361f9416780a8814f02c4053403f807e2562058c5df004902ae27482c0815302a434e86eb033a02c44ac84eb087610641cb80aa81630e64055c9c712e502a63c6878f0b361654220856b017216344be403f9a46228c01f8943031e25ca04fc09f12e5028e001897c813f1e3c051878d0162194c21d89590156258c1cc80a9013e260427a89c70d5e346473981c68163028c21d89590156258c21a809f11ce0e644c085bd098e009445140ad92e6228c4a18dbf031e3052055c50b0152) (ReplayFast.packedGroup 6 0x15fc2be88ee84470a7c0d941d3837608b40e9857f108108761a4833d114d085e1a48347112108562bf87988093139c07780490f7106ee0dd88a882d3032c0b441298a6a04a208fc5cd023d076e0ed81b78a6e06da067c4af019d07c62ed81f080cf15f40334127824e2c42065c0ef0195017e1f6805e84270d2c476420783aa26720ddc8af03b220e2093c4b30972244a068c12701a21bd410581ba840b049c0688af4840722a41a788ec83c3260c1a188a8837706ec0f04201897e12ac43741f980420352075c12116520bca01dc5b901d60b9408b803b03c907ae10482c7048102de22484fd016d073e0e784af097a21720c2c18701d206120f3c8b5113907461aa823e839f218c25b89ac806300c427c8a3c838316f40d78a5915ca087c24041af933e0c8449d41a585aa090411f880d05560dca091c1e705fa0c0c09181e4832b06541a3833d11d506564c1834111d903c619680f111ba237a0c8ca7b11b50086076802082f70ef410382cb01c905a621d83a11e2e125c13d854682bf0514094402182be15ac01080071275057e2b58021000e35bc190899e8043000c01040a98fbe22dc5e783d117ad0086010815f02d20eec003835d015105a60af82d50b3611040e8415f8bc2008454b83a7077622ac00f816902be05ec0038aa082f722ac105801f00420eec54d810b000e177c012815f004214d405e8a9702f60d7439f802307de17cc2308dbf034905ee44d8321115105a610281e5022e0bfa0afc021000e14d405e82d50b362c8c05983630429045609780008043000c4558021022a001c2ef820b14110456455820b0229053619087e4826f0644454412d93320c8449a41158bbe00940108007115607fc54b8397096604540968583026d04b62ca822f025904562ef802506ba22ac0ff8a97072e14d42de85d7071217cc2b28169082a164c2c18114825b143c2b140218ca2001c455812d0416177c01289ab130e24cc47888ad1362063c2bf8020825b194454b86690b0622ac10584b303fe0e5c2ef8025000e04da08ac115025904de09685bd022904b64c8803f026e22c208ac12d0afe0452096c14d11d5045608a812d029b236c448813785ba070a096c34104921c142d087bc822b24b4475819506961aaa06cc5350f920e1c55940bd874214fa035c44f009b08341018032802b073c00a40498a6e14e408b401582160bca003c007002a012408a84e9009a007c54d81cf1ade0eec035404d80320e9c0268136809300540038441077635bc5a5801f1536073c035804905e6372c00f81c0809310ec1fc801f021623cc05488fb0b2a012435840a996561ac204cc5410b5e1ac2035c01f0a6a08040f5404d8776007c29f85b50b5e16a405e40078bbe00940698015000e2a042c985df004a01342c740078bc200542ef8025009a090c6b7817b02be083404e80a90b2a01ac47d858f0446001c6a3818d0626053411f8179072e17142c1888501b20264384827081b30adc2de81af045a1f9448588b9020e15ac44b4099856e177c2de8525013204b40d28709117a22fc27e80d8800f001c29f406b8882007c03581471b9607063be80b882bf00542ef8025009a090c2a38abd008e02a42ca8b43047504b60ce81af045a1f9448582f7025a0cca054c2c305ae007c05c404d952e02a41ce804c80d7176c21d838b02be148434281971a6a1a4a026c8ab00d6166c13d853502d218a4026406b8a6a01ac00f8441017106be0ce822d06fe242a096c5a3088e111409688ca80d717642c6822b0ac10056035801502f72a6c00f82e3041634dc2a083010a6e045c29e415f871604a424a853f070e05a200ac15f002a084c2b582370ad6092a0afc01f02be0eec5a581df0bbe009454d817a82bf005403581570bbe00940af801f05c605620b4c53f0bde15020afc56b02d20c8410e896112ae22844bb815f0afa00fa0b4c8c113ee254450789ed069a057c2be8a1482af0b540648b22826f007c2a380bf8a820e9c0f4406b802a06bc54d8633049e00bc05285df004a02fc09b8217157e05a424880e90382082c035813d02ad01ae00f877d00d60e120e0ca9b0c66093c0748491005e029400f854703f2088c1858e9500d60e1409e823304fa0a0a0b4c5df004a02fc00a81370382085c114820b025e09440b483f1046a10fc129c76f0b3109462b58851064221d2127c01f037d08a62a08b490a8e02fc0fc8223002a0d7c10bc63305aa19a42cd843f1b96078e3be858e83830e8433f8734835f04dc00a801f153618cc0d78149037f00cc0f481b7873a14fa0d7c6331536007c09480051a6a14fa09bc0bf0bbe136c066c3a10a7e16bc2fb40bf8bbe007c05f81af09aa08a41ce83a5153600cc0a181810382093c11a859b04520e941ce801f153600cc0a181c1049e08c418982350bbe06bc0ef815901fa082405f84d5042e07fc00a8411072e2b14207850903c623ec06685df158a04da066ccfb1a0632bc6668cc5019a343a09bc5df036e22040df8321026e272a127c5df04520e940d7801f073a02fc26a8a9b0066050c0c2421785aa166c10b87ce838308a41d2839d003e2a6c01981430bbe02fc0d784d5002a15042d48b4903f606141198181035e03f42cd83510bbe2b1426a8417038209f4132856b1246245435d891a8453007c2a3853f0b522b540f481fb0446)))) (q (q (q (ReplayFast.packedGroup 6 0x21e40eb8581086e146a0d1c135004a054444384f90452068c2bf822a83471704125815b10ed05f64558227041a07c2035c1cd034601ac39a402f803200bc0a4817d03dd029e2e080a6849f1bfc554424b869a2aba124c33d067e255211ec2d5166619a211dc96f11060c7c50242379116285c18f897e82c7058c509422b911a00fa114c84711d20c7c484402d8992051c0cb802d0e49089611288e906822512112c34b067e23f2049c4451512024a111c4ad0b960ebc27d870a843313ec10c8682843f173427d8adb1055018e4bd895512de018c4a24211844e29fa0bfc2e9043d05f60bf835e8073089c2648acf02fa00e2016c35f0059026604c821083e707cc019422199aa154c654421f84422b9a108ca6b129d080604483eb185d07ee0178338839b11340e6415f8a6a057a058c07513d6094c04d40179156005a04cc32115e1006e2d481fb03d1005e0588d6f0132005c00d80ed00421714100401b81da12fc25c875b109d005e0768d6f0132079400b80db0312006c01082018422086a0c4c4ab097e0804190884c8133005c6b781e501da00840c4809903cf079c10f81e19a2a0c840f040998132005a10fc01b0c820846069814d829a22e411b89068313131410840db89d2062406d41cb803600840e5821a843b280c01f421b83ce190210bc5bd045a1bac49285e2803717242e382250035084e2ef89f4802f005c2a34183828e13240c140178a8216bc2db85a90c46005c02381f7048108460718147032e04a41cf85448257112c2628b0e81b71fcc06d844b098200d4134812a841f34d4392420b828e132409442038992051c0c041e581f6002a0f0c4b915e5072e4f98321049d072602d83af0719071e2548ab0838328740448918835f240c2bf8a10835713143264195943215fc4844191952a28da033c18f0892019a0bdc4cd1ac105d6549837a82df28b41d78a3480930ebc024416d8c12008a0acc22f0b2905060ba899c826f13442f5412587e208d4220859a823b338466b83cf179900ee51b803b13ad046e2a6854b194904660058b1e806f00dc1ee883717b5043e5e58cd907923352079c99706a6261a075c241044608f2070c74709461d7205cc4d70d92136a05bc0e1100e20b424e881481670de41ba82a10e86032405c40979a0a025c66340a9815202dc0598bbd0a962efa05bc0a902da0584631854f18c102ce2a687e0815307240e540a7868602da04bc5731a21023e105860b00b9015605480f2809334046788573197900ee12489188037171c2e48a008017002c3da804902b22964005c5df009200ec02a8025001600842de808f0036029c02f822b0dd6025c259869c812f1e8c0ac401b8092023c2ef80250016006a047c5df009200ec02a84c900160084053869b1412050457283eb0966341202ac049011e002c125803a8037083c02a869f06060bf400d811d0166025c15f408f8076074c00580210bbe04b4504813f0b9212840f2403d8476084c497400b807601240758049007600f409285df0b7a023c0c5816f072e04dc09f8ae503820fac001800b0ea6087a047c0490076133c0d58255045200f40928021025a1724047403d9aae05ea01dc1190092177c08d803b145606440248119023601540878021032a190401e85c7043626ea0cac57f0ea6056201ec0cf0c820e5c2cf80bb01fa082c01e41918092046408d8055021e00ec01088f1159a15fc1018640823700842ef811b156a094450481e104aa06542bf8190832b190406785c7072e2a5c0d7411b8232012401085df0316046c55a812d0b92129c320857f04aa064208dc3a109de0494078811b0de627bc6d641198bbe071c5158119038e00842de8195042e08a4122864104ee167c10889ad134a087419942118042071c08c8195042e08a432085c70422087410d89a6843b008432083990405085e01081c7023206541f68159009108460108641019e080e10d89ae832b177c55a8481141215f41cc80ce823301240f0810f821e04640ca41e184aa03c20e3c0490042071c2f685df156a12042be84b901a9071e02485df004a049602f81c7037624bc1a688a8821f08740f0405f842e080a01dc0ef024200ea02ac3ed041e015408e810f00be0e740924055841e0c0402a85b715a5015610783ed060201542db8210814f1324053425580060824072c2cb01ca29ca128c5df156a12bc504424f896612ac4ae41ab81de0e8439a8ad10355092e10581590a8e005c01580850751087e54d8b4b040f0eec00a420583ee3c5a0acc159041616dc2a041e58c2a245a0bdc4ed0236133c36b4049883a01240f2817b096621720bdc1e510b2012424d85bd040a004442d817b10720d24550821b10ca087c430420583ca2c0c02441e5897e01220bdc49b040a2a8201dc03b05fd04960f282fc816702cc168812504fd012620e80b1009205ec0e980210b7a2a8410d82070496085c11586ea840f16f41018995133e1e9437586a483a710ec0428f1715020b5c05c41bb86920d1444d4049816200842ef85bd02f62a8410d81d30496085c37581bb040e082c02484db192d081e10b8229049d074e4768203133e15fc55641bb8376074c103885884971a94125424f8c820c942e3886482f72a8410d817a84970c94432423b868a0d1c46d42378afa23fa119c8430646237a115c22d0453) (ReplayFast.packedGroup 6 0x297a042c001125e26644cb899f07fe0ebc35786b9023e266a03fc93509fa24da03ec4ed016601ac0154015821e005466883cf178d01ee2f285eb0b52174c05e84d680f317942d4873a80df2034156815880d71ab42f24069800203aa032cb170be501662c081b080a300044e0404b81be0232024c2d51e2e01aa01dc8b3020e26ca01cc4fb0fc603d2019c001025a26d2017c24f0dfe2292016c0d3000f0b1c10480068047008c0e789b3096226f2015c0ed00022532014c0010015008e0e78868802b0f741e38bc48003000403f80b50052008c1af808f000202d4014807f004600541af402981da00bc00a80330052000401c80b5005600b2014c001016a00a41138b40805300046ae81470076000403e8a7301e2007c01581970096084c0378029042e0e5c29f85b50091012e000882d10661fa441a801f016a163c012874f0b0a075c64c40498a0e1a1201dc02b032e038a019c063002a00bc019804900021acc03e8a73010a038405a858f004a072c01d40498d6200ca01dc02b014a007c03f807d106a20cc0248814806700540318001026a00cc05a858f016e007c03f807900fa01ec26a8025012e323c618874b034e325a019c00101de000403e813514e6038400f802503ce1f543c988150e9e029c4124015805e000400f80150bb2089c01987430ca204c43e483ab01ba13241018ae7159e11ec07e82db06a203ec16a8a970b3601940ff8397086a0f8435186770d120be401f8773066a1d42019c015044e354c2ec8001003e2adc2c180dd028e2b9c5678d2105b60d4409580fb152e00940ff839715be126c6c28793100e070c3a7402f81da00bc0008135018d00be00a8001015e089c16a8afa802b1f5c000c0ed0001003e5168a3109fa00da004c8c902de00ec0e08c24800f003c00b4001800204d401280d2800b09244e889448003001c00a80090992077400085df007207ec012817f0416001200ac00903ba001c00085df00c6009454d8205002e0834103814d0395001e00085df004a00040ee80150bbe001c2de8009056e054401782d9002e16040ff80d5011a0acc0c480e70b2a04940f1402f840a002200ac233064220fa006c0950032012c0ed4001802a039c54d8015001204d40ee802501b6090c00084c9041607ec002c00d028e1324028818300d200cc00283870a7d00462608010802b018c00a8009026a295c0ee8aa7040a00bc02c88e912de256c222849f0b02286a02ccaa714ae00bc0128059123a287c46685810732041c122827702e901665538a57005e289c52b8aa70b9a127c086402f804a02c40c989fb123228b40b78a35119228740e085cf0b0230741b58b2f0ec9004e1d7849f0b9e02ec04986fd021203fc2998531065e004c438847d0c6e13fc09c400185b208a40a8812f020a000200ac1dd001213a40bd8063169605a454d81930776005411d8229046e0b641d7802502a202c40448a990be50036274800c800302240008e6f00ea29dc120400980b2002403580f7013204ac10988e5000e00bc04e80d481ef01ac09a800900b2239400381e100c6064c3bf80f709aa33f406a83af037206ba07bc06b00120784003869d0dd6016447280990b7a067c486822c80d701ac06ec06306ed0276060814c80b300242e28059026a009404e80090972001c01780c1029a086a060ca9b0c6606fa04ec05900d703ec04e820d01b9016600484b9000e04d403180250b8a178c37486f11a320ddc15b80590c8212e4035821d0afe238a035c2b101ea03dc10c814a80b3002409a8059004a018c1bb82b7000e12e42e285e30dd616f40a6822c80b3067c26c806a8013016400480c101cf2a5c455805301bb089c06e81df01f20132060c135124e02744bd8a13149a0d2c2e089e306a6293a04ec0fb0cd202740db823c813b08342ed804d03be052447d831680130024031c5d900c62a5a004c059026a28fc52683af0a0a04d45148025124e064c0048163013a13545628cfa813b2a6c46989271696071404e8a25011230b2004c2d501f619a42cd8ccb041a03040048cbb04c630b2062c1070cfa031206cc4a50c89018e11380d880b304d402c88e912ea050c031849b12be12ec073885480c70094452895503ae1a5c367806314ae085401f4063804a22944aa81d70d2e1b3468c84f915362d2c1dd803303be018c0a4803f04222a344bf4143804a22944ba84f905aa19a42cd89450b0610d40c784e30d821b344b7851712be12ec095885480b304d46b78aa70346016424d80e7158a051c0be812903f6150429f804d08a2083a073ca9b16960eec019810b0286060202cc15b00b224842bf8a4a80b3289c27c81a11536009431981b703be00cc0a1821101ce07bc1a88191032a01642bf88d914a2075c2e586bc80b313e444c89291256075c0cd85cb0ada0162073c50509aa064c52081bd072a10d440c83511692039c18941a1953607145134037806e2c520adc0250b8208b4367815b141a2484468821f036a28ec510814702fa18cc0db8a4903de0d440fe8a4a82b7170411687090d9e2a6c01284f907ea021c21a815b0c6606dc0ef8033028608440e281bd03de0d4471c86030342167c597823911ad06f628284d5032606f20e2c1b7021607120adc9f102b6231a0d1c135154e1704114888709f200940a881a3093612ec1fd806b10ee)) (q (ReplayFast.packedGroup 6 0x1a440a0401799ae334c00f8030802b005c00a80f3071a088c0a04027804e003c16a813506b9009e0048a9b001e04d41d585e50b52150411a82c31aa606cc01480150b22047400f8031004d00a600782d5026a354c0e4402797920f3c66e400f8012166c00780d7164617942d385a9049a14fa007cd53047e003c120402389862b5a00fc11b0441007643f800782a6001a00dc01b006a065a00dc12f0896020200cc0010185004e00088f480230004434400f826a01ba004c0110002006c2d485410012003c1178159055a156c0e8400f8026132426781d3003616a42a0853f00320ea46b7800b09a6082451380ed154e223c1c383970936002400f823f003a158c2c8800e803b006c00984c909a6177200dcd6f0036074c00984cf09ee05b400981d3099e0e2c00d853f01da00641d485bb00020bb200dc0130b5e074c2db84cf0036188c29a84c90146004c00489b700a9006e56a853500a614e400480688027004c00f801d0a4a13a400481d30036151c29e81868037004c004804f030d00663fe85408027007c29284ed03a613a455e8009030a061c07689e08013007c0e98023001215042a385af0b6e16a402380ab0c45002611a859b088208240e9804100461b2c2ca869b004a0de401480090302189c000800b003215d445980010352268a004c045046a03b401186cb003e00a429284e914ae00941048379056e074c020869b1536066403885950b0608c40a989e1026606340138a970a7e065c296815f0036002c028888f0012289c45980c3027e00cc01587b7002500ae01f8067128900a611a859b0462008c0e9852302f226dc70380648047007c0e981250a82151c29b80470116027c1d4401f8a16074c00f859b0b2a110428f802302760192011c1d3035a0094069801f0b3627ac34d801900020de4005401f83a606b401280d30d360b540fb8075003d008601d893e803f00a400cc01f0ed61d3c41a87f50402209200bc35d00b60052007c705001d003629b854480070824001800101c9001e0088001000e003400c89bd011a2ae400b401980020c8c00bc0ed12710036006808f002e00340088156802f003400b80070022000403d80930cd20b54319859b087e372c57d81a50aba02840978023010a02e462a85d5175d005e279806b004900360038001001a005c0db80cb09e600640108997125e12c4015899909f617341ff8043033a057437d402b80560044016402180020034003802b002e00440db84f30032032c0ec831f126600843618935005b02e434c402186a624b200cc62d0245005e0038019001a000400b85bf0b8200844cb80d1125d00860038019002e17042df800d0056004400081d901da24cc0f6804b09f600b200cc001132a0c7c0768930802f00ac0038011000200640ec8171002e00f40008437004200e2021c2e107fd005e00680d1002d0066006802b000e0064021831f002e012e00081ed01a224d200bc0170055010e0158011000200f64cc81ed15ad00660068007095213ec28c86cd1a3203d4367819d0002245c00c899701a20086010803d01b223b2010c58304dd006625484fb0b9a1af418f8367105615f4076803e801b00ac00380110002003400c81ed0042076418f80ed037624c449a8ac309f610dc01c8583005a036413788da805b14245834021805600640f6800d000e00044ca88a9133207540e384a909f6173421b86cf0da200e4195832f0b060084497806111da160404183610b3a2ba45854021800222a40ea85c1020209bc0104019801a00ac0038001003226544cb88a90b7e040c0ea8079004322a402f805911d900660768007063e07640088001126604bc44d8103096202e4627400d8056005c016802a800f0034015800110d2001c0088863003212e40fc400d80020034010885b005b183405e4021800200342f5849b0022218c0f6885f09f6021c3668d1910ce00045468d5310c9006600080190056219c000857f0ca2210200cc0010022219c2be807b10b5001e00080ed000e2122006c0110002005c0158869011e21240068007869a0d2c41c80071081003626d886910ba218c256802d05aa166c010884110d21c7466780190b0209ac42d8c31004a10fc006401980ae033c2e38397152e219200bcad700230004008801710d206b42f5806d0bca174442f849b10ba16a42e18865075e006438584fd10c100661cb853e802f0044000801910b601f400b8209108207fc41c85bd0bbe012c01540198bbe0254015401180fe06b400080990f7601fc0d6802b019200446e58019018201fc0d68097013200ac06480430fe601f409e809d01260004053808902ee23d2008c09900fe06b40158097019201f40f5809b1a460044082812f02cd026e00088f50126026c0538089013a02943f9816502e610145d140a7800226a2052c001013a1fcc2608405174a0584606409d820a045204cc07f035a00ac04b80c900fa024c0008323097e02640f588db013a026c49880890042025c03f807d174e30c40b584c102290276691802102a902661f881e4812f01fc0d6808f0055025616a8f1681270004459832301da226a046c0011aa617942d482d5034a14fc045859a80ff35bc03f408582060404499407f80fa00ac2f5806d0bca174424d85c301da0004042831f113624ec4998935075e0af435786b900fe) (ReplayFast.packedGroup 4 0x1a006c00109e2119c2318057009e151400685a90a7214d4048810b022e006a027c05701d2119c000804f0a7e02440f4405788c6119c094853e80ab003c0124023802615fc0018022800b002417780050b82018c02c805514820fda01cc0010071011e4e68046806f0b740134005800a194402b4013800200da005c00b002501660058b1c8043002c010405180160142002c00b0009015e0058224805f002c0174055801627a2029c00b154d012e0058a26808f002c3c940458016276a021c00b1425010600589f0807f002c44c403d8016255201dc00b128900e6005893e806f002c4e140358016268a018c00b123100b600589268057002c4844029801623f2013c00b1325008e00588e8803f002c4524007800e002e000800a803b13143074019801e03b40194017828a12340f940158012055a005c05d001500460078d6f0029001e0038010802b03b400c400f801e00243648508801f00242f5800f0996008a007c00f05aa04d41ae81351aa6064c0138a9b001e0b0c0d982d50012005c09b85e50b52150429f8235072e005200bc1351aa6064c0138a9b001e0b0c0d985eb05ae0b5400484d71696372c00e8591002e053c1408831015200c200ec00f1aa60b5c00485eb09ae2d2c6e58193003a00da00ac015086a164400b80f300b6))) (q (q (ReplayFast.packedGroup 3 0x91c166800b004201ca005c1190006006c1a280ed14ae07fc006800a8037000401a4017867a02b2009c0030022005c0098028802f015400b8009002600c40168127018a00fa00bc0ed004500560008026802715fc009400d9156004c0fe8050800f00340f680150356001a00ac1ed002a13140034015874e00343f981ed000e006c2eb8507001a1fcc1dd8663002a17c422580010926123c0488016803700343f984e515d900564558541032e141c531400d83da001c006801d073e07b408881210316006c000804d002a011a00dc01b009e13140948540809f07b4003401b8036000404880e9017d006e00681ed003a) (ReplayFast.packedGroup 2 0x462009cd6f0002001c019835300ee005c2e08055003d0036021843707e5002e0668001801619a400a8009001a1944012802f003607fc52b80130002044c11e8049006e07d401082f88003000400586690b1a1ec200dc00d0071005607d800a801b023c005c0ed0072000401280ed14ae006c1a28013002a)) (q (ReplayFast.packedGroup 1 0x66b78005007a17040158001000e0064029858100120032002c01100020014066804a800b35bc0298001000e004c022803b0b9a13f42e08e39000a) (ReplayFast.packedGroup 0 0x3c00180ed1ade0014000800b0081))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26753 : (runProg 6 (evenMask 217) (s26753,get4 s26753 0) p26753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h80 h84 h93 h94 h100 h103 h109 h114 h117 h120 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u120 (R u114 (R u84 Z2705 84) 114) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4571,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5620,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z247,Z4869,Z247,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),Z6020,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2221,Z7339,Z2221,Z2221⟩,Z3583⟩,⟨⟨Z452,Z5238,Z452,Z452⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6328 u80 80),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2423,(R Z7832 u116 116),Z2423,Z2423⟩,Z3878⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5413 u117 117),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),Z6644,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2792 62),(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4636 u109 109) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),(R Z5730 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R Z6942 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372⟩,⟨⟨(R u7 Z305 7),Z4947,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z6096 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,Z7571,Z2245,Z2245⟩,Z3651⟩,⟨⟨Z482,(R Z5290 u109 109),Z482,Z482⟩,⟨(R u28 Z1407 28),Z6404,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2485,Z4000⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5439 u27 27) u117 117),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u114 Z1755 114),Z6713,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u57 Z2945 57),(R Z4330 u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4769 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5809,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u120 Z2076 120),Z7062,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3445⟩,⟨⟨(R u7 Z337 7),Z4986,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z6184,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2269,Z7674,Z2269,Z2269⟩,Z3735⟩,⟨⟨(R Z519 u27 27),(R Z5327 u93 93),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u62 Z1509 62),Z6476,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R Z4068 u93 93)⟩,⟨⟨(R u7 Z710 7),(R Z5501 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1821 36),Z6822,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4805 u27 27) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5942,Z1077,Z1077⟩,⟨Z2173,(R Z7189 u80 80),Z2173,Z2173⟩,Z3521⟩,⟨⟨(R u1 Z392 1),Z5197,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z6260,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7796 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3825⟩,⟨⟨(R u28 Z554 28),Z5377,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6580,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R Z2661 u116 116),(R Z4224 u109 109)⟩,⟨⟨Z783,(R (R (R Z5562 u93 93) u109 109) u117 117),Z783,Z783⟩,⟨(R u36 Z1841 36),Z6874,(R u36 Z1841 36),(R u36 Z1841 36)⟩,(R u28 Z3091 28),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4590 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z5627 u109 109),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1934,(R Z6899 u116 116),Z1934,Z1934⟩,Z3320⟩,⟨⟨Z267,Z4887,Z267,Z267⟩,⟨(R u7 Z1132 7),Z6036,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,Z7384,Z2230,Z2230⟩,Z3591⟩,⟨⟨Z460,Z5245,Z460,Z460⟩,⟨Z1381,(R Z6340 u80 80),Z1381,Z1381⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7844 u116 116),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3882⟩,⟨⟨Z599,(R (R Z5422 u27 27) u93 93),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6660,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2839 63),Z4295⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4660 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z5753 u109 109),Z958,Z958⟩,⟨(R u7 Z1990 7),Z6978,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3384⟩,⟨⟨(R u7 Z315 7),(R Z4953 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z6112 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,(R Z7603 u116 116),Z2249,Z2249⟩,Z3675⟩,⟨⟨Z486,Z5305,Z486,Z486⟩,⟨(R u28 (R (R Z1419 u20 20) u27 27) 28),Z6424,(R u28 (R (R Z1419 u20 20) u27 27) 28),(R u28 (R (R Z1419 u20 20) u27 27) 28)⟩,(R (R Z2505 u80 80) u128 128),(R Z4020 u109 109)⟩,⟨⟨Z657,(R Z5462 u27 27),Z657,Z657⟩,⟨(R Z1760 u100 100),Z6731,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2955 121),(R (R Z4340 u27 27) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4784 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5830 u109 109),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z7071 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3469⟩,⟨⟨(R u7 Z342 7),Z5019,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z6208,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2275,Z7701,Z2275,Z2275⟩,Z3754⟩,⟨⟨Z535,Z5342,Z535,Z535⟩,⟨(R u62 Z1516 62),Z6492,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2613,Z4104⟩,⟨⟨(R u7 Z719 7),(R (R Z5513 u93 93) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1825 36),Z6853,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z3021 57),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4811 u27 27),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,Z5964,Z1088,Z1088⟩,⟨(R Z2183 u122 122),Z7267,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3534⟩,⟨⟨(R u65 Z415 65),Z5206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z6276,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z7809,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3858⟩,⟨⟨(R u28 Z558 28),Z5383,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1611 28),(R Z6596 u116 116),(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2665,(R Z4240 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5582 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z6879 u116 116),Z1876,Z1876⟩,(R (R (R Z3121 u92 92) u116 116) u122 122),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4603,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z909 114),(R Z5634 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1954,Z6923,Z1954,Z1954⟩,Z3324⟩,⟨⟨Z288,(R Z4922 u27 27),Z288,Z288⟩,⟨(R u7 Z1141 7),Z6052,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,(R Z7440 u80 80),Z2237,Z2237⟩,Z3609⟩,⟨⟨Z470,Z5266,Z470,Z470⟩,⟨Z1387,Z6352,Z1387,Z1387⟩,⟨Z2461,(R Z7851 u116 116),Z2461,Z2461⟩,(R Z3914 u27 27)⟩,⟨⟨Z615,(R (R (R Z5427 u27 27) u93 93) u117 117),Z615,Z615⟩,⟨(R u65 Z1700 65),Z6680,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u120 Z2914 120),Z4306⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4703,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5766 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R Z7032 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3412⟩,⟨⟨(R u71 Z319 71),(R (R Z4962 u27 27) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1177,Z6136,Z1177,Z1177⟩,⟨Z2255,(R Z7628 u116 116),Z2255,Z2255⟩,Z3708⟩,⟨⟨Z490,(R Z5316 u27 27),Z490,Z490⟩,⟨Z1461,Z6440,Z1461,Z1461⟩,(R u57 Z2521 57),Z4031⟩,⟨⟨(R Z678 u46 46),(R (R Z5469 u27 27) u117 117),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1791,(R Z6749 u80 80),Z1791,Z1791⟩,(R u121 Z2959 121),(R Z4351 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5864 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2123 121),(R Z7081 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3488⟩,⟨⟨(R u71 Z363 71),(R Z5034 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),Z6224,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2284,Z7777,Z2284,Z2284⟩,Z3760⟩,⟨⟨(R Z545 u79 79),Z5347,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1553,Z6512,Z1553,Z1553⟩,Z2629,Z4192⟩,⟨⟨(R u7 Z725 7),(R Z5519 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1830 36),Z6858,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u121 Z3046 121),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4830 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,Z5984,Z1101,Z1101⟩,⟨(R Z2188 u122 122),(R Z7295 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3548⟩,⟨⟨(R u65 Z424 65),(R Z5212 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1290 28),(R Z6288 u116 116),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2393 126),(R Z7821 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3863⟩,⟨⟨(R u28 Z565 28),(R Z5390 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6612,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,Z2731,(R Z4258 u93 93)⟩,⟨⟨(R u65 Z843 65),Z5606,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R Z6886 u80 80),Z1893,Z1893⟩,(R u126 Z3198 126),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4630 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5648 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1971 u118 118),(R Z6935 u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3352⟩,⟨⟨Z296,Z4935,Z296,Z296⟩,⟨(R u7 Z1148 7),Z6076,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,(R (R Z7488 u80 80) u116 116),Z2241,Z2241⟩,Z3620⟩,⟨⟨Z478,Z5275,Z478,Z478⟩,⟨(R Z1391 u92 92),Z6376,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2477 u46 46) u64 64),Z3988⟩,⟨⟨Z623,(R Z5434 u27 27),Z623,Z623⟩,⟨(R u36 Z1723 36),Z6700,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z4318 u27 27)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4736 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5791 u109 109),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z2054 u56 56),Z7050,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3425⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z4971 u93 93) u109 109),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6168,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u36 Z2259 36),Z7669,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3716⟩,⟨⟨(R Z514 u27 27),(R Z5320 u27 27),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1471 u61 61),Z6460,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u121 (R u114 Z2542 114) 121),Z4056⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5486 u27 27) u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z6791 u80 80) u116 116),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u121 Z2963 121),(R Z4362 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4800 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5898,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2157 u46 46),Z7167,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3503⟩,⟨⟨(R u71 Z370 71),(R Z5052 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),Z6244,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2293 u100 100),(R Z7789 u116 116),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3806⟩,⟨⟨(R u28 Z549 28),(R Z5369 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1584,(R Z6528 u116 116),Z1584,Z1584⟩,Z2656,Z4204⟩,⟨⟨Z777,(R (R Z5551 u93 93) u109 109),Z777,Z777⟩,⟨(R u36 Z1835 36),Z6865,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u121 Z3059 121),Z4432⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4857,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z6004,Z1108,Z1108⟩,⟨Z2210,(R Z7303 u80 80),Z2210,Z2210⟩,Z3566⟩,⟨⟨(R u65 Z431 65),(R (R Z5227 u93 93) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,(R Z6304 u80 80),Z1313,Z1313⟩,⟨(R u63 Z2404 63),(R Z7825 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3874⟩,⟨⟨Z581,(R Z5399 u117 117),Z581,Z581⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6628,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R Z2741 u61 61),Z4272⟩,⟨⟨(R u65 Z853 65),(R Z5613 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6890,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u63 Z3230 63),Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4576 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z5621 u117 117),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1927,Z6896,Z1927,Z1927⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z259,Z4874,Z259,Z259⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6024 u116 116),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2222,Z7340,Z2222,Z2222⟩,Z3585⟩,⟨⟨Z453,Z5240,Z453,Z453⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6332 u80 80),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z7837,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3879⟩,⟨⟨(R Z596 u92 92),(R (R Z5418 u27 27) u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1677 1),(R Z6648 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2825,Z4286⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4642 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),(R Z5734 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),Z6955,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373⟩,⟨⟨(R u7 Z306 7),(R Z4948 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z6100,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,Z7577,Z2246,Z2246⟩,Z3653⟩,⟨⟨Z483,Z5293,Z483,Z483⟩,⟨(R u28 Z1410 28),Z6408,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2491,Z4008⟩,⟨⟨Z652,(R Z5441 u27 27),Z652,Z652⟩,⟨Z1756,Z6714,Z1756,Z1756⟩,(R u57 Z2947 57),(R Z4332 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5818 u109 109),Z1023,Z1023⟩,⟨(R (R Z2078 u100 100) u103 103),Z7064,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3451⟩,⟨⟨(R u7 Z339 7),(R Z4987 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6188,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2271,Z7675,Z2271,Z2271⟩,Z3737⟩,⟨⟨Z522,(R (R Z5336 u93 93) u117 117),Z522,Z522⟩,⟨(R u62 Z1510 62),Z6480,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R u114 Z2610 114) u116 116) u122 122),Z4069⟩,⟨⟨(R u7 Z713 7),(R (R Z5504 u27 27) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1822 36),Z6828,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3018,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4806 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5950,Z1079,Z1079⟩,⟨Z2175,(R Z7195 u80 80),Z2175,Z2175⟩,Z3522⟩,⟨⟨(R u1 Z398 1),Z5199,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z6264,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7798,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3830⟩,⟨⟨Z555,(R Z5378 u117 117),Z555,Z555⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6584,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R Z2662 u116 116),Z4228⟩,⟨⟨Z811,(R Z5570 u93 93),Z811,Z811⟩,⟨Z1871,Z6875,Z1871,Z1871⟩,(R Z3092 u64 64),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4592 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5628 u109 109) u117 117),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z1949 u46 46),Z6900,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3321⟩,⟨⟨Z268,Z4896,Z268,Z268⟩,⟨(R u7 Z1135 7),Z6040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,Z7385,Z2233,Z2233⟩,Z3595⟩,⟨⟨Z461,Z5258,Z461,Z461⟩,⟨Z1384,(R (R Z6341 u80 80) u116 116),Z1384,Z1384⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z7846 u116 116),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3883⟩,⟨⟨Z603,(R (R (R Z5423 u27 27) u93 93) u109 109),Z603,Z603⟩,⟨(R u65 Z1694 65),Z6664,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2848 u56 56),Z4296⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,Z5754,Z961,Z961⟩,⟨(R u7 Z1992 7),Z6988,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3385⟩,⟨⟨(R u7 Z316 7),(R Z4955 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z6120,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2250 36),Z7612,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3677⟩,⟨⟨Z487,(R Z5308 u117 117),Z487,Z487⟩,⟨Z1450,Z6428,Z1450,Z1450⟩,(R (R Z2506 u80 80) u128 128),Z4021⟩,⟨⟨Z663,(R (R Z5465 u27 27) u109 109),Z663,Z663⟩,⟨Z1765,(R Z6733 u80 80),Z1765,Z1765⟩,(R u121 Z2956 121),(R Z4342 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4788,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,(R (R Z5833 u109 109) u117 117),Z1034,Z1034⟩,⟨(R u121 Z2112 121),(R Z7073 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3471⟩,⟨⟨(R u7 Z343 7),(R Z5021 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6212,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2278,Z7715,Z2278,Z2278⟩,Z3756⟩,⟨⟨(R Z540 u79 79),Z5343,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u62 Z1518 62),Z6500,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2619,(R Z4108 u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5514 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1826 36),(R Z6854 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4813 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1092,Z5968,Z1092,Z1092⟩,⟨(R Z2185 u122 122),Z7275,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R (R Z5208 u27 27) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z6280,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z7810 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3859⟩,⟨⟨(R u28 Z560 28),Z5385,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1612 28),Z6600,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u36 Z2674 36),Z4248⟩,⟨⟨(R u1 Z828 1),Z5601,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,(R Z6881 u116 116),Z1879,Z1879⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z910 114),Z5636,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1957,Z6926,Z1957,Z1957⟩,Z3326⟩,⟨⟨Z293,(R Z4923 u93 93),Z293,Z293⟩,⟨(R u7 Z1143 7),Z6056,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2238,(R Z7457 u80 80),Z2238,Z2238⟩,Z3610⟩,⟨⟨Z472,Z5270,Z472,Z472⟩,⟨(R Z1388 u92 92),Z6356,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2463,Z3976⟩,⟨⟨Z618,(R (R Z5429 u27 27) u93 93),Z618,Z618⟩,⟨(R u65 Z1701 65),(R Z6684 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z4308⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),Z5772,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),(R Z7038 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3413⟩,⟨⟨(R u71 Z321 71),(R Z4964 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z6144,Z1182,Z1182⟩,⟨(R u36 Z2256 36),Z7636,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3710⟩,⟨⟨Z491,(R Z5317 u27 27),Z491,Z491⟩,⟨Z1464,(R Z6444 u116 116),Z1464,Z1464⟩,(R u57 Z2522 57),(R Z4036 u117 117)⟩,⟨⟨Z683,(R Z5471 u27 27),Z683,Z683⟩,⟨Z1805,Z6760,Z1805,Z1805⟩,(R u121 Z2960 121),(R Z4352 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4795 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,Z5878,Z1047,Z1047⟩,⟨(R u121 Z2125 121),Z7111,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3498⟩,⟨⟨(R u71 Z364 71),Z5040,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z6232,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2287,Z7779,Z2287,Z2287⟩,Z3762⟩,⟨⟨Z546,(R Z5348 u117 117),Z546,Z546⟩,⟨(R u63 Z1557 63),Z6516,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2632,(R Z4196 u27 27)⟩,⟨⟨Z770,(R (R Z5534 u93 93) u109 109),Z770,Z770⟩,⟨(R u36 Z1831 36),Z6859,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u121 Z3047 121),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4831,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1102,Z5988,Z1102,Z1102⟩,⟨Z2189,(R Z7296 u80 80),Z2189,Z2189⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R (R Z5218 u27 27) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1291 28),Z6292,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2394 126),Z7822,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3866⟩,⟨⟨(R u28 Z566 28),(R (R Z5393 u109 109) u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6616,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2735,(R Z4260 u93 93)⟩,⟨⟨(R u65 Z845 65),Z5608,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6887,Z1894,Z1894⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4631 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5713 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1974 u118 118),(R Z6937 u80 80),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3353⟩,⟨⟨Z297,(R Z4937 u27 27),Z297,Z297⟩,⟨(R u7 Z1149 7),Z6080,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,Z7505,Z2242,Z2242⟩,Z3642⟩,⟨⟨Z479,Z5280,Z479,Z479⟩,⟨(R Z1392 u92 92),Z6380,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2478 u46 46) u64 64),(R Z3990 u27 27)⟩,⟨⟨Z625,(R (R Z5435 u27 27) u109 109),Z625,Z625⟩,⟨Z1743,(R Z6704 u116 116),Z1743,Z1743⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z4319 u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5794 u109 109),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u120 Z2070 120),(R Z7053 u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3427⟩,⟨⟨Z334,(R (R Z4975 u93 93) u117 117),Z334,Z334⟩,⟨(R (R Z1208 u20 20) u56 56),Z6172,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u36 Z2260 36),Z7670,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3719⟩,⟨⟨Z515,(R Z5322 u27 27),Z515,Z515⟩,⟨(R Z1472 u61 61),Z6464,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 Z2547 121),Z4058⟩,⟨⟨(R Z703 u94 94),(R Z5489 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1817 u103 103),Z6806,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R u121 Z2964 121) u122 122),(R Z4364 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4802 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5906,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2159 u46 46),(R Z7168 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3505⟩,⟨⟨(R Z386 u80 80),(R Z5193 u27 27),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1235,Z6245,Z1235,Z1235⟩,⟨(R Z2294 u100 100),Z7791,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3809⟩,⟨⟨Z551,Z5371,Z551,Z551⟩,⟨(R (R Z1600 u79 79) u93 93),Z6532,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,Z2657,Z4210⟩,⟨⟨Z779,(R Z5557 u93 93),Z779,Z779⟩,⟨(R u36 Z1836 36),Z6866,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z3060 121),Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z6008,Z1114,Z1114⟩,⟨Z2212,Z7323,Z2212,Z2212⟩,Z3569⟩,⟨⟨Z436,(R (R Z5231 u93 93) u117 117),Z436,Z436⟩,⟨Z1322,(R Z6308 u80 80),Z1322,Z1322⟩,⟨(R u63 Z2407 63),Z7827,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3875⟩,⟨⟨Z587,Z5401,Z587,Z587⟩,⟨Z1659,Z6632,Z1659,Z1659⟩,(R Z2743 u61 61),Z4276⟩,⟨⟨(R u65 Z854 65),Z5615,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6892,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,(R u63 Z3231 63),(R Z4560 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4582,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z899 114),Z5623,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1928,Z6897,Z1928,Z1928⟩,Z3318⟩,⟨⟨Z261,(R Z4876 u109 109),Z261,Z261⟩,⟨(R (R Z1128 u94 94) u118 118),Z6028,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2224,Z7363,Z2224,Z2224⟩,Z3586⟩,⟨⟨Z456,Z5242,Z456,Z456⟩,⟨Z1378,(R Z6336 u80 80),Z1378,Z1378⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z7838 u116 116),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3880⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z5420 u27 27) u93 93),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1678 1),Z6652,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u63 Z2836 63),Z4288⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4644 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5736,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),Z6975,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3375⟩,⟨⟨(R u7 Z309 7),Z4950,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z6104,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2247 36),Z7598,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3663⟩,⟨⟨Z484,(R Z5294 u117 117),Z484,Z484⟩,⟨(R u28 Z1413 28),Z6416,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R (R Z2503 u80 80) u128 128),Z4010⟩,⟨⟨Z653,(R Z5457 u27 27),Z653,Z653⟩,⟨(R u114 Z1757 114),Z6727,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R (R u57 Z2948 57) u61 61),(R Z4334 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5821 u109 109),Z1025,Z1025⟩,⟨(R u57 Z2086 57),Z7067,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3456⟩,⟨⟨(R u7 Z340 7),Z4989,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),Z6192,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2272,Z7682,Z2272,Z2272⟩,Z3738⟩,⟨⟨Z523,(R Z5338 u93 93),Z523,Z523⟩,⟨(R u62 Z1513 62),Z6484,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z4092 u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5510 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1823 36),Z6849,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨Z141,(R Z4808 u27 27),Z141,Z141⟩,⟨Z1082,Z5956,Z1082,Z1082⟩,⟨Z2177,(R (R Z7200 u80 80) u116 116),Z2177,Z2177⟩,Z3527⟩,⟨⟨(R u1 Z404 1),Z5201,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z6268,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7799,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3833⟩,⟨⟨(R u28 Z556 28),Z5380,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1606,Z6588,Z1606,Z1606⟩,(R Z2663 u116 116),Z4235⟩,⟨⟨(R u1 Z814 1),(R (R Z5577 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,(R Z6876 u116 116),Z1873,Z1873⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z5630 u109 109),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1950 u46 46),Z6913,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3322⟩,⟨⟨Z269,(R Z4899 u117 117),Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z6044 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2235,Z7392,Z2235,Z2235⟩,Z3596⟩,⟨⟨Z467,Z5261,Z467,Z467⟩,⟨Z1385,(R (R Z6344 u80 80) u116 116),Z1385,Z1385⟩,⟨Z2454,(R Z7849 u116 116),Z2454,Z2454⟩,Z3885⟩,⟨⟨Z606,(R (R Z5424 u27 27) u93 93),Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z6668 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 Z2858 120),(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5759,Z969,Z969⟩,⟨(R u7 Z1993 7),Z7019,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3386⟩,⟨⟨(R u7 Z317 7),(R Z4956 u27 27),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z6124,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),Z7622,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3689⟩,⟨⟨Z488,(R (R Z5313 u27 27) u93 93),Z488,Z488⟩,⟨Z1455,Z6432,Z1455,Z1455⟩,Z2507,Z4023⟩,⟨⟨(R Z675 u46 46),(R Z5466 u27 27),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u36 Z1770 36),Z6736,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u121 Z2957 121),(R Z4344 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4790,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5845,Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R Z7076 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨(R u7 Z344 7),Z5027,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z6216,Z1222,Z1222⟩,⟨Z2280,Z7727,Z2280,Z2280⟩,Z3758⟩,⟨⟨(R Z541 u79 79),(R Z5344 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1519 62),Z6504,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2620,Z4114⟩,⟨⟨(R u7 Z722 7),(R Z5516 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1827 36),Z6855,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4827,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1098,(R Z5972 u80 80),Z1098,Z1098⟩,⟨(R Z2186 u122 122),Z7284,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3546⟩,⟨⟨(R u65 Z421 65),(R Z5209 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),Z6281,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2390 126),Z7812,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3860⟩,⟨⟨(R u28 Z563 28),(R Z5386 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1614,Z6604,Z1614,Z1614⟩,Z2722,(R Z4254 u27 27)⟩,⟨⟨(R u1 Z830 1),Z5603,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,Z6884,Z1885,Z1885⟩,(R u62 Z3192 62),(R Z4524 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5643 u117 117),Z917,Z917⟩,⟨Z1961,Z6928,Z1961,Z1961⟩,Z3337⟩,⟨⟨Z294,Z4924,Z294,Z294⟩,⟨(R u7 Z1145 7),Z6060,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,(R Z7483 u80 80),Z2239,Z2239⟩,Z3611⟩,⟨⟨Z473,Z5272,Z473,Z473⟩,⟨(R Z1389 u92 92),Z6360,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2472,Z3984⟩,⟨⟨Z620,(R Z5432 u27 27),Z620,Z620⟩,⟨(R u65 Z1704 65),Z6688,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z4313 u27 27) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4716 u117 117),Z35,Z35⟩,⟨(R u84 Z1008 84),Z5781,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,Z7041,Z2030,Z2030⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R Z4966 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z6148,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2257 36),Z7639,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3713⟩,⟨⟨Z492,(R Z5318 u27 27),Z492,Z492⟩,⟨(R Z1469 u61 61),Z6448,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u121 (R u114 Z2535 114) 121),Z4042⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5479 u27 27),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6761,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u121 Z2961 121),(R (R Z4356 u27 27) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4797,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5890,Z1049,Z1049⟩,⟨(R Z2131 u109 109),Z7154,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3500⟩,⟨⟨(R u71 Z366 71),(R Z5047 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z6236 u80 80),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2289 u100 100),(R Z7780 u116 116),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3763⟩,⟨⟨Z547,Z5350,Z547,Z547⟩,⟨(R u63 Z1569 63),Z6520,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2651,(R Z4200 u93 93)⟩,⟨⟨Z771,(R (R Z5538 u93 93) u117 117),Z771,Z771⟩,⟨(R u36 Z1833 36),(R Z6861 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u121 Z3048 121),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4833,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z5996,Z1103,Z1103⟩,⟨Z2198,(R Z7298 u80 80),Z2198,Z2198⟩,Z3563⟩,⟨⟨(R u65 Z428 65),(R Z5220 u27 27),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1299 28),(R Z6296 u80 80),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2401,Z7823,Z2401,Z2401⟩,Z3868⟩,⟨⟨Z574,(R Z5395 u109 109),Z574,Z574⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6620,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2738,Z4262⟩,⟨⟨(R u65 Z847 65),Z5610,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z6888,Z1895,Z1895⟩,(R u63 Z3228 63),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4632 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5715,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1975 u118 118),(R Z6939 u80 80),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3355⟩,⟨⟨Z298,(R Z4938 u93 93),Z298,Z298⟩,⟨(R u71 Z1158 71),Z6084,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2243,Z7508,Z2243,Z2243⟩,Z3645⟩,⟨⟨Z480,Z5283,Z480,Z480⟩,⟨Z1393,(R Z6396 u116 116),Z1393,Z1393⟩,(R (R Z2480 u46 46) u64 64),(R Z3992 u27 27)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5436 u27 27),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u114 Z1744 114),Z6708,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u57 Z2936 57),(R Z4320 u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4749,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5797,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2071,Z7056,Z2071,Z2071⟩,Z3428⟩,⟨⟨(R u7 Z335 7),Z4982,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),(R Z6176 u80 80),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2261,(R Z7671 u116 116),Z2261,Z2261⟩,Z3722⟩,⟨⟨(R Z517 u27 27),(R (R Z5323 u27 27) u117 117),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u62 Z1504 62),Z6468,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u121 Z2548 121),Z4060⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5492 u27 27),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1819 36),Z6811,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4803 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5910,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2161 u46 46),(R Z7173 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3506⟩,⟨⟨Z387,(R Z5194 u93 93),Z387,Z387⟩,⟨(R u57 Z1242 57),Z6248,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R Z7794 u116 116),Z2310,Z2310⟩,Z3823⟩,⟨⟨(R u28 Z552 28),Z5373,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6572,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,Z2658,Z4212⟩,⟨⟨Z780,(R (R Z5559 u93 93) u109 109),Z780,Z780⟩,⟨(R u36 Z1837 36),(R Z6867 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z3069 u127 127),(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),Z6012,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2213,Z7336,Z2213,Z2213⟩,Z3570⟩,⟨⟨Z440,(R Z5233 u93 93),Z440,Z440⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z6316 u80 80),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2413 63),(R Z7828 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3876⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5408 u117 117),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u1 Z1663 1),Z6636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2780 62),Z4278⟩,⟨⟨(R u65 Z856 65),(R Z5617 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6893,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4584,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z901 84),(R Z5625 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,Z6898,Z1931,Z1931⟩,Z3319⟩,⟨⟨Z264,(R Z4881 u109 109),Z264,Z264⟩,⟨Z1129,Z6032,Z1129,Z1129⟩,⟨Z2226,Z7373,Z2226,Z2226⟩,Z3589⟩,⟨⟨Z459,(R Z5243 u117 117),Z459,Z459⟩,⟨Z1379,(R Z6337 u80 80),Z1379,Z1379⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z7843,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3881⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5421 u27 27) u93 93),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1689 65),Z6656,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2837,Z4294⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4655,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R Z5748 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z6976,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3382⟩,⟨⟨(R u7 Z314 7),(R (R Z4952 u27 27) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z6108,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,Z7602,Z2248,Z2248⟩,Z3672⟩,⟨⟨Z485,Z5296,Z485,Z485⟩,⟨(R u28 (R (R Z1415 u20 20) u27 27) 28),Z6420,(R u28 (R (R Z1415 u20 20) u27 27) 28),(R u28 (R (R Z1415 u20 20) u27 27) 28)⟩,(R (R Z2504 u80 80) u128 128),Z4014⟩,⟨⟨Z654,(R Z5459 u27 27),Z654,Z654⟩,⟨(R u114 Z1758 114),(R Z6729 u116 116),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u121 Z2954 121),(R Z4336 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4782,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R (R Z5828 u109 109) u117 117),Z1027,Z1027⟩,⟨(R u57 Z2089 57),(R Z7070 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3458⟩,⟨⟨(R u7 Z341 7),Z5010,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),Z6200,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2274,(R Z7683 u116 116),Z2274,Z2274⟩,Z3739⟩,⟨⟨Z529,Z5341,Z529,Z529⟩,⟨(R u62 Z1515 62),(R Z6488 u116 116),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z4103⟩,⟨⟨(R u7 Z716 7),(R Z5512 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1824 36),Z6851,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u57 Z3020 57),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4809 u27 27) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1083,Z5960,Z1083,Z1083⟩,⟨Z2180,Z7231,Z2180,Z2180⟩,Z3531⟩,⟨⟨(R u1 Z405 1),(R Z5204 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),Z6272,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7801 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3854⟩,⟨⟨Z557,(R Z5382 u109 109),Z557,Z557⟩,⟨(R u28 Z1607 28),Z6592,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R Z2664 u116 116),Z4236⟩,⟨⟨(R u1 Z817 1),(R Z5579 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,Z6878,Z1874,Z1874⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z908 114),Z5633,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1951,Z6920,Z1951,Z1951⟩,Z3323⟩,⟨⟨Z270,Z4921,Z270,Z270⟩,⟨(R u7 Z1139 7),Z6048,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2236,(R Z7393 u116 116),Z2236,Z2236⟩,Z3606⟩,⟨⟨Z469,Z5263,Z469,Z469⟩,⟨Z1386,(R Z6348 u80 80),Z1386,Z1386⟩,⟨Z2459,Z7850,Z2459,Z2459⟩,Z3886⟩,⟨⟨Z609,(R (R Z5426 u27 27) u93 93),Z609,Z609⟩,⟨(R u65 Z1698 65),Z6672,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4696 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R Z5761 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R Z7025 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3388⟩,⟨⟨(R u71 Z318 71),(R Z4959 u27 27),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z6128,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z7627,Z2254,Z2254⟩,Z3707⟩,⟨⟨Z489,(R Z5314 u27 27),Z489,Z489⟩,⟨Z1459,Z6436,Z1459,Z1459⟩,(R u57 Z2518 57),Z4024⟩,⟨⟨(R Z677 u46 46),(R Z5468 u27 27),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u36 Z1773 36),Z6744,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2958 121),(R Z4350 u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5848 u117 117),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z7078 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3473⟩,⟨⟨(R u71 Z361 71),(R (R Z5032 u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),Z6220,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2281,(R Z7728 u116 116),Z2281,Z2281⟩,Z3759⟩,⟨⟨(R Z544 u79 79),Z5345,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1520 62),Z6508,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2623,Z4116⟩,⟨⟨(R u7 Z723 7),(R (R Z5517 u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1828 36),Z6856,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z3032 57),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨Z194,Z4829,Z194,Z194⟩,⟨Z1100,Z5980,Z1100,Z1100⟩,⟨(R Z2187 u122 122),Z7287,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3547⟩,⟨⟨(R u65 Z422 65),(R Z5211 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z6284,Z1288,Z1288⟩,⟨(R u126 Z2391 126),(R Z7813 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3861⟩,⟨⟨Z564,Z5388,Z564,Z564⟩,⟨(R u28 Z1623 28),Z6608,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2729,(R Z4256 u27 27)⟩,⟨⟨(R u65 Z840 65),(R Z5604 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6885,Z1888,Z1888⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4624 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5645,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1963,(R Z6934 u80 80),Z1963,Z1963⟩,Z3351⟩,⟨⟨Z295,Z4932,Z295,Z295⟩,⟨(R u7 Z1146 7),Z6068,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,(R (R Z7484 u80 80) u116 116),Z2240,Z2240⟩,Z3613⟩,⟨⟨Z476,(R Z5273 u117 117),Z476,Z476⟩,⟨(R Z1390 u92 92),Z6368,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2475 u46 46) u64 64),Z3986⟩,⟨⟨Z621,(R Z5433 u27 27),Z621,Z621⟩,⟨Z1712,(R Z6696 u116 116),Z1712,Z1712⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4316 u27 27) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5784 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u36 Z2041 36),Z7049,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3424⟩,⟨⟨(R u71 Z328 71),(R Z4968 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6160,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2258,Z7668,Z2258,Z2258⟩,Z3715⟩,⟨⟨Z493,(R (R Z5319 u27 27) u109 109),Z493,Z493⟩,⟨(R Z1470 u61 61),Z6452,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u121 (R u114 Z2541 114) 121),Z4044⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5484 u27 27) u109 109) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6762 u116 116),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2962 121),(R Z4361 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4799 u27 27) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5894 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,Z7155,Z2136,Z2136⟩,Z3501⟩,⟨⟨(R u71 Z367 71),Z5049,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z6240,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2290 u100 100),Z7781,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3801⟩,⟨⟨Z548,Z5368,Z548,Z548⟩,⟨(R Z1574 u27 27),Z6524,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2655,Z4201⟩,⟨⟨Z774,(R Z5549 u93 93),Z774,Z774⟩,⟨(R u36 Z1834 36),Z6864,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z3058 121),Z4430⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4836,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z6000,Z1105,Z1105⟩,⟨Z2207,(R Z7301 u80 80),Z2207,Z2207⟩,Z3564⟩,⟨⟨(R u65 Z430 65),(R Z5222 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),(R Z6300 u80 80),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2402,Z7824,Z2402,Z2402⟩,Z3873⟩,⟨⟨Z576,Z5398,Z576,Z576⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6624 u116 116),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R Z2740 u61 61),Z4264⟩,⟨⟨(R u65 Z849 65),Z5612,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6889,Z1897,Z1897⟩,(R u63 Z3229 63),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4634 u109 109) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z943 u27 27),Z5723,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1976 u118 118),(R Z6940 u80 80),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3357⟩,⟨⟨(R u7 Z304 7),Z4939,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z6092,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2244 36),Z7518,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3649⟩,⟨⟨Z481,(R Z5287 u109 109),Z481,Z481⟩,⟨(R u28 Z1406 28),Z6400,(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2482,(R Z3996 u93 93)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5438 u27 27),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u114 Z1746 114),(R Z6712 u116 116),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u57 Z2940 57),(R Z4328 u27 27)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4768,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5800,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u120 Z2072 120),Z7059,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R Z4983 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),Z6180,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u36 Z2262 36),Z7672,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3733⟩,⟨⟨(R Z518 u27 27),(R Z5325 u27 27),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u62 Z1507 62),Z6472,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R Z4064 u27 27)⟩,⟨⟨(R u7 Z707 7),(R (R Z5499 u27 27) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1820 36),Z6817,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4804 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5918,Z1076,Z1076⟩,⟨(R Z2162 u46 46),Z7176,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3519⟩,⟨⟨(R u1 Z389 1),Z5195,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z6252,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2313,Z7795,Z2313,Z2313⟩,Z3824⟩,⟨⟨Z553,Z5375,Z553,Z553⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6576,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,Z2659,Z4216⟩,⟨⟨Z782,(R (R Z5561 u93 93) u109 109),Z782,Z782⟩,⟨(R u36 Z1838 36),Z6868,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3071,Z4442⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4868 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6016,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2220,Z7337,Z2220,Z2220⟩,Z3581⟩,⟨⟨Z450,Z5236,Z450,Z450⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z6324 u80 80),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2414,(R Z7830 u116 116),Z2414,Z2414⟩,Z3877⟩,⟨⟨(R Z594 u80 80),Z5410,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u1 Z1666 1),Z6640,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2781 62),(R Z4282 u109 109)⟩,⟨⟨Z864,Z5618,Z864,Z864⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6894,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26753 ok26753)
