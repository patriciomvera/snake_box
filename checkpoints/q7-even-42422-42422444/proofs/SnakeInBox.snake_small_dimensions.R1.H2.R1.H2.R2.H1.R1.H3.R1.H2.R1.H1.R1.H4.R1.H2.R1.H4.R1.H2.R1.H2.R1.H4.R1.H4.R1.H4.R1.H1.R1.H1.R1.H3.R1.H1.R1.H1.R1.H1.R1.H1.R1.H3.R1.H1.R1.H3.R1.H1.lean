import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s26283 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117018059967332359) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 1008908577555300406) (lf 12416589961) (lf 12416589961)) (node (lf 114912724033677) (lf 828744803935240200) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712122552) (lf 891813891356016662) (lf 16712122552) (lf 16712122552))) (node (node (lf 614411) (lf 16107044918) (lf 614411) (lf 614411)) (node (lf 132504104607919) (lf 9372062984415078187066) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426780905495) (lf 999900281473581064) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260711) (lf 891800691847495712) (lf 3260711) (lf 3260711))) (node (node (lf 29139004465171) (lf 17046683734) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576148511) (lf 1080989262411497544) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179297) (lf 972862191302819852) (lf 123710025179297) (lf 123710025179297)) (node (lf 704523) (lf 122052770775076) (lf 704523) (lf 704523))) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 1080989262411497558) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 129207784521898) (lf 7010483405318030360596) (lf 129207784521898) (lf 129207784521898)) (node (lf 128652189450294) (lf 118760410644548) (lf 128652189450294) (lf 128652189450294)))) (node (node (node (lf 1138823) (lf 10469425180) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 112155958018102) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 7674755344256643710998) (lf 3227907) (lf 3227907))) (node (node (lf 918828891447050372) (lf 12885491776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 1053947873035206720) (lf 12550824083) (lf 12550824083)) (node (lf 50033282596890) (lf 7674737322161552801800) (lf 50033282596890) (lf 50033282596890)) (node (lf 3350935) (lf 7674638256163890004000) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248530) (lf 131956697071716) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1144019321196232862) (lf 9150539935839179931724) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504023779) (lf 6272640659568023879692) (lf 15504023779) (lf 15504023779)) (node (lf 16644137080) (lf 972886382303821862) (lf 16644137080) (lf 16644137080))) (node (node (lf 12819095707) (lf 981879282807259180) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 9372063002007264231514) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144046262452797614) (lf 7674611227969055965204) (lf 1144046262452797614) (lf 1144046262452797614)) (node (lf 1053947875249963072) (lf 7305793463174249873470) (lf 1053947875249963072) (lf 1053947875249963072)))) (node (node (node (lf 1409392645) (lf 112161729380396) (lf 1409392645) (lf 1409392645)) (node (lf 96768634470540) (lf 125351037157430) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709085573325) (lf 765686706262540296) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293453) (lf 765696601867190298) (lf 3293453) (lf 3293453))) (node (node (lf 1302663) (lf 15033172040) (lf 1302663) (lf 1302663)) (node (lf 65425170161687) (lf 9150666030031676768320) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008926177527169180) (lf 5903624713299868942348) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3244369) (lf 7674737335355692335136) (lf 3244369) (lf 3244369))) (node (node (lf 50031738707987) (lf 810733699665920028) (lf 50031738707987) (lf 50031738707987)) (node (lf 6644342851) (lf 9150639015030982262860) (lf 6644342851) (lf 6644342851)) (node (lf 15369781444) (lf 7305766414088694906892) (lf 15369781444) (lf 15369781444)) (node (lf 1035913685531148316) (lf 7453340383171314171946) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 1008911880453079196) (lf 954862082686631988) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120437257) (lf 5534653800828964536328) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 882786897804951572) (lf 811091) (lf 811091)) (node (lf 139647037456456) (lf 999917877283504190) (lf 139647037456456) (lf 139647037456456)))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1144050653250650166) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 7010528434717234380808) (lf 14295916691) (lf 14295916691)) (node (lf 3162395) (lf 7453340374375221149722) (lf 3162395) (lf 3162395))) (node (node (lf 5436219409) (lf 139651667968076) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 1117009263874179144) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465621479630) (lf 6124994649384040972300) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 10469212171) (lf 96764002959396) (lf 10469212171) (lf 10469212171))) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505150531) (lf 9150593983432754987092) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243913) (lf 7231799298206673846292) (lf 62129454243913) (lf 62129454243913)) (node (lf 1035926879670681652) (lf 972886382974910512) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 55528894341157) (lf 8265096207105371308084) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 5682263782215928414216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800679) (lf 7453178242589612261398) (lf 8523800679) (lf 8523800679)) (node (lf 1008926172627337306) (lf 909835983359918150) (lf 1008926172627337306) (lf 1008926172627337306))))) (node (node (node (node (lf 155659) (lf 1144039659006836836) (lf 155659) (lf 155659)) (node (lf 12349390984) (lf 1116998268757737526) (lf 12349390984) (lf 12349390984)) (node (lf 1695823) (lf 7453160220494521352200) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 101165136936982) (lf 2089087) (lf 2089087))) (node (node (lf 1663115) (lf 12482838586) (lf 1663115) (lf 1663115)) (node (lf 16174817457) (lf 1144019866924679232) (lf 16174817457) (lf 16174817457)) (node (lf 15034163412) (lf 7453340364479616499720) (lf 15034163412) (lf 15034163412)) (node (lf 3195179) (lf 7231871362397781671968) (lf 3195179) (lf 3195179))) (node (node (lf 46731190509573) (lf 128657491050586) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691405487) (lf 1080990361923141704) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101206689) (lf 7010483400919983849484) (lf 15101206689) (lf 15101206689)) (node (lf 14630871130) (lf 855785095410728998) (lf 14630871130) (lf 14630871130))) (node (node (lf 6375612447) (lf 918828887084285996) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276964839556) (lf 1144042956669141078) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175161519) (lf 7674566191972782178324) (lf 16175161519) (lf 16175161519)) (node (lf 102263910105146) (lf 118760544862278) (lf 102263910105146) (lf 102263910105146)))) (node (node (node (lf 1204363) (lf 116558702215196) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1053954470104891446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1827023) (lf 693629116385280008) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 118757322981398) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 119859653066816) (lf 253969) (lf 253969)) (node (lf 3557179428) (lf 8486484164185122619456) (lf 3557179428) (lf 3557179428)) (node (lf 122610245001371) (lf 7674755336560062316552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 936849888300892192) (lf 3211591) (lf 3211591))) (node (node (lf 10256632915856606773254) (lf 131956831289446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362584096) (lf 1035940071327055948) (lf 4362584096) (lf 4362584096)) (node (lf 15772475619) (lf 7010528436916257636364) (lf 15772475619) (lf 15772475619)) (node (lf 774704907143184412) (lf 8191264187117543702566) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 14966841503) (lf 8265123224305089069100) (lf 14966841503) (lf 14966841503)) (node (lf 113263053914246) (lf 9150666047623862812768) (lf 113263053914246) (lf 113263053914246)) (node (lf 1144042963649282222) (lf 882806691967041556) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 116557292929096) (lf 8191237178713918963774) (lf 116557292929096) (lf 116557292929096)))) (node (node (node (lf 4630683653) (lf 128654404042796) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 136347495612470) (lf 1433647) (lf 1433647)) (node (lf 131955422773452) (lf 909801896485879816) (lf 131955422773452) (lf 131955422773452)) (node (lf 3260687) (lf 7010510430214329516058) (lf 3260687) (lf 3260687))) (node (node (lf 1695903) (lf 16107044936) (lf 1695903) (lf 1695903)) (node (lf 12953526453) (lf 981896874993221704) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 6493920523659648335884) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244383) (lf 7674755349754201849888) (lf 3244383) (lf 3244383))) (node (node (lf 85232590957989897410068490) (lf 837755297430192156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 981901273039814740) (lf 13624713411) (lf 13624713411)) (node (lf 1876164) (lf 7674728317161321299980) (lf 1876164) (lf 1876164)) (node (lf 94567328563244) (lf 7674755355251759988778) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 2617548835) (lf 837768491569725492) (lf 2617548835) (lf 2617548835)) (node (lf 58829174317131) (lf 6124949611188743929864) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023651) (lf 8191246162823429537812) (lf 2023651) (lf 2023651)) (node (lf 1035944471588290644) (lf 972886384317087812) (lf 1035944471588290644) (lf 1035944471588290644)))) (node (node (node (lf 1630343) (lf 139650057355316) (lf 1630343) (lf 1630343)) (node (lf 1564847) (lf 918836583665827898) (lf 1564847) (lf 1564847)) (node (lf 5704925252) (lf 8191120055436793167880) (lf 5704925252) (lf 5704925252)) (node (lf 3293467) (lf 7305793443383040573466) (lf 3293467) (lf 3293467))) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (node (lf 104466155454634) (lf 136347495612488) (lf 104466155454634) (lf 104466155454634)) (node (lf 1144037465621381278) (lf 7453160222693544607756) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 1138742) (lf 909834881834975268) (lf 1138742) (lf 1138742))) (node (node (lf 17594132414484) (lf 8486484144393913319452) (lf 17594132414484) (lf 17594132414484)) (node (lf 42336097181701) (lf 9150639019429028773972) (lf 42336097181701) (lf 42336097181701)) (node (lf 66527500738633) (lf 693635708891643924) (lf 66527500738633) (lf 66527500738633)) (node (lf 102263909990454) (lf 8191264192615101841456) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 30239724199971) (lf 1008905279020646452) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679437) (lf 7231790284410349322248) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7305631311597431685142) (lf 7986798647) (lf 7986798647)) (node (lf 1117012562409111559) (lf 999917877820375110) (lf 1117012562409111559) (lf 1117012562409111559))))) (node (node (node (node (lf 548883) (lf 1144040758518464614) (lf 548883) (lf 548883)) (node (lf 32438613270563) (lf 119852807815222) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 675614717875765256) (lf 5302214727) (lf 5302214727)) (node (lf 8523595838) (lf 7453367393773962166294) (lf 8523595838) (lf 8523595838))) (node (node (lf 80999653353768227677749252) (lf 119859250413626) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 8633995066380284166208) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007636) (lf 855758702970912776) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178801) (lf 747685506053357600) (lf 3178801) (lf 3178801))) (node (node (lf 10182981046450943836164) (lf 125359358771296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200686117023) (lf 1117021358502264904) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 7674566187574735667212) (lf 6913040483) (lf 6913040483)) (node (lf 15301927012) (lf 999900283486847014) (lf 15301927012) (lf 15301927012))) (node (node (lf 4228112407) (lf 8633941012189639344172) (lf 4228112407) (lf 4228112407)) (node (lf 56629748359235) (lf 9150593986731289870426) (lf 56629748359235) (lf 56629748359235)) (node (lf 17114734799) (lf 792714901499183124) (lf 17114734799) (lf 17114734799)) (node (lf 1053944576715079738) (lf 118760813297738) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 981901273039798326) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395977) (lf 7231844327605877866504) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227913) (lf 828750302701420570) (lf 3227913) (lf 3227913))) (node (node (lf 385031) (lf 128655746220096) (lf 385031) (lf 385031)) (node (lf 12349513906) (lf 9150593972437638709312) (lf 12349513906) (lf 12349513906)) (node (lf 1794253) (lf 972891877848776712) (lf 1794253) (lf 1794253)) (node (lf 3342663) (lf 7305766425083811184672) (lf 3342663) (lf 3342663))) (node (node (lf 86871553228934) (lf 136355146301546) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691323553) (lf 8634058123372137234508) (lf 106115691323553) (lf 106115691323553)) (node (lf 8634112179769926238370) (lf 765688909446594572) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 864776899690758172) (lf 7010555475006696325162) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 53330676293649) (lf 9371927868729675431980) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177349128326) (lf 8855491123045232099428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584153648) (lf 101165002719252) (lf 7584153648) (lf 7584153648)) (node (lf 125351037042695) (lf 972886383914434622) (lf 125351037042695) (lf 125351037042695)))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 1053962166686400566) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 7010510420318724866056) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 828755800259641370) (lf 3195157) (lf 3195157))) (node (node (lf 2214731789) (lf 13690912844) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261812) (lf 1117004865827602504) (lf 136352328261812) (lf 136352328261812)) (node (lf 52232909938767) (lf 7305577262904345001996) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309929) (lf 936836690403262496) (lf 3309929) (lf 3309929))) (node (node (lf 120407194820755) (lf 1008892084880998428) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 8265123246295321624660) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 972886380558991372) (lf 15504007335) (lf 15504007335)) (node (lf 1080958477897957420) (lf 7305766433879904206896) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 11476983971) (lf 918833285130944564) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 7231754255613330292744) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 8191264177221939052564) (lf 1859763) (lf 1859763)) (node (lf 1117009263874179083) (lf 909834883848290372) (lf 1117009263874179083) (lf 1117009263874179083)))) (node (node (node (lf 9740205138888510980100) (lf 13690830902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124826914795126800) (lf 1026922976333332538) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564368595) (lf 7453277314084833198088) (lf 14564368595) (lf 14564368595)) (node (lf 3244321) (lf 7453376403172240179226) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 136353669906516) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 1080983764853276744) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510329936) (lf 6272586616372495335436) (lf 6510329936) (lf 6510329936)) (node (lf 1105992) (lf 936857579513495588) (lf 1105992) (lf 1105992))) (node (node (lf 10805813403) (lf 9150593952646429409308) (lf 10805813403) (lf 10805813403)) (node (lf 55530505150469) (lf 1035947767908483158) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925227) (lf 7231817312605183361044) (lf 1925227) (lf 1925227)) (node (lf 112159514787894) (lf 891817192172601406) (lf 112159514787894) (lf 112159514787894))) (node (node (lf 10847144912192639614982) (lf 9150566944242804670516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 972858892499451912) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783975) (lf 82470351699990) (lf 17114783975) (lf 17114783975)) (node (lf 1026943869403299936) (lf 999910174930747466) (lf 1026943869403299936) (lf 1026943869403299936))))) (node (node (node (node (lf 1138821) (lf 1117024658312331376) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 128649974579254) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 6272586614173472079880) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 7674737329858134196246) (lf 3162371) (lf 3162371))) (node (node (lf 112711552835717) (lf 128655343566906) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550840499) (lf 8634031095177303195712) (lf 12550840499) (lf 12550840499)) (node (lf 50033349713947) (lf 972885280778911752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162431) (lf 7674611234566125731872) (lf 3162431) (lf 3162431))) (node (node (lf 117110136348821) (lf 136354475212896) (lf 117110136348821) (lf 117110136348821)) (node (lf 1144019871287689390) (lf 8043735291414593568844) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6913024067) (lf 855760899175383052) (lf 6913024067) (lf 6913024067)) (node (lf 15704612970) (lf 7453367402570055188518) (lf 15704612970) (lf 15704612970))) (node (node (lf 10805829783) (lf 918828887755554860) (lf 10805829783) (lf 10805829783)) (node (lf 47834057990211) (lf 9371981937213971415130) (lf 47834057990211) (lf 47834057990211)) (node (lf 17114685647) (lf 7674593213570546450452) (lf 17114685647) (lf 17114685647)) (node (lf 105562444988480) (lf 999913478834339920) (lf 105562444988480) (lf 105562444988480)))) (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1117009263874179126) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 972865489569316872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 7453205266386399789082) (lf 3178765) (lf 3178765))) (node (node (lf 81605370723245044590002182) (lf 13690830920) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680295) (lf 9371972915721065496640) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843357) (lf 118756383457288) (lf 1843357) (lf 1843357)) (node (lf 3260747) (lf 7674728328156437577760) (lf 3260747) (lf 3260747))) (node (node (lf 32437673631771) (lf 7527046286976412385308) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115624206496) (lf 9371954907919625748556) (lf 106115624206496) (lf 106115624206496)) (node (lf 57181383442500) (lf 891813890684928012) (lf 57181383442500) (lf 57181383442500)) (node (lf 981870489734168604) (lf 909828291207708714) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 106113677910173) (lf 9371999926323713490988) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874311) (lf 9150639029324633423974) (lf 57729796874311) (lf 57729796874311)) (node (lf 16174940336) (lf 7453367392674450538516) (lf 16174940336) (lf 16174940336)) (node (lf 131950724382792) (lf 909831585313407038) (lf 131950724382792) (lf 131950724382792)))) (node (node (node (lf 1105927) (lf 12080300084) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 1144037459110920246) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7674593206973476683784) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 792718203792261146) (lf 3227927) (lf 3227927))) (node (node (lf 3288473609) (lf 126457528238156) (lf 3288473609) (lf 3288473609)) (node (lf 34088820293674) (lf 1026937269984591944) (lf 34088820293674) (lf 34088820293674)) (node (lf 105785658223678075989245982) (lf 8191020978444014092300) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3187075) (lf 909820588183601188) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 1144000075715379228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8855419056655101018196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 972888579582279692) (lf 62129454243941) (lf 62129454243941)) (node (lf 98965375221812) (lf 7674728336952530599984) (lf 98965375221812) (lf 98965375221812))) (node (node (lf 15235113123) (lf 1116991671688036404) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 972854494452875272) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523817079) (lf 936830093333495828) (lf 8523817079) (lf 8523817079)) (node (lf 123154631229526) (lf 999917877686157380) (lf 123154631229526) (lf 123154631229526)))) (node (node (node (lf 1138699) (lf 15033172022) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 1116994970222919738) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 891813890416492552) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309861) (lf 8191264180520473935898) (lf 3309861) (lf 3309861))) (node (node (lf 14161207443) (lf 15301640278) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 1035951066443415624) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510215200) (lf 7231817308207136849932) (lf 6510215200) (lf 6510215200)) (node (lf 14228185172) (lf 118760812396580) (lf 14228185172) (lf 14228185172))) (node (node (lf 10805813397) (lf 8855473069064303984668) (lf 10805813397) (lf 10805813397)) (node (lf 125908377182403) (lf 1144034160575987798) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830449360938) (lf 972862191839690772) (lf 58830449360938) (lf 58830449360938)) (node (lf 119856096297014) (lf 999903583229689918) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 15503581351) (lf 9150611980239078457396) (lf 15503581351) (lf 15503581351)) (node (lf 43985633050636) (lf 5903633718300100444168) (lf 43985633050636) (lf 43985633050636)) (node (lf 991350) (lf 6494019608349008805910) (lf 991350) (lf 991350)) (node (lf 1117015860944044043) (lf 122060287049822) (lf 1117015860944044043) (lf 1117015860944044043)))))) (node (node (node (node (node (lf 155653) (lf 1117018060974129252) (lf 155653) (lf 155653)) (node (lf 101166882275464) (lf 1116994970222805046) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027432077) (lf 7010438362724686807048) (lf 14027432077) (lf 14027432077)) (node (lf 136905708208312) (lf 909828289865531414) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1155211) (lf 16643981366) (lf 1155211) (lf 1155211)) (node (lf 12953460909) (lf 954868679756546112) (lf 12953460909) (lf 12953460909)) (node (lf 531476438915366982) (lf 101164197412872) (lf 531476438915366982) (lf 531476438915366982)) (node (lf 3309863) (lf 909815090625413152) (lf 3309863) (lf 3309863))) (node (node (lf 46731190509587) (lf 123159932829786) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823216705591) (lf 1117018059967332424) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 693631315408535564) (lf 123710025113761) (lf 123710025113761)) (node (lf 1138774) (lf 6494019617145101828134) (lf 1138774) (lf 1138774))) (node (node (lf 2214846491) (lf 8264952087519248678956) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 1117018059967332438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175161575) (lf 7231844334202947633172) (lf 16175161575) (lf 16175161575)) (node (lf 131950724382774) (lf 107764488405060) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 981896874993221686) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695947) (lf 7453178234893030866952) (lf 1695947) (lf 1695947)) (node (lf 3252619) (lf 8191264178321450680342) (lf 3252619) (lf 3252619))) (node (node (lf 918828892453707914) (lf 112163071557696) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 837768498751226002) (lf 1144019866924793920) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14967070923) (lf 972886380290555912) (lf 14967070923) (lf 14967070923)) (node (lf 3178821) (lf 792721502327144480) (lf 3178821) (lf 3178821))) (node (node (lf 954862087049461892) (lf 136354743648356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581121) (lf 9371900864724097204300) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 7305658327697637818380) (lf 15772459235) (lf 15772459235)) (node (lf 17046683655) (lf 891803992664358950) (lf 17046683655) (lf 17046683655))) (node (node (lf 14966579355) (lf 1008900880974135340) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 9150612004428334268512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992568866095278) (lf 7010555462912068419604) (lf 1080992568866095278) (lf 1080992568866095278)) (node (lf 1116998270033264704) (lf 7453367415764194721854) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 2483134469) (lf 116559775957036) (lf 2483134469) (lf 2483134469)) (node (lf 96768634470540) (lf 126450683002934) (lf 96768634470540) (lf 96768634470540)) (node (lf 132505178595533) (lf 792708304429416456) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162383) (lf 792718200034066458) (lf 3162383) (lf 3162383))) (node (node (lf 1433735) (lf 15301640264) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 9372062987713613070400) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 666609713080860684) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 972886381901168672) (lf 3342673) (lf 3342673))) (node (node (lf 85231410240267290920763402) (lf 8412526031313100505116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9371999943915899535436) (lf 5033746499) (lf 5033746499)) (node (lf 1876194) (lf 7453340366678639755276) (lf 1876194) (lf 1876194)) (node (lf 1080949681804935196) (lf 7453367404769078444074) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 123158188531870) (lf 98961818304564) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 5682227753418909384712) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 7453376399873705295892) (lf 811059) (lf 811059)) (node (lf 1026932874287022156) (lf 118760007335998) (lf 1026932874287022156) (lf 1026932874287022156)))) (node (node (node (lf 1122439) (lf 128654940913716) (lf 1122439) (lf 1122439)) (node (lf 1433771) (lf 864793387868880954) (lf 1433771) (lf 1433771)) (node (lf 14698569875) (lf 7305676339897124077576) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 7674701303260138422298) (lf 3195163) (lf 3195163))) (node (node (lf 1204243) (lf 14227783764) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 119852807929928) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 6272568601973985820684) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 10470121500) (lf 111063023042596) (lf 10470121500) (lf 10470121500))) (node (node (lf 18143888236557) (lf 8043735265026314502172) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 9150611997831264501844) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755017) (lf 7453160227091591118868) (lf 66527500755017) (lf 66527500755017)) (node (lf 1053941278180196404) (lf 891809490222497840) (lf 1053941278180196404) (lf 1053941278180196404))) (node (node (lf 10773132750418740527108) (lf 9150539922645040398388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478226456714) (lf 5903624711100845686792) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523800663) (lf 7674539171474529533974) (lf 8523800663) (lf 8523800663)) (node (lf 1026940571136852058) (lf 972891882009526342) (lf 1026940571136852058) (lf 1026940571136852058))))) (node (node (node (node (lf 286731) (lf 1053968765970890854) (lf 286731) (lf 286731)) (node (lf 12349472904) (lf 112155286896694) (lf 12349472904) (lf 12349472904)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (node (lf 8523792478) (lf 7453340372176197894166) (lf 8523792478) (lf 8523792478))) (node (node (lf 1155085) (lf 112162668904506) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 7822338327135587500096) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136354476007636) (lf 7674701293364533772296) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 7305658338692754096160) (lf 3244331) (lf 3244331))) (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405471) (lf 1117019159478976584) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 7231844329804901122060) (lf 123709622460577) (lf 123709622460577)) (node (lf 15033491552) (lf 909828290939273254) (lf 15033491552) (lf 15033491552))) (node (node (lf 2080595991) (lf 954857684640120876) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 1144046255204073558) (lf 1630279) (lf 1630279)) (node (lf 17114734823) (lf 972865490374623252) (lf 17114734823) (lf 17114734823)) (node (lf 981886982677020730) (lf 999907981276201030) (lf 981886982677020730) (lf 981886982677020730)))) (node (node (node (lf 1335435) (lf 10469687324) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1117004865827602486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 6125039683181291503624) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 999881587628425238) (lf 3326211) (lf 3326211))) (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (node (lf 3557179412) (lf 8634058116775067467840) (lf 3557179412) (lf 3557179412)) (node (lf 999919527894007962) (lf 972888579313844232) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227975) (lf 118759605141536) (lf 3227975) (lf 3227975))) (node (node (lf 10256777031044682629126) (lf 136354877866086) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362469408) (lf 1144026463994560588) (lf 4362469408) (lf 4362469408)) (node (lf 15504007363) (lf 7305676342096147333132) (lf 15504007363) (lf 15504007363)) (node (lf 810733704162213916) (lf 909818391173873702) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 1318945) (lf 8486484153190006341676) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 9372063005305799114848) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 891813891221798932) (lf 1974385) (lf 1974385)) (node (lf 116557561364552) (lf 882809987549134910) (lf 116557561364552) (lf 116557561364552)))) (node (node (node (lf 4630814725) (lf 136350985551916) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 139646433148982) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670284) (lf 999873890375467016) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293455) (lf 7453232287984164061210) (lf 3293455) (lf 3293455))) (node (node (lf 1695919) (lf 16643981384) (lf 1695919) (lf 1695919)) (node (lf 136902151184565) (lf 1026932871938015304) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034719) (lf 828743704692031500) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277151) (lf 8191264183819008819232) (lf 3277151) (lf 3277151))) (node (node (lf 102815008792731) (lf 864776895194464284) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 1008922871206690900) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 882782499758440460) (lf 1892455) (lf 1892455)) (node (lf 837764098019508268) (lf 8191264189316566958122) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 2885984291) (lf 864790089333997620) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 6272523563778688778248) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023635) (lf 891794097059708948) (lf 2023635) (lf 2023635)) (node (lf 1035944471856726100) (lf 8191246189211708604484) (lf 1035944471856726100) (lf 1035944471856726100)))) (node (node (node (lf 1122313) (lf 12482723894) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 954865381221662778) (lf 1450033) (lf 1450033)) (node (lf 5704925204) (lf 7010555456314998652936) (lf 5704925204) (lf 5704925204)) (node (lf 3326235) (lf 7453367395972985421850) (lf 3326235) (lf 3326235))) (node (node (lf 5570256915) (lf 126458065109076) (lf 5570256915) (lf 5570256915)) (node (lf 104466155454618) (lf 1008926169741606984) (lf 104466155454618) (lf 104466155454618)) (node (lf 1144036915530023070) (lf 675616916899020812) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 12483387450) (lf 936856480001851428) (lf 12483387450) (lf 12483387450))) (node (node (lf 17594132414476) (lf 8634058096983858167836) (lf 17594132414476) (lf 17594132414476)) (node (lf 55531042054213) (lf 9372062998708729348180) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 6272586620770541846548) (lf 66528037642313) (lf 66528037642313)) (node (lf 4832280583) (lf 909823888732012592) (lf 4832280583) (lf 4832280583))) (node (node (lf 56628540203047) (lf 1144013269855027252) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 7305577260705321746440) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986667575) (lf 7453205264187376533526) (lf 7986667575) (lf 7986667575)) (node (lf 1117012562409111563) (lf 118760544206918) (lf 1117012562409111563) (lf 1117012562409111563))))) (node (node (node (node (lf 548899) (lf 1080992562758418538) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 123151745351734) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 5903651732698609958920) (lf 6375989323) (lf 6375989323)) (node (lf 17114783967) (lf 7674728322658879438870) (lf 17114783967) (lf 17114783967))) (node (node (lf 81000833945388945089052676) (lf 123157785346106) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187619) (lf 9150503900445091135552) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 7305793433487435923464) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 7231889376796291186720) (lf 3211569) (lf 3211569))) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (node (lf 140200551866543) (lf 1117024657037197384) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 972865489837752332) (lf 7181475939) (lf 7181475939)) (node (lf 15301959780) (lf 101166210678822) (lf 15301959780) (lf 15301959780))) (node (node (lf 6375596055) (lf 918828887084433452) (lf 6375596055) (lf 6375596055)) (node (lf 47834058006599) (lf 9150612001129799385178) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114734767) (lf 909808493555646484) (lf 17114734767) (lf 17114734767)) (node (lf 1080966174479351866) (lf 999910180299456586) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 1597603) (lf 128653330300956) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1008922871206674486) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 7305631303900850290696) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 7010483408616565243930) (lf 3260681) (lf 3260681))) (node (node (lf 385055) (lf 131954281152576) (lf 385055) (lf 385055)) (node (lf 101167217918100) (lf 9371954901322555981888) (lf 101167217918100) (lf 101167217918100)) (node (lf 1794205) (lf 8191291192222633558024) (lf 1794205) (lf 1794205)) (node (lf 3162443) (lf 7453340377673756033056) (lf 3162443) (lf 3162443))) (node (node (lf 10134634630) (lf 139653681234026) (lf 10134634630) (lf 10134634630)) (node (lf 106115288670369) (lf 9150566957436944203852) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 7010555458514021908492) (lf 1876069) (lf 1876069)) (node (lf 85771235688476) (lf 7305703380186586021930) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 10625612834976808796176) (lf 9150593961442522431532) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 9150639028225121796196) (lf 44535120453701) (lf 44535120453701)) (node (lf 7583957040) (lf 7453340371076686266388) (lf 7583957040) (lf 7583957040)) (node (lf 125353386082376) (lf 8191246185913173721150) (lf 125353386082376) (lf 125353386082376)))) (node (node (node (lf 10000375941) (lf 12080185396) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1117012562409111606) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 7231871349203642138632) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 7453250302382673575962) (lf 3227925) (lf 3227925))) (node (node (lf 3288473613) (lf 119860458373196) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 116554004594760) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 7453151215494289850380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342697) (lf 118757994070048) (lf 3342697) (lf 3342697))) (node (node (lf 120409073901723) (lf 1026906483658915868) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 8412697198885266473044) (lf 15235342531) (lf 15235342531)) (node (lf 16577781927) (lf 8191246158425383026700) (lf 16577781927) (lf 16577781927)) (node (lf 1116987274916986924) (lf 7453340386469849055280) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 12013854883) (lf 954862082686779444) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 7305541231908302716936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 909808495569223700) (lf 1728691) (lf 1728691)) (node (lf 1117009265149542484) (lf 972891881875308612) (lf 1117009265149542484) (lf 1117009265149542484)))) (node (node (node (lf 1188989884648439812) (lf 14227767350) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 91882494649641645491191824) (lf 1035930175722291258) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916693) (lf 7674638242969750470664) (lf 14295916693) (lf 14295916693)) (node (lf 3277089) (lf 7674737332057157451802) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1117012562409111624) (lf 1564735) (lf 1564735)) (node (lf 6510329888) (lf 6493947545257412608012) (lf 6510329888) (lf 6510329888)) (node (lf 1138760) (lf 999907975236206628) (lf 1138760) (lf 1138760))) (node (node (lf 86322065875085) (lf 8486529180390187106332) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 1053962166686400598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181451338) (lf 7305604288900155785236) (lf 7181451338) (lf 7181451338)) (node (lf 116557561364534) (lf 909831590682116158) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 10847144912193109417990) (lf 9371927873127721943092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099844) (lf 8191020976244990836744) (lf 43985633099844) (lf 43985633099844)) (node (lf 2039929) (lf 7305658333195195957270) (lf 2039929) (lf 2039929)) (node (lf 1035951068658057312) (lf 999917878491463760) (lf 1035951068658057312) (lf 1035951068658057312))))) (node (node (node (node (lf 1204357) (lf 1144050654123114616) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 136347495497782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 6493947543058389352456) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 972886381230080022) (lf 3187075) (lf 3187075))) (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170915) (lf 9150539929242110165056) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083914) (lf 8191237149027105013768) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211583) (lf 7231916398394055458848) (lf 3211583) (lf 3211583))) (node (node (lf 117110136283269) (lf 139653010145376) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019871287689374) (lf 8265096220299510841420) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6913024035) (lf 891789696731217932) (lf 6913024035) (lf 6913024035)) (node (lf 16107266160) (lf 8191237165519779430438) (lf 16107266160) (lf 16107266160))) (node (node (lf 12819112095) (lf 8043735273822407524396) (lf 12819112095) (lf 12819112095)) (node (lf 56630151012419) (lf 8855491117547673960538) (lf 56630151012419) (lf 56630151012419)) (node (lf 17114685615) (lf 747678908983590932) (lf 17114685615) (lf 17114685615)) (node (lf 954868679756480523) (lf 114361558171728) (lf 954868679756480523) (lf 954868679756480523)))) (node (node (node (lf 1409359877) (lf 98967589650476) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 1144030862041055286) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 8191075019440519381000) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 7674566195271317061658) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 14227767368) (lf 1302667) (lf 1302667)) (node (lf 34638307680279) (lf 9150620994035402981440) (lf 34638307680279) (lf 34638307680279)) (node (lf 1745101) (lf 999873891047030792) (lf 1745101) (lf 1745101)) (node (lf 3293515) (lf 8191237162221244547104) (lf 3293515) (lf 3293515))) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115221553312) (lf 9150611993433217990732) (lf 106115221553312) (lf 106115221553312)) (node (lf 57181383442468) (lf 909828289194442764) (lf 57181383442468) (lf 57181383442468)) (node (lf 981870486713761803) (lf 936849888971980842) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 123708011454623) (lf 9150666019036560490540) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453641) (lf 9150666050922397696102) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947)) (node (lf 136347495497735) (lf 972891881472655422) (lf 136347495497735) (lf 136347495497735)))) (node (node (node (lf 73735) (lf 119858847760436) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 1117018059967332406) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 972868788104249352) (lf 5839151171) (lf 5839151171)) (node (lf 3277079) (lf 909828290133966874) (lf 3277079) (lf 3277079))) (node (node (lf 5435957257) (lf 128656551526476) (lf 5435957257) (lf 5435957257)) (node (lf 34088820293658) (lf 1035944469373550664) (lf 34088820293658) (lf 34088820293658)) (node (lf 140202833862863) (lf 666609717644263436) (lf 140202833862863) (lf 140202833862863)) (node (lf 3219847) (lf 93465468026916) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539944263818) (lf 918820091662532636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 909804097522712588) (lf 66527500755045) (lf 66527500755045)) (node (lf 918833289358835764) (lf 882802290967740464) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 1017911383730471075) (lf 918833285802065972) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 129206375243971) (lf 8190984947447971807240) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147495) (lf 118757188763668) (lf 8121147495) (lf 8121147495)) (node (lf 128652189450326) (lf 118760409989188) (lf 128652189450326) (lf 128652189450326)))) (node (node (node (lf 106507) (lf 15301640246) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 1144016568389795898) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295802005) (lf 909828288926007304) (lf 14295802005) (lf 14295802005)) (node (lf 3162407) (lf 909811794104107034) (lf 3162407) (lf 3162407))) (node (node (lf 12013756563) (lf 15435874390) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211743) (lf 1117015860944044104) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321433) (lf 7305604284502109274124) (lf 15101321433) (lf 15101321433)) (node (lf 14227767307) (lf 999910174259494948) (lf 14227767307) (lf 14227767307))) (node (node (lf 10805813389) (lf 9150620974244193681436) (lf 10805813389) (lf 10805813389)) (node (lf 125908377247941) (lf 1026943867054456918) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442827) (lf 693635713455046676) (lf 15772442827) (lf 15772442827)) (node (lf 123154631229494) (lf 891820490707484740) (lf 123154631229494) (lf 123154631229494))) (node (node (lf 1035923583015338118) (lf 9150639001836842729524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 675614713312362504) (lf 114912724082885) (lf 114912724082885)) (node (lf 991336) (lf 7453250300183650320406) (lf 991336) (lf 991336)) (lf 1117015862219309152))))) (node (node (node (node (node (lf 286725) (lf 1117018059967332363) (lf 286725) (lf 286725)) (node (lf 12349472934) (lf 105557948629046) (lf 12349472934) (lf 12349472934)) (node (lf 13758931085) (lf 7231799291609604079624) (lf 13758931085) (lf 13758931085)) (node (lf 136905708208312) (lf 936849887629803542) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1269899) (lf 17046683702) (lf 1269899) (lf 1269899)) (node (lf 16174686381) (lf 105558888218688) (lf 16174686381) (lf 16174686381)) (node (lf 136904298930389) (lf 7231979435594699227144) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 936836688792289312) (lf 3326247) (lf 3326247))) (node (node (lf 46732801122323) (lf 125358956118106) (lf 46732801122323) (lf 46732801122323)) (node (lf 96111964126363120197550110) (lf 1144039658134208584) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101272273) (lf 6272613637970259607564) (lf 15101272273) (lf 15101272273)) (node (lf 14630838362) (lf 7453250308979743342630) (lf 14630838362) (lf 14630838362))) (node (node (lf 2214846487) (lf 9150395803058917769260) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 1144039658134208598) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114734827) (lf 7305631310497920057364) (lf 17114734827) (lf 17114734827)) (node (lf 136348770959414) (lf 909835988728627270) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 1008918473160097846) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 7674539163777948139528) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 909809595080851478) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980775231620) (lf 116561118134336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 8265123235300205346880) (lf 1482805) (lf 1482805)) (node (lf 14698504347) (lf 8191246156226359771144) (lf 14698504347) (lf 14698504347)) (node (lf 3195205) (lf 891813892027105312) (lf 3195205) (lf 3195205))) (node (node (lf 954862087519248516) (lf 139653278580836) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356162593) (lf 981896874993303628) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (node (lf 17046757502) (lf 7674755353052736733222) (lf 17046757502) (lf 17046757502))) (node (node (lf 12819095703) (lf 1116987273641639980) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 9150621011627589025888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144046262452601006) (lf 7453277320681902964756) (lf 1144046262452601006) (lf 1144046262452601006)) (node (lf 112159246352456) (lf 7674728344649111994430) (lf 112159246352456) (lf 112159246352456)))) (node (node (node (lf 4630618117) (lf 119858310889516) (lf 4630618117) (lf 4630618117)) (node (lf 11611226252) (lf 128649974693942) (lf 11611226252) (lf 11611226252)) (node (lf 132506252353741) (lf 855758700152127496) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211535) (lf 909811792090529818) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 15435874376) (lf 1695879) (lf 1695879)) (node (lf 531458844581576742) (lf 954875276826345544) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162463) (lf 8191246169420499304480) (lf 3162463) (lf 3162463))) (node (node (lf 85232590831888008332066826) (lf 8855247889082935050268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3615931174303144902723) (lf 9150666036628746534988) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15369781444) (lf 7305793435686459179020) (lf 15369781444) (lf 15369781444)) (node (lf 1116978478823964700) (lf 7453376411968333201450) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 123158188531868) (lf 981883680853508148) (lf 123158188531868) (lf 123158188531868)) (node (lf 57729796874249) (lf 5903588682303826657288) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 7674737328758622568468) (lf 679987) (lf 679987)) (node (lf 1117004867103031372) (lf 999903577860980798) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 1237127) (lf 131953475846196) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 8265006138411358617658) (lf 12819226791) (lf 12819226791)) (node (lf 981901281160872082) (lf 7453250292487068925960) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244315) (lf 8191210137324945391642) (lf 3244315) (lf 3244315))) (node (node (lf 1543675923) (lf 119860995244116) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 125351037157448) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479582) (lf 828744804203675660) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 11543863340) (lf 909831583300042788) (lf 11543863340) (lf 11543863340))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 9150621005030519259220) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 7674521155976508391444) (lf 66528037642341) (lf 66528037642341)) (node (lf 1080962875944468532) (lf 7674755358550294872112) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 10773348923200854310916) (lf 9371900851529957670964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058123378647646346) (lf 6124985639985762959368) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523800631) (lf 8191048005539336503318) (lf 8523800631) (lf 8523800631)) (node (lf 1035947770391609434) (lf 8191291226307494019142) (lf 1035947770391609434) (lf 1035947770391609434))))) (node (node (node (node (lf 548875) (lf 1117019160485757030) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 116553870278710) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 972859992011096072) (lf 5436465223) (lf 5436465223)) (node (lf 8523792446) (lf 8191210135125922136086) (lf 8523792446) (lf 8523792446))) (node (node (lf 24740957921293) (lf 116560715481146) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 918839882871832640) (lf 1466419) (lf 1466419)) (node (lf 16644776148) (lf 972881982243979272) (lf 16644776148) (lf 16644776148)) (node (lf 3260715) (lf 7453232291282698944544) (lf 3260715) (lf 3260715))) (node (node (lf 46732801122309) (lf 136354072559706) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200686117051) (lf 1144040757645852744) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976446263456) (lf 7305631306099873546252) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 15033171979) (lf 936849888703545382) (lf 15033171979) (lf 15033171979))) (node (node (lf 4228112411) (lf 94563771793452) (lf 4228112411) (lf 4228112411)) (node (lf 43435608825923) (lf 1144050653250650198) (lf 43435608825923) (lf 43435608825923)) (node (lf 16175128783) (lf 720657311219318804) (lf 16175128783) (lf 16175128783)) (node (lf 1026922978950807610) (lf 108864000032838) (lf 1026922978950807610) (lf 1026922978950807610)))) (node (node (node (lf 1597579) (lf 119857237147676) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 1144026463994478646) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843434573) (lf 6272613635771236352008) (lf 62127843434573) (lf 62127843434573)) (node (lf 3178761) (lf 720660605190799386) (lf 3178761) (lf 3178761))) (node (node (lf 647185) (lf 125357211287616) (lf 647185) (lf 647185)) (node (lf 3557064724) (lf 9150566950839874437184) (lf 3557064724) (lf 3557064724)) (node (lf 1843419) (lf 8191264170624869285896) (lf 1843419) (lf 1843419)) (node (lf 3260743) (lf 999900283084193824) (lf 3260743) (lf 3260743))) (node (node (lf 84023517546408279781031942) (lf 139653412798566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 8265123241897275113548) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (node (lf 85771235541020) (lf 936839988938145830) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 53328528777233) (lf 8634058105779951190060) (lf 53328528777233) (lf 53328528777233)) (node (lf 126457193447558) (lf 8855473108646722584676) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129454063665) (lf 909828289731313684) (lf 62129454063665) (lf 62129454063665)) (node (lf 9060401224) (lf 7453376422963449479230) (lf 9060401224) (lf 9060401224)))) (node (node (node (lf 9463472261) (lf 139649520484396) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1008926169741606966) (lf 3288719399) (lf 3288719399)) (node (lf 131956429430990) (lf 6272640657369000624136) (lf 131956429430990) (lf 131956429430990)) (node (lf 3326223) (lf 7674593216869081333786) (lf 3326223) (lf 3326223))) (node (node (lf 927837191354269830) (lf 17046683720) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 16711622837) (lf 1035940071326974024) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 7010429357724455305228) (lf 53332690001999) (lf 53332690001999)) (node (lf 3318163) (lf 909815092638990368) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 954848888547246108) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 1053958868151484500) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 7453376395475658784780) (lf 57731273252903) (lf 57731273252903)) (node (lf 864785695783780396) (lf 909820590197129258) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 2886000675) (lf 8265006135112823734324) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 6493884492663606050824) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 7674755343157132083220) (lf 2023603) (lf 2023603)) (node (lf 1080980468130512980) (lf 891820485338775620) (lf 1080980468130512980) (lf 1080980468130512980)))) (node (node (node (lf 1188959098322862084) (lf 12885426230) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62126769446957) (lf 102260353335354) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734747664404) (lf 7231916385199915925512) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178785) (lf 7674728324857902694426) (lf 3178785) (lf 3178785))) (node (node (lf 10134659219) (lf 128657088397396) (lf 10134659219) (lf 10134659219)) (node (lf 104466155389082) (lf 1026940568519524424) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 5903651734897633214476) (lf 1843297) (lf 1843297)) (node (lf 12886007872) (lf 107759119400996) (lf 12886007872) (lf 12886007872))) (node (node (lf 15944663597068) (lf 9150566931048665137180) (lf 15944663597068) (lf 15944663597068)) (node (lf 55531042086981) (lf 1008926169741606998) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 828747003763834900) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 4832280587) (lf 936845486496284720) (lf 4832280587) (lf 4832280587))) (node (node (lf 10846928735012479320070) (lf 8265123228703135580212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 7453151213295266594824) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114800375) (lf 720658410730946582) (lf 17114800375) (lf 17114800375)) (node (lf 1117012563684425818) (lf 999907975907491910) (lf 1117012563684425818) (lf 1117012563684425818))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117021359777448042) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 125351037042742) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 693629111821877256) (lf 6375989319) (lf 6375989319)) (node (lf 17114587327) (lf 882787997316579350) (lf 17114587327) (lf 17114587327))) (node (node (lf 81000834017446539126980612) (lf 125356808634426) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 9371864829330008408128) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 7453367386077380771848) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244337) (lf 7305676353091263610912) (lf 3244337) (lf 3244337))) (node (node (lf 117110136283283) (lf 128657893703776) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866527) (lf 1144046255204073544) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806339) (lf 8191075021639542636556) (lf 6778806339) (lf 6778806339)) (node (lf 15436144742) (lf 7453340380972290916390) (lf 15436144742) (lf 15436144742))) (node (node (lf 6375858207) (lf 1116987273641525292) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 8634112174264247173210) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114685671) (lf 936830091722522644) (lf 17114685671) (lf 17114685671)) (node (lf 1116994971498381370) (lf 111063023288394) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 7158066364012550996100) (lf 131951865233436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1035944469373550646) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 7453205256490795139080) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 7231844337501482516506) (lf 3293449) (lf 3293449))) (node (node (lf 647199) (lf 136352327729216) (lf 647199) (lf 647199)) (node (lf 12148162708) (lf 8634103152771341254720) (lf 12148162708) (lf 12148162708)) (node (lf 1843413) (lf 936823496263729160) (lf 1843413) (lf 1843413)) (node (lf 3195211) (lf 7305793446681575456800) (lf 3195211) (lf 3195211))) (node (node (lf 10604437638) (lf 136355548954736) (lf 10604437638) (lf 10604437638)) (node (lf 106115624272048) (lf 9371927886321861476428) (lf 106115624272048) (lf 106115624272048)) (node (lf 55531981545509) (lf 7453277316283856453644) (lf 55531981545509) (lf 55531981545509)) (node (lf 85767678558219) (lf 7453277332776530870314) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 10625756950164884652048) (lf 9371954890327439704108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259987013) (lf 9150666049822886068324) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129386946608) (lf 7674701299961603538964) (lf 62129386946608) (lf 62129386946608)) (node (lf 125351037042699) (lf 891817186803892286) (lf 125351037042699) (lf 125351037042699)))) (node (node (node (lf 13221601413) (lf 112162266251316) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1144034160575987766) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 7305658325498614562824) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 7010555466210603302938) (lf 3277077) (lf 3277077))) (node (node (lf 5435957261) (lf 123158993305676) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 981901273039798344) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 7674512144379207122956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3285391) (lf 999887085186564128) (lf 3285391) (lf 3285391))) (node (node (lf 120409073868947) (lf 1035913683047874588) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 8486484175180238897236) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 891789699013197836) (lf 15503777959) (lf 15503777959)) (node (lf 98965375074356) (lf 7305793455477668479024) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 15235080355) (lf 981883680853655604) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 7453115184498247565320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135255098540210) (lf 972891878654083092) (lf 135255098540210) (lf 135255098540210)) (node (lf 119856096297046) (lf 8191291225207982391364) (lf 119856096297046) (lf 119856096297046)))) (node (node (node (lf 1188989885118226438) (lf 704566) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11216124835161333678096) (lf 1053944574500208698) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564368581) (lf 855785093397463048) (lf 14564368581) (lf 14564368581)) (node (lf 3195173) (lf 891797395594592282) (lf 3195173) (lf 3195173))) (node (node (lf 10403111059) (lf 14630469718) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 1144034160575987784) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332622835744) (lf 828747003226963980) (lf 53332622835744) (lf 53332622835744)) (node (lf 13691314252) (lf 108858631045156) (lf 13691314252) (lf 13691314252))) (node (node (lf 10537361557) (lf 8634103132980131954716) (lf 10537361557) (lf 10537361557)) (node (lf 97926681115943860034904068) (lf 1080983764853276758) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181451306) (lf 7453178241490100633620) (lf 7181451306) (lf 7181451306)) (node (lf 5771804683) (lf 936853188446388286) (lf 5771804683) (lf 5771804683))) (node (node (lf 88859811120685952352403462) (lf 9150593965840568942644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633099788) (lf 666607518621007880) (lf 43985633099788) (lf 43985633099788)) (node (lf 8121139304) (lf 7453232285785140805654) (lf 8121139304) (lf 8121139304)) (node (lf 1117015860944044039) (lf 118761215295568) (lf 1117015860944044039) (lf 1117015860944044039))))) (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 139646433034294) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712335) (lf 7010456377123196321800) (lf 1712335) (lf 1712335)) (node (lf 3195139) (lf 8191246163922941165590) (lf 3195139) (lf 3195139))) (node (node (lf 774704907278172292) (lf 136351925076026) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 981890277923536960) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083866) (lf 882780300735184904) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277119) (lf 7305703374689027883040) (lf 3277119) (lf 3277119))) (node (node (lf 810733704834072708) (lf 126459138850916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9371810785588751483038) (lf 8486457149184428113996) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7181459523) (lf 909804095509135372) (lf 7181459523) (lf 7181459523)) (node (lf 16643981319) (lf 7453376409769309945894) (lf 16643981319) (lf 16643981319))) (node (node (lf 14966595743) (lf 8265096202707324796972) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 9150639022727563657306) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114652879) (lf 6494019607249497178132) (lf 17114652879) (lf 17114652879)) (node (lf 1026926277485690944) (lf 14497022056) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 2483101701) (lf 105564659515436) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 119852807929910) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 720650714149552136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244301) (lf 972865490777276442) (lf 3244301) (lf 3244301))) (node (node (lf 1433739) (lf 704584) (lf 1433739) (lf 1433739)) (node (lf 30239992635415) (lf 9150639008433912496192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745053) (lf 5534689831825006821388) (lf 1745053) (lf 1745053)) (node (lf 3342667) (lf 882793494874718240) (lf 3342667) (lf 3342667))) (node (node (lf 32437673615379) (lf 774704903586414620) (lf 32437673615379) (lf 32437673615379)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 55531914428452) (lf 101164465848332) (lf 55531914428452) (lf 55531914428452)) (node (lf 1008892087498440732) (lf 101166479114282) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 105563922088092) (lf 98960878780468) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729259986953) (lf 9150666053121420951658) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 972885281584218132) (lf 974931) (lf 974931)) (node (lf 136347495497739) (lf 8191291221909447508030) (lf 136347495497739) (lf 136347495497739)))) (node (node (node (lf 188423) (lf 123157382692916) (lf 188423) (lf 188423)) (node (lf 1450159) (lf 1117021358502264886) (lf 1450159) (lf 1450159)) (node (lf 6107586627) (lf 8191102041038283653128) (lf 6107586627) (lf 6107586627)) (node (lf 3293463) (lf 999900282681540634) (lf 3293463) (lf 3293463))) (node (node (lf 3288604689) (lf 131955086458956) (lf 3288604689) (lf 3288604689)) (node (lf 34088820228122) (lf 1053958868151468104) (lf 34088820228122) (lf 34088820228122)) (node (lf 140202833862815) (lf 5682272791614206427148) (lf 140202833862815) (lf 140202833862815)) (node (lf 1105931) (lf 855780690384781348) (lf 1105931) (lf 1105931))) (node (node (lf 8043618172539877081226) (lf 8265060165114212745244) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 42336097181763) (lf 9371927890719907987540) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273498697) (lf 936825695286984716) (lf 57731273498697) (lf 57731273498697)) (node (lf 981883684142137396) (lf 7453376415266868084784) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 29140078338083) (lf 8265060178308352278580) (lf 29140078338083) (lf 29140078338083)) (node (lf 129206509461699) (lf 630578721601978376) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147479) (lf 999880488116797460) (lf 8121147479) (lf 8121147479)) (node (lf 136348770959446) (lf 999906876395864132) (lf 136348770959446) (lf 136348770959446)))) (node (node (node (lf 221195) (lf 15435874358) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 8043735281518988918842) (lf 12953460911) (lf 12953460911)) (node (lf 972894631594852500) (lf 936849886690279432) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211559) (lf 936833391868379162) (lf 3211559) (lf 3211559))) (node (node (lf 14161240211) (lf 15704342614) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 1035953265466703944) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321425) (lf 7453178237092054122508) (lf 15101321425) (lf 15101321425)) (node (lf 14228217940) (lf 111057654333476) (lf 14228217940) (lf 14228217940))) (node (node (lf 10537312397) (lf 9150638988642703196188) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182341) (lf 1080987063388209238) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442795) (lf 6272613642368306118676) (lf 15772442795) (lf 15772442795)) (node (lf 125353654517814) (lf 909834889216999492) (lf 125353654517814) (lf 125353654517814))) (node (node (lf 12416589991) (lf 9371999930721760002100) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 6124994647185017716744) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775325369) (lf 7010555464011580047382) (lf 136905775325369) (lf 136905775325369)) (lf 1144037459983581280))))) (node (node (node (node (node (lf 548869) (lf 1117018061242564708) (lf 548869) (lf 548869)) (node (lf 11812520072) (lf 1008911876090232886) (lf 11812520072) (lf 11812520072)) (node (lf 936861435992506508) (lf 7305586267904576503816) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16711876792) (lf 118759605059606) (lf 16711876792) (lf 16711876792))) (node (node (lf 1400971) (lf 105565599039546) (lf 1400971) (lf 1400971)) (node (lf 132504104607917) (lf 981890277923422272) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007636) (lf 7305766411889671651336) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162411) (lf 87967909838880) (lf 3162411) (lf 3162411))) (node (node (lf 29139004465157) (lf 126458467762266) (lf 29139004465157) (lf 29139004465157)) (node (lf 96114251527134608856825886) (lf 1053968763756265544) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101272225) (lf 828750301761896460) (lf 15101272225) (lf 15101272225)) (node (lf 14630469643) (lf 7453277330577507614758) (lf 14630469643) (lf 14630469643))) (node (node (lf 4228128799) (lf 94562832269356) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 1053968763756265558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175161551) (lf 7453205263087864905748) (lf 16175161551) (lf 16175161551)) (node (lf 864793392365174842) (lf 936857586492899398) (lf 864793392365174842) (lf 864793392365174842)))) (node (node (node (lf 1597575) (lf 10469572636) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 1035940071326974006) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695943) (lf 8191047997842755108872) (lf 1695943) (lf 1695943)) (node (lf 3293443) (lf 936831192845123606) (lf 3293443) (lf 3293443))) (node (node (lf 139275) (lf 12885606464) (lf 139275) (lf 139275)) (node (lf 29140480991253) (lf 8412697187890150195264) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 891787499989942280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162439) (lf 909828290536620064) (lf 3162439) (lf 3162439))) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (node (lf 4362584112) (lf 1008918473160179788) (lf 4362584112) (lf 4362584112)) (node (lf 15369789603) (lf 6494019602851450667020) (lf 15369789603) (lf 15369789603)) (node (lf 17046790270) (lf 972888581327110182) (lf 17046790270) (lf 17046790270))) (node (node (lf 14966579351) (lf 1144008871808516140) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 9150639026026098540640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144046262184165550) (lf 7674638249566820237332) (lf 1144046262184165550) (lf 1144046262184165550)) (node (lf 112159514787912) (lf 972885284402790462) (lf 112159514787912) (lf 112159514787912)))) (node (node (node (lf 2483200005) (lf 123156845821996) (lf 2483200005) (lf 2483200005)) (node (lf 11812577420) (lf 131948912230454) (lf 11812577420) (lf 11812577420)) (node (lf 123159329751244) (lf 891787497707962376) (lf 123159329751244) (lf 123159329751244)) (node (lf 3244303) (lf 936833390257405978) (lf 3244303) (lf 3244303))) (node (node (lf 1433759) (lf 15704342600) (lf 1433759) (lf 1433759)) (node (lf 531458844581576726) (lf 112155958018120) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332690034767) (lf 6272559594774731063308) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211615) (lf 891800694129475616) (lf 3211615) (lf 3211615))) (node (node (lf 85232590957989897477251082) (lf 85766739247132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 9372062994310682837068) (lf 13356277955) (lf 13356277955)) (node (lf 15369781444) (lf 7453367388276404027404) (lf 15369781444) (lf 15369781444)) (node (lf 1144000076588236828) (lf 7674737340853250474026) (lf 1144000076588236828) (lf 1144000076588236828))) (node (node (lf 1335331) (lf 1008905279020384308) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 630578717038575624) (lf 50033081294923) (lf 50033081294923)) (node (lf 64877763379250) (lf 972886381095862292) (lf 64877763379250) (lf 64877763379250)) (node (lf 981901276328181844) (lf 7674737355146901635140) (lf 981901276328181844) (lf 981901276328181844)))) (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (node (lf 1433767) (lf 9150449853951027707962) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 7674611221371986198536) (lf 1744981) (lf 1744981)) (node (lf 3277083) (lf 855768598575562778) (lf 3277083) (lf 3277083))) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 131948912230472) (lf 102816351084699) (lf 102816351084699)) (node (lf 9371954918371161129118) (lf 7305586270103599759372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 12080734260) (lf 891820483057057828) (lf 12080734260) (lf 12080734260))) (node (node (lf 18143888187405) (lf 1116978477548617756) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 9371981933915436531796) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 675621314945531924) (lf 62129454227529) (lf 62129454227529)) (node (lf 1116991672963498036) (lf 972888581998198832) (lf 1116991672963498036) (lf 1116991672963498036))) (node (node (lf 10773348927598900822020) (lf 981883680853770292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478159274122) (lf 828743704423596040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 828750302432985110) (lf 7986798679) (lf 7986798679)) (node (lf 1080983766665396314) (lf 936857581124190278) (lf 1080983766665396314) (lf 1080983766665396314))))) (node (node (node (node (lf 286739) (lf 1117019160754192486) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 5771952182) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376005711) (lf 8191029983444245594120) (lf 6376005711) (lf 6376005711)) (node (lf 69826907979838) (lf 7305793441184017317910) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 42334217805837) (lf 12482953274) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 8412634137495366893632) (lf 3691421747) (lf 3691421747)) (node (lf 16644833497) (lf 8191210127429340741640) (lf 16644833497) (lf 16644833497)) (node (lf 3309867) (lf 7674593220167616217120) (lf 3309867) (lf 3309867))) (node (node (lf 10182836931262867980292) (lf 139652607492186) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117039) (lf 1080992560946430024) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 7453205258689818394636) (lf 1859683) (lf 1859683)) (node (lf 15033524320) (lf 118759605190694) (lf 15033524320) (lf 15033524320))) (node (node (lf 6375596059) (lf 1008900880973873196) (lf 6375596059) (lf 6375596059)) (node (lf 47833655337027) (lf 8634085152666482901082) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175128751) (lf 765693303332306964) (lf 16175128751) (lf 16175128751)) (node (lf 1035930178205564986) (lf 936859785516154954) (lf 1035930178205564986) (lf 1035930178205564986)))) (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 116554004594742) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 6493974564656153624584) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211529) (lf 6272613645666841002010) (lf 3211529) (lf 3211529))) (node (node (lf 385035) (lf 126456722931776) (lf 385035) (lf 385035)) (node (lf 101716973740181) (lf 9371927879724791709760) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794261) (lf 909801898499457032) (lf 1794261) (lf 1794261)) (node (lf 3293511) (lf 101165808025632) (lf 3293511) (lf 3293511))) (node (node (lf 86871553228934) (lf 131957099724906) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691389089) (lf 8486484170782192386124) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772442819) (lf 7674611223571009454092) (lf 15772442819) (lf 15772442819)) (node (lf 837755301926486044) (lf 999890383721447462) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 53330676293661) (lf 9150566939844758159404) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457663250566) (lf 9150621013826612281444) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584153680) (lf 936849887495585812) (lf 7584153680) (lf 7584153680)) (node (lf 119855827861576) (lf 7674737351848366751806) (lf 119855827861576) (lf 119855827861576)))) (node (node (node (lf 10000343173) (lf 12080037940) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 1035947767908483126) (lf 4228259887) (lf 4228259887)) (node (lf 131956429430988) (lf 6494001586253917896712) (lf 131956429430988) (lf 131956429430988)) (node (lf 3178773) (lf 6494019610548032061466) (lf 3178773) (lf 3178773))) (node (node (lf 1140957193) (lf 116561923440716) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 1053954470104891464) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 7231790286609372577804) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342687) (lf 8191291205416773091360) (lf 3342687) (lf 3342687))) (node (node (lf 102815008776339) (lf 981870486714122268) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 1144030862041071700) (lf 13624729795) (lf 13624729795)) (node (lf 531481937547378758) (lf 7674737324360576057356) (lf 531481937547378758) (lf 531481937547378758)) (node (lf 1035922481624170540) (lf 7231979457584931782704) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 6644129827) (lf 8633941016587685855284) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 7010393326728413020168) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 972888580119150612) (lf 1859795) (lf 1859795)) (node (lf 1117009263874179079) (lf 7674755369545411149892) (lf 1117009263874179079) (lf 1117009263874179079)))) (node (node (node (lf 9740205138888510980100) (lf 589878) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 981886979388538938) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704810516) (lf 7305703361494888349704) (lf 5704810516) (lf 5704810516)) (node (lf 3211553) (lf 882790196339834906) (lf 3211553) (lf 3211553))) (node (node (lf 10403094675) (lf 131955623329876) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 1035947767908483144) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 693631310845132812) (lf 53332689952801) (lf 53332689952801)) (node (lf 12885426187) (lf 909835981346619428) (lf 12885426187) (lf 12885426187))) (node (node (lf 17594132365324) (lf 8855446047466539712540) (lf 17594132365324) (lf 17594132365324)) (node (lf 46734412128261) (lf 1026940568519524438) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860028488) (lf 7010456383720266088468) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 9328721974) (lf 882809992917844030) (lf 9328721974) (lf 9328721974))) (node (node (lf 10847144907794593103878) (lf 8486484157588052852788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 7674512142180183867400) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 909809593067274262) (lf 16712130791) (lf 16712130791)) (node (lf 1144034161448697946) (lf 936859780147445834) (lf 1144034161448697946) (lf 1144034161448697946))))) (node (node (node (node (lf 1106053) (lf 1144042957541720170) (lf 1106053) (lf 1106053)) (node (lf 58827831861283) (lf 126450682888246) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 6125012661583527231496) (lf 14027448523) (lf 14027448523)) (node (lf 140204243140798) (lf 7453376400973216923670) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 95118293049477) (lf 126456320278586) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 8043735284817523802176) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 7674728314962298044424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 7453250305681208459296) (lf 3309873) (lf 3309873))) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (node (lf 864796144299262110) (lf 1144050653250650184) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 720652913172807692) (lf 7181492323) (lf 7181492323)) (node (lf 15436177510) (lf 7305793449980110340134) (lf 15436177510) (lf 15436177510))) (node (node (lf 10805829787) (lf 7822338316140471222316) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 9150621008329054142554) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475599) (lf 7453232284685629177876) (lf 15772475599) (lf 15772475599)) (node (lf 1144016569262653498) (lf 118761215950928) (lf 1144016569262653498) (lf 1144016569262653498)))) (node (node (node (lf 1089541) (lf 136349911810076) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1053958868151468086) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 7674566185375712411656) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326217) (lf 7305631313796454940698) (lf 3326217) (lf 3326217))) (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (node (lf 12349513876) (lf 9150611986836148224064) (lf 12349513876) (lf 12349513876)) (node (lf 1843405) (lf 999917873659625480) (lf 1843405) (lf 1843405)) (node (lf 3244363) (lf 7453367399271520305184) (lf 3244363) (lf 3244363))) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 9150593979034708475980) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731139018789) (lf 792710507210866700) (lf 57731139018789) (lf 57731139018789)) (node (lf 85771235803164) (lf 792726999885283370) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 10625756967207516225552) (lf 9150611975841031946284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 40136939708425) (lf 9372063007504822370404) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174948529) (lf 7305793440084505690132) (lf 16174948529) (lf 16174948529)) (node (lf 126452897726536) (lf 7674755366246876266558) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 1117015860944044086) (lf 11879702699) (lf 11879702699)) (node (lf 5704933395) (lf 7453232278088559411208) (lf 5704933395) (lf 5704933395)) (node (lf 3162391) (lf 7453277323980437848090) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 125358016593996) (lf 2214731785) (lf 2214731785)) (node (lf 32439015923739) (lf 1008922871206674504) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424395685918) (lf 972858892767887372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3252619) (lf 909818389160312868) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 1116978477548503068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 8634058127770183745620) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 7674755338759085572108) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 98960878764039) (lf 7453367408067613327408) (lf 98960878764039) (lf 98960878764039))) (node (node (lf 12013887651) (lf 1026919677798449204) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 7674476113383164837896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 8191291198819703324692) (lf 2023543) (lf 2023543)) (node (lf 123154362794070) (lf 936856481612562500) (lf 123154362794070) (lf 123154362794070)))) (node (node (node (lf 9195012228) (lf 14630469686) (lf 9195012228) (lf 9195012228)) (node (lf 11216124835161333661712) (lf 1080966172667084858) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14564368533) (lf 882806691161735176) (lf 14564368533) (lf 14564368533)) (node (lf 3227941) (lf 7674755346455666966554) (lf 3227941) (lf 3227941))) (node (node (lf 12013723795) (lf 15033172054) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 1026943867054456904) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332622835744) (lf 7010456379322219577356) (lf 53332622835744) (lf 53332622835744)) (node (lf 13691347020) (lf 936859778536783908) (lf 13691347020) (lf 13691347020))) (node (node (lf 88521223348365) (lf 8855464061865049227292) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 1117012562409111638) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181254698) (lf 7674539170375017906196) (lf 7181254698) (lf 7181254698)) (node (lf 9328836662) (lf 118760007991358) (lf 9328836662) (lf 9328836662))) (node (node (lf 15503515811) (lf 9371954894725486215220) (lf 15503515811) (lf 15503515811)) (node (lf 42336164282380) (lf 5682272789415183171592) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139304) (lf 747680008495218710) (lf 8121139304) (lf 8121139304)) (node (lf 1117015861950873696) (lf 999913473465630800) (lf 1117015861950873696) (lf 1117015861950873696))))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 954875276826345526) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893198023) (lf 7231817306008113594376) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 891795196571336726) (lf 3219847) (lf 3219847))) (node (node (lf 918820095354028164) (lf 139650460008506) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550824099) (lf 1008911876090413120) (lf 12550824099) (lf 12550824099)) (node (lf 51683154018330) (lf 7453376393276635529224) (lf 51683154018330) (lf 51683154018330)) (node (lf 3309887) (lf 7453277327278972731424) (lf 3309887) (lf 3309887))) (node (node (lf 954848892909928580) (lf 128658162139236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1144019871287591070) (lf 8634031101774372962380) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7181459491) (lf 76972793561100) (lf 7181459491) (lf 7181459491)) (node (lf 16644104312) (lf 7674737338654227218470) (lf 16644104312) (lf 16644104312))) (node (node (lf 10671579287) (lf 9150539918246993887276) (lf 10671579287) (lf 10671579287)) (node (lf 56630687948871) (lf 9371999951612480929882) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144046262452797646) (lf 7453250299084138692628) (lf 1144046262452797646) (lf 1144046262452797646)) (node (lf 1035933476740448320) (lf 122058139566174) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 4630585349) (lf 11543314476) (lf 4630585349) (lf 4630585349)) (node (lf 11812577450) (lf 123151745466422) (lf 11812577450) (lf 11812577450)) (node (lf 101553901350691461164236816) (lf 747672307484622856) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3260685) (lf 720660609754202138) (lf 3260685) (lf 3260685))) (node (node (lf 1695883) (lf 14630469704) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 9371999937318829768768) (lf 34638307581975) (lf 34638307581975)) (node (lf 1679517) (lf 5682263784414951669772) (lf 1679517) (lf 1679517)) (node (lf 3178833) (lf 7453376406470775062560) (lf 3178833) (lf 3178833))) (node (node (lf 50031738740763) (lf 8412490002516081475612) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 9371981929517390020684) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 7231979437793722482700) (lf 57181383196708) (lf 57181383196708)) (node (lf 1008892084880637963) (lf 7231979454286396899370) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 123156108132508) (lf 918833285130797108) (lf 123156108132508) (lf 123156108132508)) (node (lf 57729796874309) (lf 5460866824533992112136) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 8191237155624174780436) (lf 974899) (lf 974899)) (node (lf 136348770959432) (lf 936853183077679166) (lf 136348770959432) (lf 136348770959432)))) (node (node (node (lf 319495) (lf 125356405981236) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 1144042956669141046) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 6494019600652427411464) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 7305766421785276301338) (lf 3326231) (lf 3326231))) (node (node (lf 5436088337) (lf 136353133035596) (lf 5436088337) (lf 5436088337)) (node (lf 32438948806682) (lf 1080980466318344264) (lf 32438948806682) (lf 32438948806682)) (node (lf 140202699612319) (lf 5903633720499123699724) (lf 140202699612319) (lf 140202699612319)) (node (lf 10470088732) (lf 909823886718533668) (lf 10470088732) (lf 10470088732))) (node (node (lf 1286173) (lf 8855355975473992138780) (lf 1286173) (lf 1286173)) (node (lf 46734412128323) (lf 8634085149367948017748) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642343) (lf 999876090070286348) (lf 66528037642343) (lf 66528037642343)) (node (lf 1026919680415924276) (lf 7674737344151785357360) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 29140078338053) (lf 9150503893848021368884) (lf 29140078338053) (lf 29140078338053)) (node (lf 8043708269824413548682) (lf 5534689829625983565832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 7010456384819777716246) (lf 8121147447) (lf 8121147447)) (node (lf 139647305891926) (lf 972888583474593862) (lf 139647305891926) (lf 139647305891926)))) (node (node (node (lf 352267) (lf 15704342582) (lf 352267) (lf 352267)) (node (lf 16174686383) (lf 9371954898024021098554) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 118759604944904) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227943) (lf 882793492458536992) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 16643981398) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 1053967664244621384) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179345) (lf 7674539165976971395084) (lf 123710025179345) (lf 123710025179345)) (node (lf 1106006) (lf 114356189265956) (lf 1106006) (lf 1106006))) (node (node (lf 720662262378037388) (lf 9150666010240467468316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276964839618) (lf 1117015860944044118) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772246187) (lf 828750302298767380) (lf 15772246187) (lf 15772246187)) (node (lf 126453166161974) (lf 936856486981271620) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 12416508041) (lf 102259413696566) (lf 12416508041) (lf 12416508041)) (node (lf 14027432133) (lf 6272568599774962565128) (lf 14027432133) (lf 14027432133)) (node (lf 16712122584) (lf 7453277321781414592534) (lf 16712122584) (lf 16712122584)) (lf 1035953267681312868))))))
set_option maxRecDepth 524288 in
private def p26283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7348b0c2210d161b5c33f9060a2bb09540c6915ba2ba37ea8acc4d3098a29621c6cf151ea639847a08c891c16350c02f824d00fa073406c818b01d200e411b821b215e1a2c344868f0a961b5c36d86cd0c4218c432286930c82005403880b904e202541ae838d085f10bc7d18fad20363eda855d15b215643567258e5719fa394c02f825500f608dc86a50aba2b601f40c69159031a01f412a90ab1e6a37fc16a81cd01d205248afd0e3044143be280819d09d142ae12a818d215603a4877915d98ca036483650ef84aa017c0c6807d05aa43ba855c25500be01f46fd8ce905aa418411b90ab0439456e8ad8e4b057e37828adc07d031a455c8accf071e0a37d4692824f05aa03a411b8149043a438e8718666a2af01f402f8255057e37fc6048dfb19d2036416a81cd0072088434586d70c6201b234fc6cd0d3d43be830814921de1a0a8aacf0b22a70afc70146bd8d421af28a8c6d90cc140de8308213206d453e03d80d30476010c048514d8dae1b6c33b867f0d2607940f7914b8ab209c286ec01521ba1a0a8a4c0e50251451e0cc812ea28b0664066514380a2404a8a0c2630b51126624c85c6a27f017c0f7513d81c2103c05c46498c9202e287bc05f21ed44ee20c80cca273106c066513784fe033232ac6d50ca91a9e353862ca26b41d4354513382be06f2898c23304dd44be002806ca113422405c512d84a2418235ac6db0d6944ae043825701990f8e04483e28c87016c05c86430db218b4038800520c544a619981bca11702e4845812a87cf02241f35123831a01f48915127883613aa892c2bf20d9448e07482bf21714486110800f0285447e2f585c6a23b00e404a511ba1761a2a88cc0d90822188a88bc40b00b60d0c1dd83a28c9b193405c51158172190c36c862d00e1444e27784d4a223016c095510581764412887c2f50365188e1de805b0c45443616082bb0b8d442e32180b8a2130a2419c5063a0c607ba880c05b2201441e85d8694a20b100404f510380b601d2880c03d00d943fe06b824d20d9417e02d905ea1fb016c01f83c300dd43ee1928274a1f313bc21e506d80b6425c366868303da003c002906ca12f016c31a865d212d422684481f28d3b1b5434e50f781d2062c03f82d5057e050c87490f5a11a1992838c015017241c430e50f38d9a1a3a878c25d0b51431e07690c68d631a8435850ef8d9a19a2876c645017141ce16a80b920e6050a875d0bd036543a6074812884330b5410c50e788b2131424e50e580fe0862871c6d50d19438604890df8d1e1b3432048ed90c623b40858832a1bb1b3431350dba11a1a2a86cc64b0171435e14882aaa06b1a1c81a826ea1ab0734856d0ad20c1434e2f190d1899e183a867c55b0bed433614b830305b5432e14882daa1931074066505d81764172863c065034a04ba862c32f0379430e14882a8a1831b6434350bf8dae19fa85ec67121771b5c31850b180be42c285cc05d0172422c09650b78a16070a85ac689212209c2859c04f202542c601d806c8c771b6c31d50af80fe017c0e690a1215b086c855c67d21531b6c3445089a11219fa853c05f214142160c181630172024c32186d90c711aae069823b04e118a6041804d0139186e33d86830c3618a431686af2109191e32380b88c4702e432186470c36188c31686ab210b421403850a58dae1aaa851c6830d9a1aba850c1cd03dd427e0d2909d80ca04d284dc177037942661a1847f074d425e036800302514256048826f212718ec848c6db0d25423e04484170199421e84380b8a11b1b5c32c508b8cb2422636b8646a10f192481881288d2f18a434b5085800e0e8a841c08302ee4172840c6d90cad187e02e861ea0ff017401e80d720bf01b405c905f0c5941f636a8666a06f40dc137507b84ca0c82834d0690cf541e60c58128a0ef1b6433d50758db6198a353c6d90d4d41ce33190718db61912336c66d0369056e042815a8c3f03a405c86430c8a191c30d861f0c4619b43318659036a0514262812aa0df03b4097465b8cb61b54340506d825201b4835c65720d31b6431646518db61942833c6290d0541962898572a0c71a0c05c86290c9541860e681eca0bf1b64321505d80a6027218dc5e10c190576042815c863317642fb41d58636031c18c41d383a607542ea505b8bda41661678600a0af176c2b185f4a0ab09ac193505388a211aa828c5e7072e120a827c5e50c1d41360d78328a0970bac176829f04550a0614080cca0930764131822aa08f097c11550458b92410e24285fea0831144234503f803600c41c0503d861a0baa81dc2c9056140e665883b9194540de33d90358db21a4234cc6d90d3140ce06481be875301a41d450318daa196a817c299056140b6034841f075140ae03485ff0bde0ec2814c1990379409e2dc825d204b10a40665023883640860ce84e28c0b17bc302501f833206fa362c6d90d89407620d844ca02302241a49010a0371064272c069068e0eaa270c4e50192138280cc4190899405e0ce85030836139a80ac06308320eaa809c06300ed40461fd841707bd403e20c83a8a01b0f3424d4577879a15da805c3cd094140262aa8ffea00f03f40ac50058bbe17e2230c45f08c200d2801c5f90b7e0aa22dac26d0b69400614b82f505b13ffe0e8825f03f53ff6262845909353fee2198437166d) (q (ReplayFast.packedGroup 6 0x2e60c6842d026602e4632406da1d601b2099c24f00ca07348118132885b01f41278f0518ae3a3469282d501b2058c01c8237085919fe5f6816517a919160cc812f80ca41ba038c07500e2395c7838f3500fa063416a8255039a088434786cd0cd204bc318ce9f075603b46d243ab80fa039c0b08142825f01940cc812f0036038c84a407180ee01d40388e531e0a31940c6813501733a5c19280b9060f367c076c0ed0583019409940b981b2058487590b080e301dc03a90e100ca44740388c23017244846ba40b981b2073403f824f216218b436c8687058101c6032807122420c1a038c24f00fe073416a82210d121b6c322868b0dae19fc3188621031a017c073864b02c230d406c803b0172428400a80710812152c19e839107563afa183c24f00fe073416a82210d121b6c34d86930c8a1a2c36b867f031a017c0328bed1b0e036419280b9214243ec18384090a9616ac30485a7018e407c097511d849e019462b8e4b1d1a03640c682d5064a44746cb912181da04ca88ec1610cae06ca874c0d921614256041864b02be4252870c13500e942b60419095813e12dc0df501f81c6006c16a807f049e020c110864b0d12057c36d809d0d2644c203bc07500ee395c7838f3500fa063416a8255039a088434786cd0cd21a0c69a81ef0cc63a7c0688163203e08e476f466380ca451a0f7c07d01c603b40a181651b4901de03a824f03de198c729807d026a3a5c06e83250d0634b40b18077006e425411d8ed8a12f017c345914d0d11198e127807f039a04d4341866319fa38e411b909184361a2436d86930d21408e07180ed0c96403e807816302c2334a807cd0f02ca361a331c1cd0cc6093c03f82d504421a2436d86930d161b5c33b86911a1e034c80f8165201e013c6c3501f80fe0b54110868f0d9a1904325800301211a461278690a01f057c68781651b0e03b408e82a51d06010c0f14f279d4e05846d6469181ba0c941374683809a01de03280768ccf086c344868f0db61b34349864104de024419191328cc708dc11a8d1c826b01940cc81348c9701fc0c682d522be050a0f7c24f1e0a392c0c682d503de3a3419280dd05aa093c325465989de3ca232bc07f0ce619bc36a86db0d1a198c890464b80fe3b5c0e58235206a088224ad0910d1107be03f8065033204bc014801b01c603b46cb81ef1a4a034c11b804102ca10b6870821c83df07bc80f84b7013d07be03f81ee80eb01d42168f151ea63d0473081cf1a863b94126807d039a08dc10d86890db61a4c34586d70cee034c02190af04e207942ac8fb8885b10b472b8f071e6a37fc03e82d504aa0734110868b085f1b5c32c82ba885b093c0e7842f092a394c6fd8d2d00fa063407482bf1db2034c02f8063039208ec02181ed0d0619ec36686d90c96189c320865d0d2202e400a8095025a09c419e8399085a3d148078f48892b093c03f81cd092a378467482d504421a2c34486d70db619dc33f8693046e034c0e6805f1bde010c850827103ca15647124495857e073403f805f049e125467e82372159125615f81cd00fe017c12782d522c110be1278f051c9637d4692807f031a0b540748237043a1a3c3668669028605948598d968583086c11a8e448577063402f82bf21d109ce281902283df057c0a186670daa1a3488e41cf809a404a03ac1cf1e2a3d4c7308f411912382c0c580d9039a01f4126805f03de42bc10d854b0d161a2436b86db0c621914349806d00ea02e4138803f072a10ba0f7c2351dc9073e0f78f071e0a315c7258df5049e01fc16a805b01b20634074865705820aec139814909263c9c7468325039e3ca424a86890db619bc34d81b7060e13b430484e0892b093c89741cf81d201fc24a90970442073c2e34f278926036402d807f049e44bc34486db0c8a44f405c8f2908123c9c810513d8d121b6c322868b0dae19648b5512f80fe447611090d583963b5a84bc68b0d121b5c36d86590c8a4572139c0d900b60b5403f824f0cca199c36b86d50c621a341394e2380b601b232bc18d01b2016c16a824f21d2195c36c862d00b601fc84b86cd0d1e09ce897822083df09cc02f825521aa0afc6f08dff181237ec03e818d01b20b540e682210d161a2434786d70db61b34318867f0c8a1a4c33481ef0a964474711913d1bd60c9413782351bdd44f60c6819d227a0c8c0de807d02be05dc0a180e71ac544f606c825504de08cc84190b11ac5447606c80b9227a10547108e172036384401f80710786389286ac25521aa308c72b8de101b2064483650d584aa017c03e9163031a09548ad8f34a157067428081be871b17242c04273871a42ac24990d522ae3c1c7828c571c9637d4692824f00fe0b5402d80d9031a03a401c8237043a1a2c344868f0dae1b6c36686590c8a1a4c34d864101724474048815f02c63a348b58f2904e60c8c0e28f278a023c9a139c24f060e09cc304842d202e3c928b5c0d900b6093c8aec0b909a204aa8abc2bf22ae378286ac38d21aa0e3403e818d22ba3c1c7828c571bea349412782d500b608dc10e868b0dae196487451698a0207128aec18d00fa017c12a915d18e23cd46ff8d3505aa073407480cf0072088434586890dae1b6c310867f0c8a00540fa80b922cf0cf41cd854b081245967ae83b180d20ec28aec25500be01f48ae916385aa) (ReplayFast.packedGroup 6 0x2e43339157040d01d6204840f081a32b464f81a900d201d2266c4cd098e04ac87a8144a293060c34690a920fa19cc8768145036a102424984c709da32b489dc1a909c537462048dcd081e37440d48074a15b427c6044667839a092c333821b046a42b232ac6550c4942b611990ad1891448e891809ca15b01348a4466781ba060c02f824b00fe1a34854907d0ce643b40e78bed02c2039c1d581b5028a06cc16984c7195a0c8c30a81d4817310b40e6807f00e20bcc05c80d92276199c85651839c4600e469d5181839a4304890c2211ab30b4c18b4d57878a35642858d56a16b03640e6824b0da6086c85a868b0ac244828b7c54b07623532333c42d039a02e4038819b0cce44ec8b7466781b2092c03f82370072199a8bfcebf0a960ec2871c14321c608828b5c2d3028544ee89d80b922f63a0a89dc0b900e244ec06c82f322d63b8a8bec42709c945ee06c824b046a442a8bcc4b9037945d60e6824b22ea08d46c980e721d200ec8bbc62d0c5e430432882212186043a8bac0d9039a092c885821b1b261a2c85d90e8a0ff153483f90a6a2e73e542a68f84a2e313b40e1516b8652438205cc0710172034c8b58d0f01a645be69d915b865e456c34d516b817245ac0e78c34a2d701c40e780e1195245ac63d516d8a1207028b5c19b065e458e28481c2a2c310641d8436381960c5a05cc42d00e20d8c05c50ad9a1e08dc856515f84d2457621380cca2b7066c35fc4b9038502e617981cd065201fc87080b9046e34721b1c42d00e20d8c35f8c3522af08fc0be86288d7f073403f819b210605dc11980b9064606f21b1c42d0d7e0d8c61a50b5849642d410d43639b0e039c11f862902be3a0c0e6824b046a1b4c1b1821aa29b08cc8a4c629224712fc05046bf80e2448c89d8c7a88731afc21c513b865e44ea8a3c615227b09a418f513b833605ec0de4363839a092c34586770ca643cc02f807f008e425c1b15123a24608cc0bd8628a263402432d9006a25b09a418b512380e2448c2164363808e189c0f281110a320d8c29c5123839a01fc05c911185e60ca287dc0e9030618e431f91510ce6050c0d982d306460c5a216c42d1d1a43ec8888c56a24342ec881511d8306058401d806ca223444411a8ed6a2330f1479551118496037476b910b839600f410d9105a236388a87fc4c7093543ee2168e8d01ba092c0e78d25046e058c76b90f98086072c875c09121be086a870c07f046a072c05c50af89a204aa216c071085a0bcc69290af1dad43168358e22a16342ec71150af81a608dc0d5807f039642b619480b8869b12dc0e0434b869a0d2c2ea46939c4641ac803442d9e1610b462b80d900e2066c34990ad03de365a856c32f033606f40af90ad213a37d2856c03b01ce062c711862d0c5e42043288129021e428614782a88d270364125803d046a072c10d868b215242ec33b869300de079413885671e5510b6038819b085a42846cb50a38cee1a2a850c24b1dae3cac11a81cb008e086c345867703ca14dc8a18f18a1330594844509588660fca848c45306ca11a20f7c05303dd4226073864aa10b07cc83fd0a3074540de02f90368c3f063c30f40b9849602e2831c05f20c541e602f9088a0df034484250618102446230dc0610c3541260c2907e8c97094c325421980fe0862823c40f21f140d612a9122a05b104c84c46db830a452236cc06922751b5e0c291108dab061487f46d384a242ba039c05b00e501be02d806e828701f40a141ed80be07b204ac07b0129087e03f821e843701fc10d414580fa05120a4c07d02910e8e03083a2812301ec04843d581020f521d0c06107410e9e03083a6874b01841d2414780fa051a0f8c05f03e107d602f81f483e7017c0f9412d80ba04b2095c05d025504a602e812887a702041e9409380f6024a368c43507e5088603f822087af02041eb421d80fe0872310c6d70c4119de36b86768ca71b5c32946cf8db2442a30cc6d90c311ace36c86b28d431a8436946cd8d421b3a361c6a10d851b2e36686d08cf31b3433c46a58daa1b2a339c6d50ce5187636d861c8ceb1b6c352462b8db619d200ac62b0029189e31380148c4b189400a46218c42005230ec61d0029186630c801480db035c02d806ca03f0b540c682530609402602f912ca00f03a402e90788757060c1d54fff80aa441234dc19b21891a3e04390488d13021c82343df81120f7a052c0830149028604180a08d0f019c80443e181120f821f2c08907c907ee03381fa8463021c1184229810e08a2115c087045508b6043822c845f021c117409f8106027a04ec0830139028e04180a2826301940984683810a401a0acc08502b1055e0428156875b01a41d643af80d20eba33dc5ef0bfd19861a7902c8c63019c7ff442d809a07be0bb90ac826709a48644077881201d613480cc80e301d40388f151ea639847a0824d00fa073409a8eb301ba01dc6a1823702c6086c34786cd0c8202440218ee480ef3d4c09a8eb31cc23d043418c8900ee03b46d940b9a06a086a03bc0dd0306073403e824d00be039c0b0803b216218b436c86190cc219ec00a83ab028a4284830851908ba0b5c2f485c680e301d403b80710172395c7838f351a6a01f40c6825505aa0734110868f0d9a19a40f786630c6102e612781350172392c67e8e531c7201ec11b81cd2121))) (q (q (ReplayFast.packedGroup 6 0x62c70546c584ba01c2361c18d03063aca13dc15f0c52027461a805302c22fb210fc071043e031c0de421f84f60ccc69d862918f508760388e4b1e0a3d9462b821f1a4a087412d86c50d863a3476b8d970306033c01c8e230c5a18bc31991510c7619cc04881b50466083c1458143028e16dc0758f2509de126a785c3e901253b5e1968f0a8d8701c47258f6518ae087c692821d0d8a096c06780390662066c6cb80b71c4618bc31b863b0d860244119828b0b5616dc792911922e210f26cbc0711e0a3d9410f8d25043a392c6cb8c569d3f144429e4d978d8a033c0f78ed68d8b057c0b190f91d1908767b28c57043e34940678f051c963c5410e86c48d33032c223421d9c963c147b28c57043e3494067803900e20874711443f8926052210ec1631d1a05946cb815f1e2a063416a8253019e016c03e862d0c6e430434c86cf0d860874119808f04ba196414585ab1e5610fc2db8f249beb140c0e0443f878a103c21f8f2909da06740e0465986460ccc80f864522a9087e03880831eca315c7258f051e323a3406b821f0d8a3c5412d8659007a3b5a32cc0d7030601b471183230c5a18cc84091510ce606d432c8df501d21b5c0a18145098a0b4c79481a9062d196603281a502663a7c32c8f249e3b016c87f86ce8d8b1b143168e230006001432546c585aa094c8a890c1225e003c110421f81ae060c0af81611b2e3b5c02981cb007a027404f8e23046618b488590c10d8a092405b8253043e3c54169813b05063c740d48f2903aa182426a84ef08063c9278ec31d0c1218542018f2922263c9278ccf0b2246020c7b28c571e0a392c0388f1902ee365c073803b229618b4711807301b63c9486a864b1e2a096c0cd86d91e3a0ef4795514b9c96039c1998f0522a244bc78a825b0336461c6fa8317031645aa897c2d5031a050a891c15f1e3301c47258f051eca3c6478a90f9866243ae0cd81bc9e33315c76b803d04a60b54897868b2176388c03980db1e4a3c2c1998f2b07863c647ff81bc9ecb3d94785430b8616033285ec1a91d3d428e0e5821b21460792812c11f024a03c41584f6b8b4e16947b3c5290b013d9610080709ebb10548314133834a01940994f5784a21b4c853823320ce027431a803700e53c1e0da80930cdf18ec3374edf8072058c0364e9f84d2409272bc425075d34d62918580885b194c31e40b98a52155a03bd0bd036901c6102807100ee02e479a915b0859190606886330ce60c9c0d9442d9a6a3c1c1288e571d3e058c0688edf03df08e487c40b980ee01c40f780b9085a19026d2c0391c45190606e8e53039a093467e82370436391402190971cf510b6320842d1a5a00e40b1818301ba0bcc0368e230c5a18bc8a886511b4a367c8638dfb01d21b5480081429b4b039c8c5442d849a07346d28039085936968bd8d1c8ccf10648ba439f839a017c711862d210241dc36786190dae429c204833d073e45ba320c0dd0cce34b40b1864100863b62320c24d1e9a3b640e4823b012218f43208677217e1a5c0f2914b227d31c68638cd28ccf31c4333803720262f546048041218e2fb2638c1cd049a017c3338037202603a403e80dd17aa08dc0b191490435199e0e680dd049a10b468e81cd049a08d410d90971ab510b606e8163046e43aa05cc1ef049a01dc03880b91ca633f471c823701a61a6c722815f21f102e60f7807700e202e46968e9701a6093434d8ed902be072411d8043012218f43208677217e1a5c0f2913f04e215647a641ef9c9610b4782407780e2073c3338f071cae3cd463881ef1d3e01dc6d28f649bff10641d44da581ae060c03e8251039a0bcc6ff8e230c5a41dc8609009214e088414b85e9058e01f40748da49bff09440e6805f006e00fc7ab8401014208cc10d86d30d1642a42a590bb21da406c88183951eb9369612881cd00be388c31690770d9e18648b390a680ef035c0c180831ece37fc0d290c71b4a00ec0c1807d223a0c8c03b4f6781d201f47b3803f1eae448c3169103078a3daa891c25100be41dc36790a7081210342a584e51eb93d9e12881cd00be388c31690770d9e18648538409081a0cf48ab41ef9cae3cd48c381ef1bfe369401d807d0316448c1978f671ed5455e2a591649ecf066c12880831ece01cc31690772302429c06191569ecf0f0c1de8f571ece3d74200850b0832111a891c32f0336020c7b2807781b6094402f8e230c5a460436780c300ed199e0e780710cce3c14632805f049a03648c48d9f22463d248c6c0532309448e8638dfb1ca6062c03e808322461b3c3169103078a3d320f7c19b03dd462672982f301ce00ec8c48e9702c243a4316862f22a219448c5c3ab021e0a4416c51899ca6036403e824d00be020c0cd832f230e37ec0c590e90c5a1b3c2048269019a0c7c03486151e8a10547a5518783364272891d123081a01a47a2518582fa100c04f5177a30218b28bac347075143d61a38380a16b00cc1c14667839e199c611917b1c893da614b82da8ccf45dc7b48667216a014c8bd917502c2364a85ad0b522f63bf285ad0f5216945de7b481cd0496073c03880b9184638e40cd832f037a07bc0af8d75213a00ec6f080e522f645dc8744f69885a392a03bc40f00ee06a47b4515f88fe04b28abc54d22be3d72891c40f00ee06a47a550f58466448a333c071085a) (ReplayFast.packedGroup 6 0x1b3c8c0867303523a0c1638def07323bea180c25100fe00f411c8ce91a1e03a41cf42d7a202388c01c8d1c83670cb412d819b062d05f61808251068a18b40e690c1043608cc11082d30c6619cc16b8ea702fa11746d6417d84b6014c04e815f03660c8c0be831685af0d143168251039a430410d823304420b4c31786750c56194402f807f0d9e4544840808304b60cb478a828b062e075406081a902fa0dd401d84cd02be058416b8e82899b039c0a2845d1bd642bc76542d7899a08cc04e80a300aa0fa42a482d6899b117476642d781ce073416b810f03c216144ba42d782c20b5c75b417d82fa41721ccc1b501d213321bac5b71ba10d168808e23220600dc01f803b026b04d47748d931dfa0d1c1e28ef91dee11e420083808603096c1288331033645dc880819b0662020c12d869d220610240668069026b3bbc1de8efc81d701d410e80eb1cc204d41a28375060218b21bacda519f90d1603a80eb043a04d467e8251039a0e5410d82391c8904d67308135060218b41ba430184a2073483b90c120120c0411041359cc204d471c8251039a0d141ba862d0c6641dc86086732012443c1104375a20239121a2c251039a057c722910b220208cc31780a3013a18ac33a83e900a601546ba8e6b1cf60b5e01e85370786079c0858374826b39841289125026a3782163cd1d02c63a0a09ec61f1a7504e60cc9128824f33a484c8d6281d701d410e8251039a01fc02f8399024e0b5c0c686c301d6350c01c8e230c5a18bc83b90c10c7619448538221027204f432280930c3236cc28c811108aa0d7c1a2854d1f7103ae0c686c304a2073407590831b6600ec1638e22873745441cd439584a201fc02f868b215242ec85f90ed1c46440c8538409007e00e41ca854b1a8e13946a642d7843a01d41cc8e0b024e3b9412881cd22020b1e31690772182402485382210bd20b5c163445d84a2073403f805f01ce00ec0b08e230c5a18cc8a886190ce605140da845d1e39382e12881cd00fe017c16a82210d1642a485d90bf21da44047119103214e102401f83950a963ba42728eee8737039c0b28619028a024c0888519073611741af83449a4b073469d86450c3f42646d6439984a207341cc8e0b05aa088434590bb220237ba1ccc2511a4a41b415f80e91dca094483682bf039a01fc02f803d220218b484090770d9e186409590a708120cf41cc854b07623eb2075c23322163b9203ac21d00e203ac03a821e83df103c2db8e7680eb3c148568c7b04a201d45ea845b186a058c0f78c4888b70cb40cd82c3a2661a3203ac32d01d2062c12d8251039a01fc02f8f25186a01d487182d32292086c119828b062e06a4656861f081e16dc6544075865a3c9461a808301d2062c12881cd00fe017c0af827b02c208cc5f68c490436014c34590a9013e42348769007025601d416182bd1952100464a804b0c42116c1a085c69e4b062c12d819b0d1a057c34e819b010601d48b68ca89e0b3c94782466da10219b2792cf2504a208047958f289ecb148c2a04f2b82c63a9a792c25106620804792902902be3ca60f78ee29e4b066c1988251226607bc3468dee9e2b069412d832d062d3c160e78f189ab3066c18b866301ee0bba34ec251039a01fc02f90d921e64482346c19b0662096c12881cd031603a432bcd5921c503ae03880eb043f308c1008e5a81d7087412881cd00fe017c038821f0d3a1b0c3628f05191230d416a864b0cae088407581b50d1a42a483e90ed21fe051a782c25103de080477146c5811609440e6815f02c6403c61a8eb3009e0b54110868b211a19dc15d8deb2046047474182a5008608e40f1469d839a196434e8c89213243dc5f6864518111a7612881ef1dca09440e682d50c960884071868b217e198c3624659811609440e6815f02ca365c644867f05aa0884345868d211a1a7415d8659205230226cbcf1504a2073416a82210d161a3485f869d0d8a40a419986591b591b1610091552011087e10e8251039a01fc02f80710d8a087c3618d9719122f5461a82d521ee020c32b8221181206d434690a900ca41f487681470812131c65681a704ba03326cbc21d00e23c540e6864b21ee038c16082011c05087e362821d04a20734038821f19122f5416a864b21ee08840738c090d1a2fb40cc869d02ee19640de421f8d8a08740e6821f1a86192c87b80e30cc633a210fc6c5043a01c4100821f1e0a365a10fc07104021b1410e821f1e0b05dc746cf73039a192c0738dac8d8b01c410e8251039a01fc02f815f0d8a3a343618f0519122f5461a82d5010605841108bed0d1642a4029908d21da027c15d84091812019406681a7195a103c2018ca89e0b3c1478cc2011a753c16361815f04a2073403f805f0c5208cc10d90a921da3c1478ac2011ee53c160318083081203340e6825102be18a4119821b0d1642fc026809f1e0a100412882011dc63e547be85370096428a782cf05034e08047c9840f1f1d3c16804820122a53b5e14186289d1b1b140af821d04a2073403f805f1b2e32245ea82d5031a020c110868b2152423487682bb08123024725c0652289365e10e8251039a01fc02f807100c6365c6a182d5031a088434590a9211a43b415d840919d2066406682ed0dd5365e12881cd0c5208cc10d868b211a0a0c81482011ee60aec7014d25831a)) (q (ReplayFast.packedGroup 6 0x2ac10e807100ea343c05381271a86066c19890c7058633a2093c1cd05aa0884345908d0576191467440a799a6039c0538d4303360cc412d803b230218b4039819b0662356c6ab81c2814f073416a864b0442057c345908d0576049c09c813c80eb01b408780db01ae01c403a80a7025e463476440a780ea014c036810f01b6035c10e80ab00e2029c8c28ec8814f073484181770466086c345908d217e402432280a7026645547b94133866614240e240a79f6e0aec710407580da043c10e807100ea036c06b80a7015202ac0998d871d923a9c01d80e704b607341968ecd03de057c87182d31e2a37ac18b80c9043e18b4327807302220f0c1de84671d6e3afc02a840121e9087e0e6805f210241dc30c812b214e0cf41ce917e83df096c1968ecd043e01cc0f7862d1bd606948c0421f81060f0c1de8eb71d7e3ffc36c41ef839a017c0398f570c5a152c8408619230204ac19e80c9073a0ec475f4133815202ac198819b230e04cc899825b0336039c19881cd0cad05f61a583808267066c19882c31ac501d6036810f01b6035c10e81cd014e02ac02f80751d66361c76482d501ce00ec110868b217642fc310833d00e6429c1c8854b22c23afa03ac06d021e036c05380ab043a01c409980751b5a039c01d8f73039a017c16a82210d1642ec85f862100e6429c19e83910a9645847c240758156036c099833300ea06648b140758156036c09980a700ea039c01d817d1dca073405380ab00be3ee40f7801f00aa3e8c1e180730c5a41dc30c90a7067e152c8b08fac83df05ec055809d013e08cc20090a30a6e3e8a0bec1cd00be0b54110868b2176423485f862100e60aec853833d0722152c8b08e1680eb36cc03a8d62826707347db8dcd05aa039c110864b0d16057c84682bb1c4204e47c7410f80e2043c10f412f866207ba087c06d043a01c4087813302fa04bc5ea80d1186a31ec863845b181104be100812f054d06ce25e8122825f0804198819b037a057c346812f015634ec7718e25008608e485191430a6e38420bec13302fa31ec02980ff065a431c60481ef186a037c65480e904b60cb462481cd015202ac89882bd0366438c1698317019206a46568301211a42fc09590a708fe152c1d78c9e8367057c13d809f0466100410d8c950d16012c33b81b283df066c84d417d82fa080475380df231a3e3a0bec17703dd04ce099817d0cfe2f540688c350d1a42b20bec20102fa0a9e69d80d11d4d05f61008331033605f435f902882fb066c19891330d1a380a099c13317da0a9c0be8c7b015602a405382a7186a037c65480e7039a438c169825b00be0cb484f8c091892011c18b80c9035232b4180908d0c4204ac19e847f0752327a180c0ab0d16086c11982c78b6e0a2a153c19b0662461c1618c0882670a9c1008083058e3a9c06f81331f1d0b1e05380ab1d4e037c7c78ee31c0601340e680e91b5a011c163868b229a086a163c1cd00be42fc31090a7067a152c80a9172854f07bc0af868d0662096c1008d591c0507be0cd8331009a070409ac4b7013d043e0f7810f043a01b40558071054e03b409a42a784023dcc0e680ab05aa192c11080e30d1642fc80482c122a507be08780ff043a01b4055807103de1b141538f1917a90a9e038821d00da02ac08780ff03de0a9c63d805320250a9e0298201186a037c8c28ca883df057c6cb81ef18f5043e10e807100da02ac0878e8d043a0734038806d0156043c1008c8921122fb20f7c139040204d60e68c8918120b5415d90db0441043e09a8f27026a31ec0af8659021e40a476b8d251a85043e0e6810f1a7618a4119821b0d163dcc2178e02826b04d4100817d97da058461a413582be04e4100810f9912302403ac2bf226101b610e807100ea04d40368f39065a096c1798e5304d6043c6cf90c71bf6062c07481ef1a5a00e4711862d22a205f40a182d30c820c5c0cd8e9682fb0cb40af816302f907be6cf90c71bf603a40c5832d04b6014c76c81c9007a4404349862d0c5e18cc15e908122a218ac339812b0366050c0a282d3062e06a40cd8f4b1d2e13140da41b382be027411982ab03c5043e01d8e230c5e194431691511ca6039c76c81b3021e0a9c0f78dfb230e3c5474b82d3075507be01d8e230c5a454407382f303160b640a141b3865a057c0b0817da1d63a5a036c075043a04d40388e531e8201b469680391c4618bc328863b031a017c03e82550c5a1b3c83b91251bf63b640e4913f07360c1a036cf411ca6020c12a818d224a37ec032807d00be3b647a681c9007a4404316862f20ee1b3c315913f0812152c2a68f4504ba03340cc81a71d2e3d2c2078f490b6e406c7a1853703ca08cc145832300da44740af905d1b3d04d603a807118ca03ae1008f3880eb0874038807501d604d472d825b04a20cb4722910102fa18b40c0918082fb096c128807f00be442c88082330c5a0a2c367918103de06a473c4135826a05f477181830302096c12891010c5a46041988ea6826b05f40c5818104b6094419691810c5a44047119103006e00fc01c803b026a31c4674417d82fa0b1c0d942d78c5a103c36741b383660bcc1358d3b1d4e0c9c76f42c782fa06cc12d82510662066c8c0862d230506ce0e68251072a0884169825b065a3c540d981cd04a20e5410d830100fe017c16b862d0c66) (ReplayFast.packedGroup 6 0x2ec19084e90ea91dde2f786008eab3de418187268e8f1cb408380bf017a02ec042875509c61ddc2f683210ef239747bc83031ba204ec3a347798ef21f8426787ee8ef3131426987fc8eef041c3004755820e1d543004771886a13c23aac0bf0176022404285cb0bda13a4255472d99c6041c04480850f0a1f8c3bd87710ef212bc3b987770f02414c26180ff095612cc2e9872d0566042c3aa47818106021422884f3035611ac07f817f0e5a05846d9477199e61cb425e8cf30e5a1dec3bb84c50ee6114c25f87710c02022404385c90b0240343c04cf382761dec87387768fc71f8c25a84b90e5a04ec3a48089010600b400c8087010a1dcc25b8771011e33c410987811a6a1df41c38cf29a130db429c4cf386da33e216fc29705bd33be1e68ffc99db0a242dc4ce3a00a17e42ee877699bb041c05e80bb05120cd42c28320879735fc6b681631995041e0838d970dc90f1e07f845a85ff020c0438287048506b614782aa820f1bac6cf8083010e0214164810703660ccc19783c70dd206b416481b306660cbc1e380bd0112020c043802b0796337417f8ced0476338c15f8d2099db37e415f8f0285ff07ec0ff82fe99bb020c0438f31047634a217fc54b031a0bfc66e8d2d1a4e34c45e590610aaa34aa66ec54b0476010c62f8f371e6a033c15385551e650f2e16490c30dcd0f1e04183c705aa35f468c43c799e633ba083c2c9017600a400c811d020e0ccc19781bf0dc60f2c1e38d69096a37921e3c02900320474041813b05aa0f1c66682371b450f2e19983ca8fc712b43bc43cb8052006408e8083010e02140d6813b1bde0f1c663823b1b1d0f1e1e58de4835b33c4727823b1c81041e37182cf0e420b240148019023a3414108820f0426367c05e80bb0112020c0438085020e0b546fa813b1a1234d42c083210c2a173c29484ab1bf61f9486787e2820f00a400c811d1a0a02240418079010a35a46f284b50976380c67e8cdd19da1a7402e81850e1e1bdc37381ad020e0f1c1e5c4af0e110f1e1e383cb20e1380e11c81671c5935a60418085197e08e46b44dfb8bbe176c3bf4df5a00a1e026f7c083010e349c0b28d9c9afb08e411a8d3299e7020c0428239046a33ca68ccd19046e3b7216fc21305bd14ee289853a9ad7084c682c0871ad634140b181651af934166b58083010e331c0b08d049bd70f342b94de58dc61b9c08586fc9bc3144c10983cd0af106ce0418029003202140d9817e99df020c043808519de390411b8e429bbf020c04382449ad7020c043808519e238bc0b38d6a9ba31fbc1818778854f10441534d97810e020c14182429b03020c0428cf799ee34266cb8d8102ca342267bccf71c6536ce04180851c6233d40b38d6c9b5b132424e4da585ea0ca26cfc029017604c267fc16702c233fa6b7c45308d533de6b7816719ed365e0b081631999344e0b28d129b27084c16c41d783ae07642ea4d878baa07641774d6380be072430c4d598102104c367419584aa06543234d5781a603745e24d4783420b940ab4d438336033269dc19d019934967c083c11f2d343e21383ae99d315a42b28b088f87157c2b1855b16011ece229849c8a7b144c29e46a78d4e033404282ee8f4b1ecc3d2836b0f851ece1b683650f6531ee1f683eb199d31c61368326843b08741d04975846a439236cc2370122437c87246c58aaa07ea20fc043083d1b0e06780391bea140c223815f1e151a9e043826101991a7607280e9197d1a4e07d815c8d1b0174845468ba2364392341c1cd21c919fe0e5823921c91256125826f092a439220fc3ed04760254138d09304e103d60cf80f502610e2620f83888cef06841728261062d19be2ba82f3041a0ba2331c5bb0c1519662b083971fcd195e288853a8c970a0c19d4125859e181a090c12500360482322c261063d0e261a783b086ff0dfc00f83888c8317fc30fc5c90a85148e2e885468a330a6417744e5844e0bba24fc4c9093d133603e80810601129e2ec85f888bb0a2419d445b88d610be2de85f8873f164c066439d82320ad21cdc10b02d90e662918542872b089c174437585220b7a1a9c2c9205d0d2e2eb85f8868b0a0c19a4307886a0fd20b5c07d00f606bc0b543058a2615e2180c45309410b0e02f86af214a419c323800b227d0af602a809e85770af40c582ba857b0af46ef81931cc90af60c8818d032a379215dc18f031a3832153c343077a087a13dc03f01b20f0c0374221849e0c9486c869f0609087e1d1821d8d4e01ba10dc21b186a033c687421b81ae03445ea404d809a027a0f7c25d0b6e10742d1417b81ea198a0bbc4a70d0504f6048866f036904e607d829902ad04ce0c882bf025104be0cd81c2824f169c05cc0b90b4903ae24984e28157106c27440a7831e3d7203ac35306a21752038c07f04a641ca036c071043a01b40558075014e319406b80db019e3a5c7a48d2d231a394c76c8d9f0076020c0e480eb04b6066c36c8f451e9a0ef42a68073021f41a489f40eb83923d040548dfb1e7205ec09c40a9857e0aec32d81ec814f01c4075807580da02a4055821d00e2043c06b80db019e01d471c8e7719fa029c8c68d74814f020c01d80a704b60cc40cd86d9230239c43168073077a39ea053ce61014e378472d81990666458a053c2bf01ca402432d812880eb01b408780cf01ae)))) (q (q (q (ReplayFast.packedGroup 6 0x18c0138017194231dc1df87f7192531de3e4806300d2329a3e4c7d710061f2463b83c31cb6121438f86ff0bba17d272dc3b707860f040348e5b09fe3fb272dc06900ca008c00b8fe51c32140408f8ec102be035c0c287f31de131de40187d70f9213ec63b4e2d878a3f3263bc027002e31dc71683bb0fee3f542858eba9c5b01a401380171f961fde23c87f698ef01a40328023002e035c63b8fcb1c3a11e40c2811f02be1fcc7794c77877a31dc23c8fdc98ef3f743ffc027002e1fde70683808fe701dc88047d79cba1f5a3f8cc83076a31da3ebc7f10f921fdc1dd83bd0fae1ffc3f947f78f92196c3fb80631c5a1fcc2b18cb89c5b0314060806900c638cc2748cb90b16113481c47d7872e1f5a3f8c06900c61fc47168e5b194639c67e483c31fd538b672e806900c6328c3f880c500d23f241e08df51fc51fc63e4865b0fee200c0348e971ce21fc4215865b00d2018c2438e2c9ce31f2432d8ea7090e196c3fb80691fd639c42b187f29d4f1f24401865b0fee3a5c03487f188f20dec3f885691fd53a5e0628447004e005c1c0847900d2018c716cca318273f8c1e28fea900701a40318c1317d6200c6e28dc9878a372a401cc130f9201a46e480c50182372c6e384ff0cb61fdc226856310061fca609c0c518260eec1db83bd1bb637646e08ddd09fe2032609c06317e6304c32d848f17e1304e0318bf109fe38b45f747c9818a018c2768be30f92196c6098bef17e2111c25d8486982713b432d87c900d2018c609848f19453a361da8c9698271f246094e838a42150a609cc131cf7031422384bb1c1b008c00b8e0c98272f8c0318cb100c62f8c32d8c13192e0ed465a4e7980fa41ba73bc25522491ffe0628ff51ff21ffc2264e71818a03040348fe91fc6200c22647c98f922f8c06280691ce239e41e18e771f9220347f14e778cb639da73cc0690cb63fac73bc477092139c632d83b7077a39c42478fda9ce30ef43e48be30cb60314609880d1fe91f265f180c50f920edc1de8dd91b8220361ff84468fff031406088028f932f8c32d80c5018201a46e28dc91b96113422383c31b8e36dc3ff87c91007162c27447ff8aba158c401837b09211f2640685690ffe0dec22d87c89cd703040e14e659f120ef47ce4e619cc20f0c1db8f8c9cc33dec1de8f829c6f00341d3442d82ce10b267dccfb1c6e05946864cfb82ce058467d4be39cc20f145f1865b00d2123c7f544838b8a16fc2414e6180d22f8c0318ca31cbb196c2474e5b8cb6121a5f1c65b17c5304e23c849097c7018c1dc83bb091e32e25f0cbc517c62efc0b18be0978b396c5e281651825396e0b381611785005600a86b1074d10b6049842d0221390e034806318f20ee46414e2d80d2018c5fa83b917d5087e0098005043d1bb6034806500c630441dc8c068cb7390c32d870b0dda122427981af097a1b7a701c28f0fc5196e16786010bde196c38a8e0300ce38b47884e538a2214e2728c2870675393e0348e4f07760f046db4e4f80d2018c5f583b317d139161dd83b91975390e6fc86f11c8601a40318cb707763fa2721c65b0bfd3906880862d03d61b3a32dc0c50182196a719c063196d38be2f0860a9c5b15347cf465b8bda13a2096c1f50cb604b2710c0c50962111a708c2cf0385383625f811e9c170b340914e0380d23e2a6fdc2fd209d37e6278870a9beb12ec2234def9b460e126e8c30d067136ce38a86f1072e1bfa6d1c06900ce365e29085569aff18cc35683bb0742001c0374d7d849a418a30dc61b227d076e2e785d303b535b600f8027005a00cc230847c9ad303240e146d981ce05940a2466985aa08dc33481430006003c36c46698cd241f4879863f043200140484d3f892e052236cc24b0db134ae0c580e9025934a602e819321b1349e1ab85d49a4306440964a478bba177c5234d1990be20bc08588e899e704ec24e4ce3811e05ba66ec5ed0bfd205e2ed85f48ffb0dac3f7c5130a711f8629085408fbf0a7408a82b48fb7132424d47d58a2e15ca3a3c2fd0651029602a80a48e5b02240438f668e07365c16f410f821e01ba16fc6eb05be1c0c37284b90dc6041c25c80bf01760214396849302761d1c30185ed071a13ac72e87d504261f6c26988168fab021c0428e508e8f00a400c8485023e141c6d9472d895a1c221c6c089010e0e32381c2df0972338c08387530e8a12dc04180850f8a023c256872d0fd90b7e6718703020e0b7c25d84af0fda1d4c3a384bd0e891d1e3e28083010a023c396c13b19e90b7e67187030ea61cb414b81070fa61f543ef82df0fc2205440c87fb017e11340438747086e1efa3f1c5e90a2e171a3f0c089010e160428785290b8e17a440742df99c61c0c3ea87530e5a12c425f87ed0e8a04ec16f8cdd10291f7e22984b10fd91f6614b83031b251f5667187030ea61cb43ea80bf08961f6440a82970426041c2db833505e60b623ecc7c50fa602f405d8089010600b400c80871a6a161440383870642206c1b683030b6e3cfc69f82371e9d1f560838ce30e061d4c3fd87d519da20623eac7c50fa602240168019010e10d43a388151a6a201c1c3836d1efd1d1e1098f3a8e071d1c3814781886616ba3bcc5e90a22171a3aac7d50fb213243ef4747820e1d1c3aa84b30ef61de23aac1070e5a1d543bdc5ed0c011d5608380bf017a) (ReplayFast.packedGroup 6 0x16479086511fbe0934874832f0c5a18bc31d86c30fae3fa25f1c027002e0fec80884af07011f5e0c98d588e0b01a40328e1a826b05e432f80770e2a04d216bc193025104d60ab80c3018201a40338059026a039436e87d7065e39ac0de850102be0b5c1e28f1f1ebe3f9412680d921d2064c316908122a21b3c09584d1062e0514382814d1ce50b5e034806700b23c8c7f38f631fda093406d90e903260b5a3ebc13500d2019c3eb8f231fce3d8c7da824d01b63aca3ebc06900ce0f1478f8f5f1f5e093406c8eb2826b01a403281348e7b01dc32f80691ce20d3438ac0c50182142c345c715037d194606c806900ce019470d8f211f620934759434d9c5a0f041e18fe682af01a4062834d02ae0cce6098509088d055e1998156869b0ccc06084bf069908f660984011ce1055e2838e6a80ef197c0bc806900ee055c11e8ec700d203141e28ec31d821414223423d80d208f4763415780d201946f480e500ce3a2c01d8059004e005c686807b019e055c345863d01260fa47409101039218bc30e865106ba044475a846707011a2e0348d0d019e348a0abc0691a1a033c0328de900ce3a2c01d815f19f6055c75881911ced055e01180c102ae0b4c0348d471d2a1a2c11c8e808d17019c0348e8b039a0944067910521c908f61e283c31d82100475a41359c320f1470f407780ee1a0c32f83c5047a05e406b803b0e7a04d2341c4ed17c504d603480651c3d01de11e81350cbe05e403280691c32061407280d700761f5c71180770c5e13b4328811108ce122211ec1350cbe05e406b80c100d2019c0328023002e057c0b3816118da3c7c70c8d4f1ce6061404e815704660b4c341823d1de23d1c88081c904a21a2a341c0230182055c169806500d238640338f1f1ebe37cc87491250c5a3ebc8608d470d063d1a636c17902be197c1e28c6d02ce01a46aa8017013e030401184b102b137ce0348023049a09541288f511a8e3cca636c16100d239d239ec18500ed1ce65f1873c885b061406b8076826b04d40c2806500d2062470e865f02f213f4032806901ae00ec062844707d2387c1e18e0f1c4610043178ce70c761f2209ac65f02f2035c01d80c5018201a40118135088e0fa42168739097e12c41ff815919f631b41e18df30c7a1f246aa4df381ae348e01d90b098db030c060806900ca35147078e690f92039487d863d1f4242340994739818a100c223442d818a111c32f806902f2019c2168d2308023c5c1e18f22885b019403480671be60394062844707d2035c01d81670f9210b431e863f08ce423433986d71e4206d4243865b098a388425f8738826b197c0bc80d7007604d48588670826b13b432f80d7036a03040af802300d205e409a8cfb095a056209ac15f002e04d25f1c4ef17c51f260b387c897e301fc0e6861c8f9303440494715897e111a37cc04102ca0442329c1110ca6199237ac027002e12d472d465f8cbe12d425b86f900d2018c01380170dea0e041b28c928cbf018c0348c7900c601a40608ca3091e196c32f8ca11d4e3844619465f80d2018c6518489018a37d20bcc0c500d2018c3e48bf10cbe1c547068ecb088e05e47058bea82f30314226806700ca018c20a8ee917d2314c6028c9d02f2064c23f8c311dde16dc6364eef8a9a093406e82c3074e00340098d7c9dd303142238063076a382c5fa4ecb8cbe1c5403480631dca3b2c6494ee59c9e32741d98cb49d9732841df8ca69c1b1c5432f8bf10046005c28284b50972047c7064e8d80ca018c60283b31815393e1dc8e8c9c1b018c7278bee992f30141da8c108e2b2fc476585051d961c541e18c9717e201a46e580c51c193b2e38a83c30782325c0348fe68dab0afc36a407780ee388a75bc23b01291c5664b865f00d21c54716ce2d1f8d1c56034865f192e2fc46db80c50e2a38362238e0b88ee383238ac0690cbe325c7bd8bf11b6e008c00b8eb70e2a1c7c2428e0a8e2b158c2b487150fc21c4275bc65f192e01a47e64c978f92197c1db83bd192e3a5e23f86fe992f019470a465f97e2197c01380170fff11d41c0465f97e2325c3ff865f1d2e0ef41ff8dd89d2f018c1ff8bee8fff197c03183bb07722fd232fc06900c6197c3ff8dc99b8a37245f547ff8ffe2fc273dc2132001371e17e831a8cbf2fc4282865e8fff11e43ff465f818a203226bc65f0d9a135a5f8c0270046005c6e384b7097212d41c0811f17e139762ee85f89b8f3974062844707fe39ec5f8c06900c62fc46e383b71b7939ee73d8e5d8f9201a472e8e9702f238cc7f18ec31d4f13bc3854179818205e40df4e978046005c25c84b5023d39760348e5d1b8e0eec6ea4e5d80c62fc2719c06900c63b7474b4803876e0ef47ed47d79d4e3b7475b47c990061f5c3e48e331d960eec1db8e5d1fb213f47e94ee3839a418a76fc2510cfd3b761de83bb1fe93b2e3e48e3300d2304c3eb87c909fa3b2a76cc251214d3b5e73b8f229d9701a47f44eb780d2304a759c191224938ce3e48e331d4f01a40318e97a07232e272ec027002e11ec72dc4b7070138ce3eb87c909fa38ca63bcca319320ed465c47f7862e321a3e4c7d7100601a40318027002e1f2463b84ff194a32ec1da87f71935325e23c8e0c98ef1f24401806318ee325c65d84fb0fad325e0318027002e0ee41da87f7192d31de3e4880300d2)) (q (ReplayFast.packedGroup 6 0x6bc42e4e9f83c23a7a753c5db0bf13a5e0f090a09d1b173482c4d2786da0c141fb82390ca10d561aa8d269ceb17943064e7383c21942738c26b047d39ae15585c508d914c6142823e86af0d5c2984e69809a091a732c5cd2079398604582469cb71144727c36d08d11b6e36d86169c870a3c22c85c69c7b28c417e8b5c9c670ba40d081589c5b06bc488449b89a6126a6f9c1af1be538a6064831e906706bc4194b6f899e2dba710c5650ace2c4270dc285048d38462f282fd0c1938362ef85f49c1711445ba437582760dd2704c10b21ad1bb6376857883b307642a14de7851a379a703c55f102d3816179860c9bf30d6c3f04df3898a13ca6f7c5650bf5379e09b82ea82df06bc0b74db38a22156429c4da388a611b26bfc1fb041113d60d784f49aaf08041234d518992133c5a4462f821620e22cfc59f0c5d351e22987da9a7f042c4124d259a4a31fa69ec0c70385348e1cb854e9a270dac8204d018506091a674c4450b71339608581ac9957065c0664c9782160aaa640c10b055931b6085846e987306bc21b84f8982706bc0b4402788a2009a12fc1d104be08c2605c10b035e362a600c5ed0c2d2fe60d78ac097e30a142dc4be388d617141554bd988a21f8a49fc1af09f119a61278668827b034409e4071831a01c249dc55b102d203606d8d7e832b017c0ca40a984aa02a231cc42b0c711be607386f89007010c75b47ff80be2fc23f8c3bd1c9d1f5e4018e708f93063c69f47c38ab633a239ec25b1a85086612982188e73037c823472580c240b204ac1a301290e3e0d1838e8e3f03646ab46578ab2195a362c2670d891c560d491468e230b2415b470585320ba20bbc1a302ed1a3e2be868e8dff098c11546ed8b82128236fc03307c11b7621291748db7173417446c38bc6182a359c5ef20b11a2e2e585fe8d1317442ab4683a0d601ba33cc29905d5186e11a8690843f087c30d465f885244ea328c36d0a7907a60f48d131c7918f62b385610ad62eba31cc3bb0699167e2cf90388c5f167c65c45a193ae2b6408589528b3f3b74609450b8ab2159c2b28b0a8a072c0c3e18afc89fb072412a81ec87ab24e449f836d127505e6296803482af0bbc190413583a21a22094c04b077e14dc1b94095884212a427340778b3e032c2d04065844e08fa02cc07d01d2062c8384027851e171a00bc06500ee016400b8027077a38a2013c06500c6303200bc06500c6016403b8017004e2fe438a83d4804f0ef403281290e2a37b200bc15700b201dc00b83b707760ef40138065012a0ffc70a409580ca389a013c3bd0776019406284471c4d005e0ab805900ee03140138017026a111c3ff8094826b05e402c806500c604d45e0816702ae01dc25f873918160ffc64b413580c60164032807707aa018c0328135192d055e282806500c601640ab83d58dda302a0abc07700b204a603283bb077a389a04ac0651d1a0edc1dd8e1280b301dc27e83b707760ef404a8fd700b21c5403b805907aa05e427e8077077a0edc01d809500b2039427684ff1d7a035c0ab812889fb016403b84fd07ab0f5424744fd812a016403b80631dca1bfc27f847f19360ed465d448188a611a204ac059012a13b4247809509da01dc1eace970cb5025602c809500ee009c00b870b07aa17f42428def1b650f5602c871f091a0f5403b86ff06f6120438885690be90f5603b8027002e0e0c37f8db308fe12046d185f10c161c921c9c67d227d0e3e2548158825306140728129211a19c40da81671a95055e06b8135218a04a61998fdc80b301dc71980770252016474b84fd02ad07a60b381611a01055e03b83bd1ff104a603b8e970252196c38f412980ee01641de85fa80b301dc02c83930dfd0166031817902ae30e40338c5b00ee031402c81e919720ed464c8be3026a32ac5ec83430252059c1f486df0972111a0f4c063187201dc65883b30d06326437a870a82af01dc719807702ae018c2818e97196d055e06280c10d150256031809502ae390c63e415780c6025403b87f107fe055a094c04100f603940c287c901a218f431c908d0c421b3c0f4812882af0314223806300ca025460080770dfe31fc23f84ff190104d606284010dea111a04ac077018a01a41dd83bd012a033c06b8e611cca3e6c69e8eaf0802142c22340c38cf2079204ac1790076388c03b83bd077605e401d80c5018601a4033806500b20094316862f0d6618ec7308e651e2638247cd81350a16039422383e907f610047ca8d3d08220d0c1ea809517e215c4119822b1e7904d631690810c5e05e401d807700ce019402c86dd071e055c7558e071e1e2f8c36d818501ca3e44208834302690e3e0bc80650dba18b4840862f00ee0eec01d806700b23aa47028f0d0db60614072812b071e0e4c09ac1350c39055e0bc80650c5e18ec03b83bb00760314282844707d210043288157098637e2328cde70f9233920abc1790dba18b4840807701ca055c7568333832608f623f812a82af05e4072862d210218bc01d807700ce016436b86db030a0e3c23f83930c3a3c4409ac1e90d9d01de034865f026a39840ab865f00d204d403b80c51f1a0f147c3850b1019055e32f80691cca04d603b865f00d2055c09a8f61026a1cf403b81790cbe194403480c5047a0cca328c70500d2304c6a88be301b20314060806900ce) (ReplayFast.packedGroup 6 0xd7c5ab4171826e05c48738dad171105c65cf817117362dcc21a8f1c8aef18941528143004e15dc0b8c171059e11722bbc137097a0a940a18027097e0dcc1fb866f0eda15dc2f48a308edb1acc3b6466f9f463cac3b88f1d1f461dc482c85cd0bde19bc5b847718ff22bd21b9c4bd054a050c01383f720b612fc1b98b43163e28a459885e5051e114c2e3850f0a8517a66a8851e86e712fc32a81371d061dc42f48b351d1a0dca2f4c4530bd22cfa3b8cb230bd22c62013c4b30286009c25f83f70f7a1dc445488d31216211421a826d09e20c9c46dc4c305e630023b8c4bf130e236c47e892f098a1dc23dec7bd004e12f41fb8625026e261c2c58f57051e239447a8bd9120d26562448cdc930f189409b84bf21ce23443e7c3cd201617042b947bd92120fdc312813721ce23f2013c4b3004d1eee8508a4a8bd3127c2648dad079a38bc58e40279d0612fc3dd83f7097a189409b87bd0f9e2e645ae8a5516f2145c2f480268f9f439c5958fa3169d1ef63de87cf130e0a3c7088aa917b22a724c3ca4f1d6628f23fcc36520822de23f4c5cd0c011f3e5aa8a971c7a0c6a3dec49f1b5a13241e68a8b1bf6287a3ddc3f7097a189409b87bb173e439c5c447bb8f7636b45558a5119022dca3ddcb5715323c5c51b476d96462d745b3876b879a1f52322c2ef0c8a0baa37cc26d0b611bb61ad846887ef12fc25e84b30c4a04dc37686f90ed60a3c154854906b60fdc240890287ef26745a88e03079a08e41fb476b94663cec2298a4c8df32c6c2538b2c8ddb2d7c2538b8e8cab3a340ec46259f42150a28fc5e50c15132e1868f46828712cc0a144a78a92115e1ad8480885f39744f443c9a00a17e42ee8a3c86e719bc59743698c321a8c1b9435fa1ce2d320a1c4bf028612f41af89df13b2278c84889f086bf050c25f835f06d240144e2436986d2424480289bc86d340144df435f828612f41aed0051381050e25f815f097a129c1ae83690c1210bc0a18af314a62e743f487eb135e2ccc1b2843108d211bc82084f909e20fcc22a8457021a06241e484d90c4a1b220a1c15f0a3e114c169846b09020414086836506be286c3de87bb132a2c44806900b0996050c33286258c420774850451f88a62d04515828f09021f8c1ad87e1167910be28f8625200a28441b2842f08d1189628f845305a61204802836f06ca0d7c3b6876b1432261c235900b201a041426581430cca400c0ee86208a3f147c8028a228a3f40142408a0b06b6415c3f08a2686d33edc59b8afb174e2e941b2858b1e690d7625e8b610a3e28e45ad8ae116d21f3c4cf87d116420a3c21883cd07e60fd41b4835d05560aa40ee82390dda039c32a86f88a3f147c312900514611fd61ad85488c4b401451b8a0d079a10c482b83f31bf228d228fd005143d129e25e8b6b0a3e129c3128af314a62e744d78b3306ca10c4147846907f2170415482390ae918963129091162e351c5884625968e28ac2f284c90c15129e8028625094e2952312d005090218941b28a1d1a8e2862312ca2d14160c6426483bf09e1147e25e8b6b02be0b4c7db8a57166e2bec5d587f90fea3e7c5c88ba71f5a0a3c1b285e5201a171c1e683f71f2a063c28f851d008204140a1907d0c493ede8028a25142642445264b6b96c22dac5ae84a716b52dae7db8b6916423ce45b54fb79f6e401451b8f3914753ede2538b2296c32d848028a329f5b2cdc7cf8b9120162e9a7d1c4532015380e58d8b5116be0f343764d47879a351a6d6c4531b592e9652b8ba51f3e380c5d34fa18ba2149c7874f9f9722114c5b04f9588da2d82378c0170de1076678781d905dd1f6e2f68f3d0852138c05d87da9387270c2fc49f38a2e15d24e1c5df0bba270a4f3c9e713e613144f549e7899e13244f3449b879a126a7c9c2eb05da021c7be4f91810a021c1764f858852408279acf3517213df614f82a100693d1e17680871e8d39967328f3c9ee70c3419b4f67a1ce128454683cd15413d8687384a11ebb23f41e688d09eaf21d487388769e9f00740504f4d94a629245158a5d098a40327a5c25704551f6e0d187da9e8f0c347a2d04b04c60bb27a1c5dd0bbe28fa7a0c0cb09c53cfe174868f0ba93cf618686169e7729348058a249e730f3424f4f3597522cdc57d83cd21293cce7fe83cd11c13cae21a843115e119be28b866f06353ca626786c2893b16f41798575093a3b761068edc9e4f0a341544f2189a61b0a2bbc3cd0aee3c842b9820d05e61704176813720153c962ab8efd884e0ea23edc0c70352412a24fc4c9093e1f6c09b85c10b7a15e4307820d1df9126e22c849a9e4315cc2dd860c9e3b133c278453f83c214fa78cc34907c93ace2f08eb29763428452e4b0f961e15942b58afe961f2ec42b48b0e96df13245b74ee59dca26ba78bc4c91bf53c5674b8a569e2714b42ea4f1189a613245bf4f0f85de0bac130822a9e1b149c2a14f0b85fa0c9a782c31f05d13c0e09b8efd85e60bb277dc2f3064d3be625c815905dd3bde229845116ed2cfe5168e03167d3bce2e3828f14493bbe1b6836b159d3ba609b820d05dd3b960f090a114a53b7609b82ec8a77078429d4ecb88460f8a75bc47f19b13ace267860a9d630bcc82a4eaf84ba16e2756d0f10b7132062f282fd21a117d60f08c808b7f0ab415585c50b7e11b429b85f49d53))) (q (q (ReplayFast.packedGroup 6 0x95e12d831e83630db40d841df8bc6179452441dd86d6159c3f741b186d62b420bac36b0aba1fba0a5c4410199009e0a58027036212f40ba41ab85020cea0bcc5cf08be3c920a6c52b02f1052e25e814d0296009c0d58bb717462d8c5d984b30c222e4a0d5c14b035626cc0ee8f1513e907761a9814b03ba05345d58ab11c22295a0eec3530296212c0a5814d03ba12cc0ef8a6114ba294c289849f093229220efc93109660bec33c813704ae0d7417e81de86bb36b455642fb89660bcc0ef42579742234425f8b4683bf24dc2f2860f099224320eec14b11e105360a68175004e06c68028e5d148105360ba814b004e2e8c5b181b1099604dc0a68b9321ce2e0a0d8c0270296095c4fc8ba3136e2ecc2598b9308a60d7455b88051002201c52d828f21421f8c15581df03ba2ebc082858b176a09b4638832b05f20bec0d88f45026e0f44180435d956e0bcc52d8c71051e2ed43f1858b175d095e013814b05322e0c15a80ff20a505d60ba825706be0d7420b8e5d13463a5c51f441782ea095c1af842f06bb052c5d38b7f13ea295c2288513123d095e0d58257200607848028e5d1319095e0ba89c3035706ac0ba84b30296095c772835d0902144c29a8bb086bb3b94229835d2142247c0f089a486bb12fc7a64257930a27c44fd88d1097e277a0d5c175029606ac1ae900303c240144c541ab933e278c0f090a1147105d62598175029606ac25f8257174e2e444d988d1166d095e7a185f8835712cc0ba829916be2d2c5a88459097e095c58d41758966052c25f81ab02ea0f1e48681d911bd06ae259814b11e20f1c09b900503550f1e14c834b078d06ae51890e7145d052e0a581ab004e24420a5c14b035624520a5c4b30356052c3ed84bf082e194424e84a113462c9c1e68d27097a2d2a250c5130bc61164269900d1de6277224ec51313da2db452685e3051e12f424e85c6882f105c0a5449d88a22d4212bc3cd0941052e0d5849d029612cc28985e90ca2147c4d489a304ae263a28fc1ab0966127425f8513029617a4328866303c2147c8508a25093628fa331c9ed138e095c4f446518ca226d2250c4a11dd20c12328ca591d2e27da2f4cab3154a2a7c4e68a070bc6390a28fc9ed1d2e293224ec2990cc50fce59384d31671095e2698dfa829712cc28981ab04ae04dc0a584f305c612fc25e849d0aee0fcc28f81e121420aa42e28f3a8a3f27b43e789dc89e7300432a84e287e70fcc4c1435f86be278224ecb510ca22c6a12bc4bd0bda12cc28981ab078e0a3414c825706be0aa40f083f39352263c4d18453123d0d7e4ce8e971465095e4f689c713d22784229911e8357009c0d584b307e624944208b6f0c1506ae1af86c30f7612cc25e849d0a3e23f426485e905e6439c4388137010e412c12b8339035613ca28fca511d2e26b224ec513093a12fc28f8f39093e12644cc8e971441147e28f89a1169239cc592451f8bc6133c424449d893a147c4d08b7503c21acc32b8b708a3f133c28f47bb8d860fcc25984bf121224cc79987bb134d242648489b0923f0a3c88f487f83c2195a361c35f07e621fc36184b313ce12fc431891f1c5e1acc4f7491f8a263ce424f849913b521fe1f986c310d121261678289066a0bcc30746c3882e0d7a2f4d0d3209e291228fc51f0d850d7e01383f3096612fc1af85e9120a249443f88d68bd32ad455c8a8f1e722a9a1afc027097e0fcc259835f123e21242f4887f125e26e467789a6925f24bc4fe81e12142297a497c3cd1ffa27ac3ddc1e10f7512662f190d321ce24bc24c48499092261c4c98f391321264e79c89cf1542078486990e705e604dc79382ea930f13245488a8d0a26178c22c860f1ece171c497c2f31bcd24260f090a114a90d7e25f83f312120d7c48f48d1879a349a1afc92f06be21fe2648f391bf621fa1afc4c911a2178c22c8f6106be183a497c8e1126633bc480491f92120fcc259890f0ee237ec43b4909921212fc45181d9097a2292484c4b3115121c68738f0321a5212654a8aa3155e33bc55f4663859a0ac2308c4c90cc6212224ec4c90a26184424e860a909313243088dad0aea0bcc76e46c38d8628f2420c5e30bca29023fcc5130b8d1ef60e782068ee3132426788f48edb361c78743d1879e0f44838466f8cde13ca32ac42918010fce25f83f28c4b01a48ae4465806611921f9c02707e6247c1f986250aee009c2f48655097a12cc5a94655879a3ff447c43f38aee0fcc43188491d2e21fa1f9c577004e0fcc32a85e906ce1db429e81e1096621123b6c4b310b5195601385770c4a0fcc25e84b315a90fce32a85e908620d9c1f9466f8986444460046558caa0f347fe88bc87e70f341f946258aee189232ac99314163a5c4e84625804e12cc312890511ae424446146258caa2424469862510b519562298e4f0bd119461e683051dd21f3a312c65103c221122f4c8d710aa210474b88708aef0b343bd43c79e1e0bbc017803308ca075a0ecc36d0901009e259802682eb0a641e3402782ea009c25e81d910ad129e064844683b3129c42d4175853207640ba82b4878f0f1c15a40f981f20b02210c2cb0ef5105e14c82cb05610fde21083e286e7105c1f1435f826e0bcc33c417184da16ca0a1c1170569009e25982a50286009c82d8373097a0a940a1802707ee15dc32a813702e2) (ReplayFast.packedGroup 6 0x5600a877b0e59029e04380850a310056010872d002a0c340834015814e152c05e80bb00521efc00a831705a604c430a800f010a1fdc0e58c1518961f4c5fd47f7810e021460c8bff18d21f4e39291350f911efe66e87bf03fa1c7e05d80830fa62f3438f80e1216e2f5a3e9c0d301aa034463990b7185d1efe2f887be865f02ec0418087179603540688c67216e30b200ac615010e029c19780851832020c5e583430822152c03080bb005231a4620804302622ffc074847f002a0162197c5f1065e1efe2ab85d10f7d1d463a8881304261e4a3dfc0bd0176021c04282ef062d0cbe041808703fa09041978bcd188608e4372432f81061b9411b8235178d029e66e80890106021c5ea8c65065e029c62481fd0472090437240a7810e022463280851846152c03c8c5704a2073430a80a719590cbe044808317aa02ec06a821b19520cbc85b472d900e162c40c85670f7d00860448085193e308454687f7100e1cb401088150ff618544f487ed095e12c454087d2951f02fc05d84ea95170b546434021810a30840438c63004200b400c8c871f260b543ca4a818f8a2a0454547fb8112327c40387fb096e1f1454087bf06ce324a3fbc5ef0c02021c63180830d661fdc0fe8c6f0482311c11a86e48fef152c0438c6318aa3b6433e90a9188e021c63181cd010a30840418bd3017a02ec11c8edf04320b4c3fb4a8d8e2e1c4c2ae86f2950300b400c87c5070e0f3425787ec8ff7206c05f80bb0ff613a45404a8b86da324a540cca5099e1f721c6c38d0b510a8e01980310545299e22c891e94c317c47894a5f810e022469a4a5d844e027c1224101852a04041554a5b923210d446f484f909e21cc085882094af0bfc16f4a558392294e126913e8803100415e4a51805a0ec2527c8c90aca230a526c86703c2248a415c5591245105e42c882b0216238a1e8c41707a2246a524c5e5060618324c2c19d032e399232ac30d0caa2614600417785ce05dc79f4a45859e0d124c2c9851ee5290611f8eb10e0928fe17a9001064e08347384a359d0624442c58917147e28d448c4a3f947e0b3442e88791d0624442ca89150a2623dc48f845908a2240c25788e6947f28fc74189110b16245c51ac565146928fe3bd89189473007485a4a359c1a21e2188c429062127ee16882048f77068c3dd49f98ac2348a4e3c0d90b5a271a4eec9dd220114e625684b902b10e3e11382ed05d2174407d838f0b01145651a89f913f5004e11d8013000e19f431d862b1006079428a83610a7128de0438263219128d60b389fa94673dc42a68f0894630c6c49b4a2f84aa07ca516c54d137d28ae2a68255210928a62bf822a944f033c0374a2580ee168c511c4290c2d28861318230943f10641d74a1986ce14e2507ca0f02ca05846854a0f99f2059c71a49fd93fa3342504ccd71af2058c6c54a039ae2058c6c149fd9b0a058c6b949fb9a0e058467a49f982ca38c24fbcd8d19b6058c6bd49f582ce059471f4767900e1d4c0f0876693e300b41c149ed81d204aa4f5c0e9028908a60eb822893d3329424b8c9e93cf37641dd8dca93c7359c4f0cddd08fe372a4efc49302b12776883826e85970b2c30346cf84aa1b3a4edc5df0bba283a4ecc0c90891273e0d3909c892b072c11a8494939b332466190e1198d271e125827492f325542b38978938b0b044e0c01b202526fe16183a3001b003400990629373133c4dbc8a7035e20aa3ffc8b7123606bc41c43938ffe0e4a4dac1cf040510ee205843a93670b344d8c7e9056126be0cd81be932318341798990935b0a0c03249a985da0ce40cb90c8802b02dc05880af0029269e02d9114934b0fac09449a38326457a24ec4ff0939268635690310255267e17a90ca933b04ec8734999876e3f5a4c9c0170f5a133c3e0499184d60cd2406c1c921ba13f2401c0d310051fce02f8e408daf093484b422180ba421a0c3c18704411b0e10a9036843b035c3f94011830a1b0a001c80d077640c436b801100060872222c4450b060f824c7c2850415263602b903f023d262e1348c00930f015c1c0439f8b220e7a4c2c3350623097469d430f86220c3c06647718992413a2d2c0c70192169213fc27f0a86174415a8119097e1dc213fc4bf04fd1f5e3eb8c7693073fe47f483bd196d24be17a8326921308042cf45418a4a0de42a047db8fb6152247ec37d0a9109fe25e827f0a91234605d84e890e3154c2ea427f897209fa424c2f710d509fe22e827f0fb71f6c1c0427f84fe210400e80511d0607ec168820890830a2422e48058732009a308c6111585200611a83268ee31dc43edc5250a851f3e042808705dd0d2604483488f7706a417547718a8615242e88143070105760d0815c86930d2401a46c381ca04aa331c287048d19467888b77099e2e42308ca8105ea29822f4c2f70651117624f85b886170c2c22e45cf85ee27fa29ac3470539147e7f68e451fed12861dc83c518f1044e2a185d10a4a149c15a811300690a7614d829d0069127e20e8446893b106c2234499982211fc653445f84ce07ea22eca6706062822220c7df056a0a6c01a442f85ea227a20bc7711206134c47b43d1921e0d7e262890086170bf417b8a0281e70bdc16c40f181e203cc2ea41df8bb2077a184c30906150d7625c802685f715745dd428188a6382a12dc2c908b9)) (q (ReplayFast.packedGroup 6 0xf141e18dba842308e411b8d90820f029c3814015802a041c39080bd017e0b343bd838d0c0100560838015041f0b343bb4015802a041c0538083010e09146cf87850f2a016c05e80890106021c04282df0ea6049c3d182f506362064145826d1caa3cc47a88d331ea637f4108820f08220d0c067803900b10c6e2c1858b102a1f6440d42bb807215bc51382198d4218da083c015020e1c820abce5f0a9a3922083c1570366041c05d86be831b0ef41a64157820e02ec0de818c820f02f405d8087010a416408385cd0bda055a0c6c0190052047404180850dc60cbc1de86f2830714142dc4147817e02ec257848509c501160d7832a802b00547418183002a297c05e8083010e00ac0fd80450636051c10c8127063e0aec1c1839304721d243a5818d0e990e4e623854d187d0e0e631854d18990c7e09380870f1e1dfc3cf880b0e9e084c17a8c608433005405e831b0306051c52f835d014e011401581fb017600a400c811d037a1c5c0418087010a0aec18f854d18c6311c10c8bea863f020c0438085189a30fc5f2821984722f1439441478306041c0a38218863700540c18a5f017e02f414285a2808b020c0438085008a34042a182010ba21724177831e808b080413580450a8617442e4831b063f180405e80bb062e00ac0fd87850f461e5440782f514650c6e05e80bb010e021417882f3063e1dec19387a2808b021c0428045028e0b7c17982ef0fd2206c18d880e865f33ec4fe42bb97a615345e4418d831a0bd42a68c50843302f400a8a5f017e16a20c1c01500da060a0c6c087010a318c5458c20830702f401582071d0607ea083c107008900560368014828f0c3414182de824f02f405d82df062d01c62e6868880db00648094021998614dc6674015802a008403881270a9a01b203cc3030c1d01b6408877f017a00ac0fd80bf017602240418079010e02142d385a90ae2023403685d10822055c0c682f10f3e1e3c17e85e9179e3074630818301a209447714127817a00ac0fd80bf0176021c0428c4d182e169c2d4808d0ba2055c628818d05e20b543c3876905fa1e5a038c0710a9a1c5a038c029017602f401581fb00e204c45fe4071817a00ac0fd808918ae0d0c20880831792021460b8087189a182403080bf017601e4074818b024e317430a8c5104a60b5462d807109c6124c0a4866b20fa1af432483d701a603542b88c4f03de3162038c4ff0a02316461580d502c601c2093c085182e062c0448c5706861044016801908fe125c26c86c90d8e429435a83a107a60ed41f4838318a5023604480870b01005600a808d017e02f404480871ed5023610c8147024e023400a8021017a02ec89e832105fe029c35987670fba11fc6254219811a005405e80bb0112021c04282bb043212aa15dc0150a3108662e98156824f005405f80bb024e0cbc0a3c015151d049e6cf854b00420224041802d003202145fb8bc1181e302424b8415031e0d0c09383d30d6e1ae4852907d07461b641da8bdf181a301423c8384824f02246048083178200b400c8146811b005401080610112020c03c802d0032021c04287211b3e0e4c33482bb024e2fdc5e08bff181e302424b8415068602341e9814787d20fbc1c18c04811b094c24b82d50d761ae435e90f320fa19343e48147011a003c10c4669951e146605f80bb065f12b427441278bde1ddc6cf83930a96020c0438085024e2f6c6138c6905aa094c19786a9215219fc625432f811232b41a18411010a309c0418bdb00c202fc05d802d00320e8c1da83b91306326c6598383070a0fa48218479089a2fcc0c68041038639e461d41278bde152c044802d0032021c042841508fe049c6118c6505aa094c19783a7067e32541c284af20861d52197c089010e31940418bd50d5242a433f8c48824f152c04180850e4a1aa483a832f024e2f0c16a80e90f910cbe39286ad0d4a40c423f84150322021c0428c1901d2125c69587f706061362093c54b0e4a429420a819100c202fc05e8079010a094c197864701a6035460d8c2503fa16dc09343938a9602240428c89183a0e4c601832f191d0e4e0448c8901062f3c2f7802d00320d1482185ff070a13fc3f88c85080e0fbc3d34345817e2342197c18b01d211fc4d08724831b3e4452b40459f220d1416f40158a96008404380850b2a00542c5818d100e205440c8567065e01141a282ed05bd01160228806865f165440a88070a96041c022c7a31f221e540308089010601e404380850f0a367c17a8bcf191230746018c6108220d0c074821707461aa430e8045008614f2083c087010a041a0c6c087010a1dec0c6810785da041a0c6cc010ef633742c585f1010e021417680bb005204c42a5808900f2021c042851903fa1bac1c98c1918ca31841978c4d1882063420881c904aa418a1c9c089010602143348bcf191230746018c51188a0d0c0748251039a010c1c946698112021416a8c1718462fdc2088343057e1df43c18567145514662a580850e3e14643348c6b18360b5437546698a961c7c28c872d0f721e243b787990b5a0bd433484ff19151cb60168019077219a482184ff070a1fc2334c0bf0176020c04281c3089a322c5eb8c25186e06340b186688a3301840448079010e021460c8c6518c2317c2088343031a093c32390a507460ee463384ff2039) (ReplayFast.packedGroup 6 0x33620f8c12d02f707fc665412d825a05ec668412d99ae127466c9143199e331466d801500c615341da833f082a0e8c35790a520ce1b0476c8cc704c604b465e81991c9643242118cd519a6161c66480e10b5a0cc2096ccc519b6153466b9143199e0ed419f849d19b210541d186af20ce3b6466386ad206207c415f8ccb199a08040cd8cc3025a33220f8c1f1001e268a0bdd013003e3bf2096c263010e018c51b8cd502f60332005c19100ba0afc0058647217242fc00781f480170024005812c8cd31554668465f8396094489f432d865a1c5232dc47f08b519268818bbe8c5f018c0664611849a0944664912b198d14068349102893b018c8a1819d0a0242ac66781c30c2212746688cd5067e10341d98cdb002a10a4066824904c6099c663907f1989127625f849c8c23395c359848e82f70724126840d01c210a42118cd919a602040bd8cc10312173c6be417b81021034030855b0c2242943238193031e32f40bd8cbe8c230d0c2f4c3a30b9f153466d443b8326063c21d8cbc8b8b42f475b45bf9992161e1008cca887b03842d6843c8abf153489f455b87760ecc5df9143199d1296211857f094a0f8a28cc07f1dc5145611a86d289cf42f4271c01519b5043e000800b021d13663308cd288db449465e445b826232f222bc181213910ee07a8cbe885f10bc64c83bb1fa510be1d983b719610f2e28a83ca87e30bdc21788b685ef0bdc44243d7861618421c9ca07060629920b6c16d11e50e36421881d021620ea1c1cc7b1b750d361a68dcd07de33521a6c3f107d6334a198c3eb0875054e0a9867885df0bbc0d082e885ef212443641e9877a0aea0b6c62f10d1055e17b82fd1401031617e85ce805b031409285b90b06031430385ff03fa175c2e6802d1cae161c26185850e2a05b425684b909d6068c3dd81e90c162c3450e8a7b12b22bd417a813b02ae399a0f4ca89150a3c84543416d818a17fc2eb85cd005a161c2dc826b0986161427487bb0c162874544892f14f5031627d858509c202362578488805b16e42c18e57011a00b423a85831cae16e404684fb091100b62c18e57005a03143f881471fae0edc65a414787760ecc64e40c58b72160c72b802d040203147cd83b31f0503161da83b91efd02364848606805b031404685871d5e05b42cf8ca7069a00b40f480cc805b00640168a5f028e0e120f4c0c51fce05b465380db0b7206040d381a91c3e3ed47c681fd1dad05b606285b904023e32062c5b902da03120d9c3bf1fc505b6809820100a23dec1df8f86818b16142cf80c519420efc649847509f605b427040c5811a161c75780151a76160c2c2834d078a3b0406b847509f6031478f816d09ce197c0c081a71f5e39dc70c416d89620e641bf40c5873207ec00e80330709023600b808c818332cc1de8fe4811b160c0b6808d018a030403480670b0a1edc37a84ad096a12dc7b284eb0f521e947ee8f1b0a9a3f2a0b6c58502da005c3e087ad09a61eba0b6c4ad011b161432d89930e150226144820a802b05b41988089002a023418f87e70abe3a0c3f2408d8662377c0f482d314be022404681b3002907a60b681e9014e1e2c25981070e5e0f5c3c3416d83d205b41988089002a029c3c9855f1d061e3a0b6c16d05a60cc40468ddf002a022452f81b38366157c7418083010a05fc3a0880b1ad61d3a0b6c0890706005407f816d071a1d943a1811908b61f321c6c16d06620e0c00a856b0abe0e34741854908ae1f2a1c6c75902321cca0b6c0ff005200640af813b023e377c25d816d0dee023c372433181120cc20d9c083010a05fc3a187511a090226044808d03660054041808502fe03fc18f8119071a020c042817f02321bf407f8d6e871b116c3e341b3811a06cc044c08903d30e0c3734089811a022418f80a7020e07a41c9838c87af0234053810707271bac18f80bd01760c5c6c082f50dd10e3600a8e5d0e6d07a608387311a0a029c3c381e914be377c3d082130e9907a605387871bbe0f5c0f4858304261e820f4c25b0e99022604681e901120e341c980a71bbe1b9437b87130e121c646f086ea87af00543ce855b0f3d0e4e05380150b0a160c1eb85d904b6183400a83930ab61e3417b879c87271e3c17b879e871b02240f48383011a00540148019023a1d7c1c6855b0b061d82044c1e907060234014801914be022408e838c8113297c0f48ddf0e121b8c37280a701121bac10987188113029c37b80890106021c042808f1a5a33c41e6813b0f210e363ae872b0eb61d8c1e6838c83d31bcc00a808d0be6158c2b48713096e020c0148019010a12ec08f849103d23a0c3a041e983d228221c1c383054a02340148019072612bc26c815f023a0e3425d80150e121bdc1e6871914be11b21c6c08901060214807838d1c72059c67e44d9854a02340d986e287270a9400c802902460e4c0468083010a05fc6f280150e260aac14785bf0ee511b638985830ab61c5a1ebc0151022156c4044393811a0a9400c80290246020c042817f1bca0aac2e2828f0a920d6c2368772871b02240418085201e35d2046c08d07071c6c00a856b0de50cc638d80150aca1c4a046c0bb0662070c0df82ff05be0bfc3e780270ba20232198c38305fe0b7c7c883310a1216e21c1c0bb22f10c7e2578029003212cc08f4015802a02fc01683a88637))))) (q (q (q (ReplayFast.packedGroup 6 0x334402e800f0812108c214841d0c9a334c66c8cd50d620d0c23f855b074102de06c8133198a02a465e818b01ba334400780e300620004065826904c6333466382bf05aa02dc0bd8149082a10442498cd919a60f9c2cd84ea830f09640fd4133826600bc22f41338266336a0bdc0dd19a202a465e807d0316038c00790b919ae11fc66c805d21b21a7c8769075225e0b5480f815f030e0c8c8b48cc08267008c014800104ce04cc20480cc8267099c057854b015232f40c5807d01ba33440078ccb03fe188c5df412da0c60724661412b82f63312094c00f0c62331c03f89a681bb109c01883a881b70cfc66240b78cca42fc0e680b3857e07b2058ccd30a960e22057c0230052000402580cd083a3352054c0012139003e014824900460004054802f001e07ec2cb80cc8153003c124802f03f602a42138cd10846334c1a1842919b2107466a800f016e038c018801b004600a42a58cdb07720e8c3549075015e0b4c7be87c9004a03f465f40af81521674124802f000208c4663825306423332054c249004600a400080cc80e707ec012c55110e1003e1248023005200040668cc504aa33341248001001e0c842118cd3084e33441a1842919b2008c0128cd504a2331c12a8ccd016e038c16982e5197e1f2433290a50ab617a2007c42319a6109c668834308523364011802519aa09446638255199a02dc05980b1015e0924071802f0c12166411882d305ca330c65f81c9092e1f24332866b0c421b3401e84d5177e13bc007402580021074308400b849a07c466080dd084e061402f800b0a960ec41c48e57067a0d1c6698cd9199e356463d86a30252336a005c24d01ba072489f867d20ce19d40058cd9081e34a404084d88017109c33086dd0752334c667833d134a336a002c25d2191000e66d80630836000400a8cd709fe11341cf84e88003002c000800519aa000c66880c907820cc2000c00519aa00042058cd30006198466840018002002e5df800319a203241d48009803e404a000c00519aa012c0128cc5001601f40008009197e067c0d08cbd199a1a0c099400b80e633040028cd50096002c0128cc50302069c3218cd904aa093427791030c6619cc19381b680e7001466a804b001600946628181025a065c0cd8bbf197e333403e82550c85012e06d80df0255003e0f88cc08017152c0018cd101920eba001c025198a000c65e81a5199a09540028cd50332330406f800b177e0eec2068073043d002e00189c51979000e0028cd5081a00946628181001e330406f800308fe33640d481a3199a32fc34e8255057e01f41104003800a33540078cc101be10340128cc500be06040058ccd034232fc03e80730006191c852855b0749000e0128cc5049a33240028cd5001e330420680df0006012a039c0250b9e3312005c00519aa003c660840d01be009466282550b9e002a007c00519aa10340128cc5025a065c0ce819b177e32fc66c8ccd01b611fc81a4005801e3324002804b8b0e2efa010c2bf09f9003e064800f089a12dc4ec400f800a2efc66d800f228600842a488c2801f16ac0028bbf2286336c0108025198a330c0e4826b040a00145df81f1198203741268cdb199e012c1da8cd12026007c80a854b227e19f434290bf0c561a8434a81e70ada09d415285f306460b42002ccdb004a331400780d7198206640cb819b197a32fc66682bf093a02a432e9031000a419c31980730a9628ba0cac5b70899003e0078025198a06040ca8cd10a9a0ef44df8255199a08f48359102832b198466981a719b2003c064819521fa0cc20cac081004a331402f8181019218b431990bb210245446ac8673032a09441268ccd1992066c0d281a10d1216dc6608cbd197e113434e849709da052480081b6838f075c118400f819202b40d38cd9082a104c6688cd3069e003c1e18389199e0fec25384450891003e05681a719b21054668800f0c5a440a0d3c025198a06040d381a9197a39dc666400fa0ee454405b8025198a093c2a58ed9227e07cc66381c7001e09bc65e82bf199a06a466c841309b109be0c080c9018e067c0d38cbf19b2104c669834f0afe08c41f382d3087d093e0568025198a06041378ccd049e33640d38e77197909be0d48cd9049f104c1c48cd2804b171401280d981ba0364095ccc103e22efa012c6790302031c66581ff177e336c661805b0d4a19fc31a8cd90d2e0094666824f1ab2334c0958cbd0332330430d8691198e08cc0e88a288257332c0ff8025199a093c5df86a50c6a1a5c66d867f19b242ec02d8cc30cf2454484082a71982065c268869d04de0ccc11a8cd10d0e331a012c679210206040d281a1047a32f434e8cd10256009436244d1830206640cb819b093a32f465f869d199a0be417a812b00fa05242688646847b06040d281a1035232f434e823d19b119e631686790d4b336c2e280c901b209ec8818ccf077a45d466840739c4601cc06d83c3077a3354667901b19a112760cc819709391a260d281a1093b127465e467f835206741538cc08cf305ec5df45c5867e3322153c33f054d12768038cbe854f031c6648bbf199a0c9412780d7198600f44ee8233046a331c0e886870c6208ac668854b0afe0a9c669433f83fa332a198d175199d00960158025067e1554198433f806600ac01283ad0663171466841f5a17a) (q (ReplayFast.packedGroup 6 0x644f8425182764332127c2850a9216e42008246847b0134120423791ca042c42d423591e220dc085886684430bd47b4421f835e36920ccc199122907d648b88b3035e20d20f9cba917f225fa0f8c5cd0ba6071a0f6c5cd0ba6075e0eb8a2083cf177c2ec8a4a83c719445d041d19f22412a059c2550165051e1dc814680bb0a1c11f40398072289a02cc05d00b10736069841e838312b477c41a9831627b20d3c24d0abd024606982710121018e21780631f91067e2e485d10169066641988b0832f0dec2a44195886e16ba0c8c5110a360da203cc4cf00f1012e20e804a82f7121409241558aba144450c406380c63f8a0a5c283047d04c6098863105d105160858168805b00b47564133896e0dfa080c41d0329004e0e4805f0476010c03d867d002618ec315861d229e04040f1412380ae11e481f8122826309940fd412d8a22342208ec11d0c2d04ae186811d1e7904a62b38565162d047619b8311066901a6034853480eb01d41d4410f803a00bc08f40fd906223ac085886081f717c430b40e3a25a185a06ec2f506062a2206dc0bb03810366077815881ab345c1f78ebc816f014c04f40b580ea0eb2058c7ff038a3aaa057c6511755002e005863d015e15a42b18bac815f18f45da85330c7a0bea056c227048902a621a85ae812b0a1c2dc40938a4640ea03fc031003e0472007c00f1a6e347c11a8d3080e713245be4067850e0cd2031c42f0782328a030c2270b01016e328860a809709a46a1403f85ee0fc417e8303110d008e07282bf1019001e20780d507da125c0a2866b20fa1af431f83d3000e024a007c00f1e6e08e4770400f847608dc76d400d84ba0b1a005c5030f86142c589400588fe375a001c299056900060018cd1000202a465e8191199a062c65f808500d2064c0fa400180023354006800319a200140308cc5049a002c5df80d9001e333c01f83c1134e043c04080b0801f000c6688347000633441d48003084e3342000c00d00063344034800500c23314126800b177e036402d80010832336c00a80cd04c6331c03f800f0c8e146485d854b04f6406c667400f8006334403484190002336c00a80cd04d2003c666400d801a33640028061198a093406c800b177e02a40118ccd0006334403484e6801b00140308cc5049a03640058bbf0152008c666800319a201a4000840f082633546698269211d000e0018001009602d4098800c8097002c5df800501b20184662824d0b9e012c66d400d80c633540028061198a09340058bbf01b232f4033854b19b6012c830841519a63364006806319aa128c139406780c633540028061198a002c5df80d90002336c2a683bd00ce331c2808ed880cf1edc51b4063800a0184662824d00162efc06c83bb081a173c10f406184ce018466a806719b6000400a90c880c3019c002800119b600540668063084e334403081fa80c7336c334854b0812002c5df83c5000a16b406c80010852108c2cb8cd919a6445c35790a50d2e1b0421e873909da33040e18323138e09dc6638233026900166648cdb01b6001400a80010a9a334412e8624800b1bc4002404b877a087a002c01500162efc000800504ba3354066804b078a109c2118cd119a6445c35886370c92002e2df8cdb002a018c0058cd5000201cc20c80cd01b209ac0f88cc10006099c1318269198a331c66683251986273424a86c3057e116a039c00b19aa336c00a81f11982018c0008cd100e61074066826704c609a46628cc7199a3b6485f86950c36330a039ccdb002a018c000854d198a099c864400b8256000c000845b049a036466d81f1198206140058cd1081a0ee4516400b8016330a030c42319a610a466c855b06860204030804b0812000c00081d1198e092c21d8647214a196c1d04023997a0644236401783123562007c19108ae32f2006ccc1177e00340078cc9199605ec05680b500ce39dc662400d89c60004006825d2271003e05680b50002019c66286d5002e333488187150c660c8c33981b709da003a006ccc1177e332400680012271003e30a840909d100361338269198a1b546664003800200a40118031015232f406e8cd1016e32fc07d80fd001a102420a8411081a33646698cd509520f9c1ef857b0baa184c80b80951982052c133825d04d233146648ccd00061b545df400d801a336400780d9015e0974664400f815232f466b800d19b2003c0c28191198204a4666400f8266333413480e300e6331406e8cd10b9e01cc662800f025904ce06e8cd1015232f40398cc5057e04cc07185cf001e01cc83c8cc4826704cc03f8263198d04ce0398cc5015232f402e800f0c8e42fc1319009198d01ce13380b7197e03f407d802f00e504a6214861521dd02be01180290002012c066841b19a900360068cc5015232f40c980dd19a211fc007833f1992332c06c81ff015e2efc661803d00de18dc09489a70d62152c71b40af83fe336c1de8bbe801b0034664825d015e038e05b8cbf006200bc03f8081198e04cc66940af801a332412e80af015232f40c980dd19a211fc00780e30d19003606c80a9197a064c06e8cd108fe003c2e7800c8267108c2bf823102aa0f9a006c2c3001a0e9a05bc029032e332405b8023000203640994197804600a4000825d015e04ce09980cc82f70cb46664133815232f40c5807d01ba) (ReplayFast.packedGroup 6 0x5062aa8206820712f400b40fb854601d200bc01701f60c347c88103059e0e8a081c8bb002e03ec081830d028226148844141802e03ec08181b902820c3414481bf067106ee08782b48373005c07d8103061a3e44144833903760dba0a0c289061a3e4419c81b906dd040e46588c30206050425f821f0242124410a8ddb028b0514413421f802e0d4c07d4141820612440a088c3042a0fec45c40fb9176228410f899501f50cc63788330823b1bc408e412b8de204aa13bc6f104ed0e8e378865480971bc402543a18de244da1cfc6f108810536378814c87131bc4864436f8de20e7a1a4c6f11351044e378811286831bc41a443098de20c2214ec6f1053906ae37881aa865b1bc47c943078de21a9a17dc6f10e790b76378913885b71bc481340cd8de2033201ac6f100690886378846081f7088407d84b1043e12fc0ec8afb12ae37cc579422183b22ba210fc4b7043e088446188b906da051423742919b6e36fc23f8d60844312e4413421f8aee085e46581d99cba22f20c8c4ad15e505160858852827f0db445c41039186040c25b88c31cba04fc58981b11b6616545854141889e0dfc069cb1315a206c40698afa827f39742568af302822b42081cae91bde2b9a00bc017095a265400b84b101f62b8472e8ad281f703ec09f84690b7a17e4081413f83620db472e8ac6808b09b40224109842615d2081cad11cb62ba207dcb031cba2b92069c4351fa5005e07d85ed20b2034c00b8ad514d62a0c25f83ec802f005c07d821703b2042409f858b02062a1c10f894e8207114c08189cb12960a4409d82db11b633ca081c4530322040c09d82210276284c4de81af0289040e4a089550206251a0c8c9d70b4206b450a413f9292272408581ad13fd04262bb80fa82070a443bc40fb81a603ec56a8a6b096e2b5c25f894d133a2b4a07dc0fb15e6401450840fb81a6005c09f821703b20c1c16e8953142a177c14b87b50f62114c1f48d6f0902171c08481030682064407d413f827e29e216ec4530b0a24ec2c58a17160e0a5c2ef87f8842f12fc06941d9896e034a09fd00513fd005e09f905b027e034c00b8ad514d62a0c2bb89d303b212fc4a641d98276267c5064017827e034c00b88890aee230c0ec89d50522325c17d41d9897e114c240853721860cb40ec89bc802f04fc069888906de12fc00b89d51c12253a00bc8c906de12fc229801703b2209a00bc3e9042e04ec2298cf309860c0460082f30b5e16c486582dd0496272c3ab801706510dbe25b836f150e0bec10fcaeb043e28421b7c45307dd076609d8cf311b63da209fc1d901a604fc5278af306de29e210ac565119104fe0698215027e2bcc1b7c4bf096e0c1e4ab8afb02761ecc2628ae885f712fc4a74217897e251a10aca790bee177453641d995be2b6457085650bee1774569413f827e291c2fb413f9bde230a069c0d3027e2b245348ac50b0a2b3c229858b159a282c14b87e2827f034c09f8ad515b216141d18adc827f034c09f81d9074105061d18b10827f2bb42c28aff0ed603ee2c58afc81a722e445f80d30746034c1c48add1dde1202069c389074a2b6457f8aed079a114c58087b50f62402c806813b027e050426187d512a62bf407d84b90ae6085c10a8af70a3a1b44263830705f60dbc0699070874b29d45388a6f07470f348324389871216541d183f1071217b41d383a520b22a0a1d2c3a7074a0e8c09b83ea874f16541f343a38b2a0e9c53443898b2a0e221d0ce5b15c50e2600583a300160e2400583a107a60fe21fdcd090b7617da1fcc36d1ca62c221e9c36d03b20f4a1d8c02f08c90e9e53883a714d50e962ca83a5076229a41f8cac51592114c5658acd0a220fbc4e882910b8e179c56343ef859a0adc07f846a87630e941f38adf15b22b6c3d58a6b07de2a0c2cc83b087df156456a83ef01522b5a1f7c4b907db253409d83eb844228321f3c8c306da0f9c2408af087cf230c1b683d303b2230a1d3c36d074e29da1d8c6f10bda0b3c08e43a58b2a002c1d1800b0712002c1bf83a106da39bc1d283d315e10e961f3836d074a04ec6d983b087cf2c4c40b8b0887a736cc57743b192aa12e42278af9086a3f5a1d3cdb314e50e961b6904114d90e8e568881715990e865818b011c0e2bf21c4cae1102e2b6a1b4cfdd1fa20d3e24b8e6e83632b840d88b0285b306bc46040fb81f60bcc16c85c30ae90d0e25d8120861f145c4fc4263897a122a130c2f51002400204dc09b048d06d60c481b482570c347c8812a823b0c3c08e4147828e32d44cc8fe684531604131822883e309840f841478c72051c65342c3939e427c6004165858616ba0b1c34302ca058c6c4434380020584688433f961e2ecc7108bbc86630214655432d928225142b38942864b023c00041b3876a06ca18ecfdb1fd60ecc7fa40df81c2037c74e401789de005a05dc0bb014e0c72190cea31a6e058c72c40d581aa3b320f3c5dd03cd0c461b683f885f710d42d942f7880a0af216ac42300c101be24c8cba807301bc01c803b0001005e20580df002e10e2163c0c908990b0e1f58572854f06240c98dec84f720d408588648423084400042778622185a13ac03b01ae388a139c0d7019e3432138c0c9037909be22c84c520a1099e40190930d5509960628a7a84b31074226425393ea345c0b08d028033))) (q (q (ReplayFast.packedGroup 6 0x3dda1f3c48f043e12ec210428b818e0a2a1eec3a3115d0f6e04982b7056240bc2e985cd0ba207541ec902504be013c7b282290c0201e42488661007e3e9c64683b71f610f66049902f095e075401f84e107a23de21c1c931121a227449188df1bc2212a1bbcef708d50d6647f88f11246396c46f404b8512012a1a6cb5b1bd62c8217fc1df0c1d0b7e47f905311e10b261648b4085972e5c6b78b6483c70f641ac40af8ca202bc0f184c517190b265b48bb9085e2eca14ec4c5165509f670a83b31c3d01a68be859e80330064034400797ea32d45ee8c2917c232bc073800684cb3eec1e08fa68357125c65741179da20eec76340d3889e0dfc0694107869a0e0c6dc40938e22024c08381172025024e08384b9020e024c06ec4bd0911024e1658107097e024c08384bd03560b2425c841f088a085a049c093020e12fc08384b9020e12f40d5844f01a7096c06e844f01a5096e229825b077e0f0465c425b99620f0c7fa41ab820e12e425f8840820f0b24083411d919222e421a88c0820f04741fd811d020e12ec12d8289096a0f9a083c1ab023a0b7c132841f056240bc15b8399020e01a414e807908f20ddc230859e84cb0b7c0d5811d1eca0ac481782b70416082408385d3053601e408d827d04ca07ec17f866107ba0f6c224814685ff14a417f835885bf0b7c08e442189c20e141e88ff2870b118c48b843311a9019e0338e5085bf180421e86068357047425a81aa8407110449a41bf91fe243426989368357047415b847b056204741c284bb040640bc16f85d108420b2c2a380790fae33b42538419037e06aa210c44b091d0e1608e82b105360adc08d8203205e0b7c132838508f20d1c20283770596119403c438588420b2c08e82b10976113c2e88547205e0e121f3d03307cd080e101811c88cb113c2cf44218842123a21ec5cd0879099614e826488c710c421b88dc823b0b2408e82b1056e17342e8804f01e1047608e82c904150476164811d04fa06ec12f902f056e3d94812801f1dfa35fc359848d0fae01e2230c41d0891116e444886f1492233208ec11d0592115e85982b6823b0474164808888a73f6c7e983c519310e166928078867f015c1c242ff8aaa343a0dfc509037d019e17f8066823b0474164844b091a0cfa225c2c913610cfe7ce809b067d047608e85f3091a026c1648f9c888b0e0422783470b3d110e018801f023d06de06381be831b035c0db4147831a051a19ac33b135e0cd21fdd01302360ada1a9c3fb06a5004e0e4801314a510ee2cf840b8976113a1a9cc831f360eec7c6426583b20aca08ec4211196047421d842100ee09941a9840a8883159c491440b888223c208ec2c90842102c083811c881712343889025003e015c02783ad08163e0221dc9350843108421d44418882077443d444183ba24945248894887f158448e440b98fe0edc7c4433f96222ef419f8561081609945dc443d88ee0aca12fc25f056d10ee359807688730d94820442f8ab204b21bcc379053909ee69f88a4828709ec47741138286044a1cfcea9103d08fe11f82470c6226d2172cddf0a823c342a4837d073d0b864178e2d115903762f980dc83e30b840f8417785ca05da011c05f00450d267c88348831f072436b4007831e001a187c5e7061d099616485210a8a1c4412fc0572049080e16482b702360d4c141820304be0992214c2ef1e09080e8098202870f015c1c343f986d60d9c467414d8be20532132c3f9048105360a68264817702f405d441f80ae0ada112c9910b61088604d85fa823b0b242f8859d023906e6110822503710fb614285310c620fb20a7c2a1062a053c178415188c6137c0a884aa881f17e42ed840e87df12bc1e841bb853606ea04ec01f0139012e19a85b900960cea04dc09b07de3a9c4624389894e0e2220ac531050a18c4208c7bd048d103e2ee85df1485026e1f790050ac621f204bc09b048e025c3ed440b802a1524388903b080b0de414d81d8831b06343f88c93077e32821fdc4a118fa0ef47c343f9839e082a1f8c12100010fbe741812b002e15ac2b483ef1cba2e021f7c58b025509c6138850c87db39a410340f181e2047a1f5c5211b2e0d1c79243e7888e16e21e9c0cb08950e7e0ec839e874b0ef41dc8bee874720c40d7891280cf025402580668633110c0664303850a0192132c2210ba9094625784e083b3046c0ec41e7868e3bf20ecc11500690646077811e82530c0c3b8407983b204a457d8017162e29e450d85e500f22ba2094c1d9002e2c5c53c8a1b0972255c128819081bb293c18c8017143a383400b8b0502522c52062c0c501ba28120edc03d085904ae0f385f881bb031406e8a62818b099417a80c51439005e10b85ed20b2005a081c1af19c5005e1d1812b042e17b408180170b0a410c01388a103b623021d1c103002e12ec25a828508b9076e19c8826825704ac10b88c3111215dc0ed88528257040c00b821703ee12f414285b90856209c450893f1181040e00b83a3043e17b41d2810311820b3c0958889117a267425788be874f0b3c09543a5802e07dc10f43a38746337410f43a39142005c10f84850206230419cc1af0cdd087e461821f1192159446541038206209a190cf41062d0a8e1368320843f232c4ed85f6842b3e1430b41f78bda410a0edd0c303c220fa0dcc1f703b5) (ReplayFast.packedGroup 6 0x88402b84b5126a248c165855900b5015e110802907da0b34029804f055e024c786854305ca15242e4805700c6064417580b705e6091c13583271169014e027802907da0064166822101260e6449a8053024e005c227848f1ff63fd2029c053073212d40788102817708047344063944204d422f820704f2289418b80c90b45013e16680290006088404981de8053006416680bd0052047c15780bb018a06ec2218131070e16140d28f0f01de064402782071e960704245801703c6018a062c093023e03fc11082cd0189047e00180bb84420b3401480bd0126006405d84ad03d902ee2c280ba81db0cbc1de8be08053006405e82cd04420e642a185490a1e14942c980ed00ae11ec08f859100520f84066815111be24c46f5890c81db150c2e882b4817b0b3411080bd01da0d62081c173158103b605e8103021e03b415782cd0442028c0498399126a212c44188b511be24ac47f88f1126220dc0de826d0a2e11443f1808f02620c9c88682b919c1040e1668221017a0d64166822101260e6400181bc817b024c1668221017a03fc062c4b5116a212c46f88370206246205ec4b5017a024c16682210146031449a82cd0442049e415892a818b07140dc8b45137625fc0f9808f1a2d02f61cc854900060ad42e680c5017a049c512405b8592144c0fc805b02ca2c820fccdb30565018e221898d075a018a0f6c8b5123220dc09c904c83bf227405888b4837b22744258883116a39ec49841b9916a212c52d85b482e72adc55d8a93085e2a6a0adc15b0342055e0d186168273227417a888280a7297402980ac823b0e1408e412b8422363a080c58b081d03c644e80b1947e220a00cc09301620b3400c810081b3098c0ab839281a72af44be8c13174d02be4f38bf480b735bc237836d1665006600c809301a5009678781a501b10066058829900320b34110802500b60a1425c84b30006091c0b982eb015e0bcc17f893680b7009409c835c804b006414c80a700b60a141238003039e014c1038553004a15440dc80f080b7024c14c80190b1e10a409c822b037612d40498299027204ac00c858f085208ac019868f016206ec79285d704420b3449b84af0442016a0d2c0c704560bba09cc583003302c41668221126e069411080b1059a006409c82211255069604980b104420b3445a40199d06006209ccdc7110503d607a8645034a0baa09ac201047904ae0fc8135085104a60b3842c820304ac1eb81de8033024c00c80d381620b3411082028033006425c80b101a607fc10081cf03da08a4001810102520902080c09301620b34069820103fe07b41108229043e073c15a85a5027206f40804229a166034a0f6c1cf048e42cc00182b50b9a01c429482b71e49034e00c84b901a504a60f682b48203040415140d3803212d4069812907fe0dfa094c0930452075405882cd0252087a069c0b1059a087c0698133003108a600180b1059a087c221831d0452078e24681e2854720dc49a88b50546212a114c0b1063a0b34069821e825300fc246812883b3003410340d3891a096a03cc92306d623c200cc0b1059a024c00c80790402123c069807703b2073c85982b50fbe174c2e685d1053611f40288341048e08a20ecc0d305b1006604980b1059a01e40ff80d305b242cc15a8071091e174c23e84bb00a20062069d0b3000501e605882cd091e024c05882cd00f202c4166848f01a602c416684bb063e28e40ec83470876087a0ecc0a703b2000a18fc44f04b6087a069c0b1059a024c06982d9892201e616c807881a702c4166849101a612fc0018443063a087c3eb8dff04b504fe45d813f11850c76221833e818b0df41bc40b1816212e406242038406220c49b82fd11690c2e22b818683bf077c49b42d983aa00fc0808fc2818b40bc062426984d238a2159c7ef1771097e288854e818b0314058825f084e0ebc25e84890c09097e05884bd0126075411083d70966097a062c0c5097e02c2062c9b10189098e53f8ab305ea2962062c0930162098c15984bd04fe03141bf84570fad0ace0498263089e031422b859e84c7098c05840c583aa0312060c0c1078a391465241b3863a06cc7e983b91f91097e24384e1015e3f02104c25f05662d8a0c3c20b030e082215bc52f0cc20d4411442b386ca0dac59d425f86ce0dac59041df83be1832101ca31125504060808202816340bc058809303aa00fc7bb41e39bfe1f5a094cfa7191a0f0c7e140b1936202c424641018ad615a449040b1896a02c205dc221070502c604981c50162029c05d8101063e1ba438787270dd604a438441018106021401f8cf70dc502c604982210562173414c81010c0602c2080c48902020ac42e68457131e0adc0f182d9095e180c25d844f07cd078e08082b705620a6c0ec829908ae024c0ea847904be078c25784e107a200fc7de8fa90782323a0f1c2b10ba6115c4c785d103c5040681781010126088430380b183aa3ddc18580b0820312248178100852f246460988b48203024c15986070202088444e8883052e0f6a159c47707b20aca1edc221007e212c44e8d9312610f662e68601091d0b662e884050a8d099616c88a084bf22f4450886f1182320446641e3889e40640f1844c8203024c1ed82b1056e0a6422b83d9204a097c02982470912116c01f81d50202099464640c5818a)) (q (ReplayFast.packedGroup 6 0x4a65c38b71079a2ca2076c5330b5607a2067cbeb03f60f142828dc480df13b41cc805b096e02fc12d80530a4e14842a4819f0b92149482289870ba205f401b8055002200e4001903f0be614cc0fc81fb00de033c1cb8927120e0f3446c40cf97a630cc6038c4702ce061409e823304721bfc631406f810216ac067806f077a06d409481db02be059c11b88ed1aa60f3c07641298252346a076c185077a09d40ed90490c5a18cc0af80ed02ce42043398159034235040de82f9031906d6673816704ea42ec70e8671036907ee45f88c7079a22e2037c0cf00de08640fd81e91bd108660f48ec483f70204209847f03263a0482f8e23049218b431a90810d9606f42b687f303f63a2a037cd1500de3432067c27301ae033c68a806f88fe337a01cc1f900de278c01c8ed51abe38ac10c8f0080730a9c01c847f1aaa3b1c77a821982ce076a01ccceb1bda37c40b3821c8023014c2e480030a92411425b85d102fa015401b903f0a4a261c290819f07323c642f9825b017e016c29984ed04360b0401c8dd31fe23b347f08d5b1c4a0a9c0084039843616ac132803902be098c1de8ebf1b86059c6a6403984e20ef401c82190add09c675f842d1c2d099610d8c35195a2fb464f8bd518120624008c47f0021098e090814500020aec5f64053800612e411084b5046a014a12fc97d12da0f344b04019803224c212dc4b70a8615242928051096a0e0211ec00301e3088411a40bf896e0e641fb84fb017e136c26e8cdd0972093c11e80f1074108f625b839907ee13ec05f84b9049e164c66e84dd0b720b74078c0a3047902fe27d8399017e096c13f867b01e1096e05f825f04c502fe12d80bf09d5098e1cc80f084bf12dc12784fb000619ec11084b50225096e89382da80b7141c284805a847b0884069c0150ea61d1440a87c501a61fb2116c23507e108a61df8be88447073c859817e843f2194080c21f0202219a10fc22319d217b482c821e8447040443384b70512087e42e8851097e04aa0eec8570b2a218c0ee88528427217c74188608423216442e8f2910d1058625f885481cf039c0b086530755083e1ff8447096a0dfa104c49320210396072847f09ae0cca101c265104d07e67ae88f48023059c336801083e705a40e1416f8bde1232062c1af065603140b74115822a39aa0f6c095083a0c22034c06904b5016e001822100b505160a288ba80b712b425a84b700b619041cc85490fb6150c741917d03d9016e25a84b706fe16e4144805b0c0e3374100825b027d016e25c84b7096a0dfc02d8121046a36f20f6c0510a1e167c5688af31bd62c420f1c1e303da09f471341ed876a0ee470941e39c3e38641df8e0e83bf3c3422f412b873e19ba07fc0ff0255045e08b81df077a0ee461b41df9d820f1461941d389261382033c2cf00cd07062f282c4837b039416b4117822e30f20ddc027045906e600182d08363096c8b087d682c7058c1da83c3186503ee07d83a88323212c109889c82e70b8c3494169833606746004165936e23da0b1ceb5077a30c20a9ce57075e287c138415186aa0f7a0a6c68b08f904fe466886f026f3844450413597c204641dd832e801300241d64131883a169a093ca4d1095047e52d89348237013c19783b30233058c71d816319fe35da02bc95100ae25ba03fc07f1ad9044e089884a822b0d6c7b2411391be048411a80a3064a20da060c0c10a3d043e21f88c2820713e427889b90ffd03fe000821104763672031c55d00c503c606380c90b5103460688f0681df0a341ca8eb100c9034e04783cd1ab502f646b88e906ca230a05bc3f9027d011e00189fa8047011c01140ad844e0e3c36d40a7844e297400d801f095e029c2e88e3309c9029e03082d507bd00d61be8034808b068c0664029828e005a012c3b103a5006648683cd11bd000e00c8577000612cc0224003803201140128003005202dc14c80a7015a1c14111859d019902b618980ac816f0c540a94003812608840018045095e12b408780ff00520a6405b8f0f026e0a5c07740b7804a165400c4045800603fc110804500a502b62ce8306808b009401480a705320064001811b022a05342398a608007000c014c025041e00a425f822111be00a425e88f1004a12cc77b84691c9e0d6c3f089228053024c11081ed096e009400c84ad044200a425a89230b2a24c428983c7069900a674180259366011420a8029017a12c425d84bf053202b40128002815b00642c28045817a0a641108045073a000c25980ff00a501161108093116a02b40228029096e024c05e800301fe0a641108a41041a03c419482f305d604dc069816913e625ea056c0ad097e00a2056c0bd053200a405b8045015a139400180990321011601484b7012608844258837116a24d4022891881e30e8c4f98198817b00a425f80bc81df25948298966818b09ac73040bd812600a411084b703d902de25d802880a70ddc47840298052014c1584063872e097a02dc2090361015e21b843312b9014e14d830a804b043c012404f941e280c0004029859a00a4027811904420d64166822100521c8402782af0225013e166822100520ad42e884bd0a860d62014c22100520b34027805706b212bc029405785ca26342a44053859a0884029805711be23fc486891919de24c202bc053009e03fc01483ed059a) (ReplayFast.packedGroup 6 0x23a088c16b1245023e49580b100ee0c0c2c280ef073201ec425800300b6237c0c583230e3a248c0938e9f05520ab41b0836d06e20a54149861911e2193c25a8111097a028c0df84e11232023c0d781c51a2902c6001805b0732430c058812681df03bc02584bf0272062c48688370276000c865805a822b12ec11a40ef897e03bc25d88f081df20dc001805b022a248c2fa884b01de325a08ac00300b6042c08a418b895e23c425689190646000c02d848b096620dc0e28121181505f6741892a82d707848508882815302a447f40818362005a03ecad115e62c446778afa80f701f42fc807a80fb01ec2ee85df0ee901ee0c6808100f601f40b5873b0e7e3ff439a416b83161bbc03e816b0e1901f625a8003031a05f4370407b80de062c03e807b036a06b4257839b0f3506b60da816b035906d60c686e0835b12b4386419f895a3b2a0c5c18b033e12b42668706833f062c0cf8125090a1bea0cfc18b00fa020425684b50fd60c043e8418d8972062e0c5870d00fa1c1c87387008317000c0c584b30dc1062e257817d80b61bec03e807b073505ce1e5825f12ae25844b884311f1d008e7268de31aee391c0118e6281f303e407b85d482e317b405a4163a186012a0a9c05b21ae012a02fc05f0d9d04fe17d8276826f207441e81af108d042625884e0812710dc00b40678496072c4ba404b8096224c0848067113d012e25b888b002e04fc44a83670006016c04980770a7e012c09b413f802e222c0498011026f1e0444d41098212224c03b85ed026e226c09f9043111904fe0848893002e004444a80930ffa161444c4137802e04dc446888f1a26410444a835b0fc2225c1878f65113104de08484b511250426084882300ee04dc19c8886826f416c03b4109821222642c280171136024c0ca412983c2016a084c4b31122223c2628459201a0422049c1290126225400b813f112e158444d80111126223c1378136827f024c74188948127024c44d80bf8ace005a049c12900ee223c00b855d112e02fc359886b112617ac049858b113e00fc3074137895e2242094c88d111e04a444a84510dda1522094c88d0006016c435828f192e208c44784511c9e042625f888a8127133c2c5889e80ef227472e888e80cf3ca4447404b802e012c15284b7097212d425683f9071a210c6d18844809712d425c8533002e019c025837f050a16e4282867b02a61f5c0e78e1a80970a14674401790de005c80288ca802f012c46380171186024c46480771eca03ce14482cf2286082a00bc173042e005c450809300ce232200bc00300b6058c1918533002e233404988c90096231c001805b03c220fc181803f1cea21ba049c21700ee0b3c3598093107e0a0c11f409380ee1acc462809300b6012c463887f0732230a03bc8a110de01dc46680f31b8e2312079c8a10006016c4378077119a04244618e97107e3c2c135804b118e01942a588a10006016c4378077119a0bf4785828f0096222485080f30a2a0702084c04b0732231a03bc04b118e0e6400b404b842e15c409f804b114201dc4668129119200442c580971182231441f8517021222241ae82030cdd04a609f81291d06077a094c217027e04dc41f81710a1e145c09488c482e3000c02d813f02e212fc2a48197104e0d6c63688ba82e321bc02588a10006016c0b884ad117e299c45e41718b5604740b84137826e012c45085ab042e01dc46685ed027e15c4741841104f23bec5124137842e01dc466877b00962284135826d040e20fc0e78d5680ef21bc09b804b842e15c43799059059e1acc2f6804b00ed04fe10b8017118623340be813f059e1acc03388c5119217842ac8224827f005c09f417d918605ce001805b107e07840b1d0a110dd058605b8d18819f058c06740498076012207bc0f7058105560c589ea828b06840b9413d82161fd47354097849e12f404b412b88ea0dfa094c5ef07d61512080cdd90782370204bc24f050a025a002cdc5000a359207fc00f01fe34642b3814281db03b44bc897281db15742b08976809301040248bd0819f3b1c75e83b7187902a62578571121a00647fe409b9106000c0d6805a80df000c02dc05500a6270c82d886680ab016c25b805480b7214c0298055043e12fc037405580a6026c42f805510ca02a42b3885280ab014c04d885f1386219c02d80548137026c02980cf10ca162c43080ed102e219a04dc0ed0136219a076c053019e219400880558b0a0152067c0530b56270c43385ed019e410c7418853089e047442c8d0f0cb22182067c85510ae214c21c8858817f17bc821405380a602fc43280cf10aa1e044294053817e21940298852819f033c43440bf90d202fc067c4b7019d02fe43480ed017e033a076c011019d0156108886310ba040442a805510b633bc42c40558966015482d8850819f21747948858817f217c42a8859096a396c42b40a99386219c82d80a9096e016a054c0bf10ba02a40b040bf90a601be42e881f1872214202dc05b10c207dc0ee858b10c9016e429815510a90156095885c80a715842b38212802312b400885428073051407e8397082d004625b854900a6411481f82c1002215240299045096e17442e4817d00aa17fc29289870a42067c29385f304b602fc02d839909da00e40378001019e03b45f98bdf08fe04a42a6845f17c9)))) (q (q (q (ReplayFast.packedGroup 6 0x2fba061c10117e902c62f6800301f502be68c814301fa21fc1c6408b905e394c4184077895a002a02ac4b1001501162b08016801701540058077121e22fc022890509720034481890b1d0606542b0890680ef002c25c89031e5223d202ac2211219002e001800b00aa22a4110808b00ee02bc482882d10ee38444878cdd090a04f447240af801622a443b8221011601dc0228e11121d022e0458011001a02bc0228904815f21dc48780af07a237ea045c90b011602be00588a88117240c4168c39117d002e1e4800b11ea0494045848511ca022c00b8439096e234a045c8f50116240c30484e1099e005c35982cf120e0e5c6878f8a815b05a48bc81f280c7072c03140ab815e0e946e440638186018a054c34b0bda002a012c02508bd025e4c48981132e339449c4035805a0b3c008402d8ef60046110800a801b00d40068011005a0d1405582da805b00340648e8300220424006802d0022111a041cd691c950036320800d00220232006c0830512025c0068e830022190424488fd202600d468780a9002d00d604b8011006a3372054c3d10181020e74180830a91026e25d845c81070e6432085b9083a025c00880830d3216a401ac0350911020e320801106f6122203ec4bf0241006600c81a305b501ee0d182f0806b00d425d801108b900d625784bd006a12ec0088591088e162c2c2809b00f6123c859806880f722f472e807c806b12bc25d80110b22026c2c2854107c20ea403d80ad0442020c03e85850976150430f859107c2004422380a304423abc0b9835302b6150c31785490a4e1a3c0a780348107020c2578221015101ee008861f0b2201ec09f84bd01b502b603d809b037102a6042817f01a5026e30f85ff013311d42a4407d80fa22f203dc5930a92161403d837b00220e24676407b810a132c52b402380f6008a02fc07b00bd023e03d905e80f301ec6b1406380f6189a022c609008a22fc2c580630aba241a031c609008a162c2c2808f0006018c4f78b950a7626aa031c8bf00f228f42f3806280f3023c03c8844811f17b482c8609008a161404784bf105a023c0548609008a12fc04c840117e1026604780a90132182402284b71bbe026c0b4858b117e343c80980cf115206bc48140a98c12011404784bf096e377c04d80a702d2162c45f80ad097602a4058804f06d6239c19c8a968163000c25f8342815302a445f40ad8c1201146ef809b019214cc1078bf0815325a44b5817512c5029e0d081a31801026e304836f0089023e304804517e2182404d808f0c1201142c285ed0b1607bc0c185fe8143071c1d882308137182402285ed0bfe121404ac591088d023e4ca890e8117416c48740459216022c4728045117e022c001808f012a240c11b84b91059025645f836b1cd50116022832300060152022c045117e022c5ac836b050211a2022c06f1152022c299890f0bda025402283a714f9025645f8d1311e9022e45f890b0116240c047c5670329022e0fb890e80cb26146e8405d9e5e37dc7488f231b363cb40c984ef01c901165a982d304422d6c16786b316aa21fc4cd8283148a192c0cd877b20f6081200cc41b0089002e03b89190136017449880a90006002c11a82de8017002c02e84bf09660062005c00b041a0174498830513e602c2005c0650016052c45a406580ee0174498800300b6212c032808f032208e4045408f80ba24c400188f1011e049c2bc85c10a2e24ac37687e0811f000c02d816300ba000c02d80770117009c11a82ac80cb019425f805d00ca022c047809509660f9204ac01f0141023e02e8077011e24c40138191012a12cc1b9409580ee002c45a8ced023e34ba047c027037608bc06586de81170174498807700ca009c0c880030116347469681271e1a08ba045c05d00ee019404588df1262009c0c8808f08560fd2047c077001622d47a48ced023d022e0138f4f045d0196001822d0226000c11a808b07fa01942a481268117000c090823500ee12446e74077896a12e441b800300b623c4672888280cb000c156805a80bb01741cc892280bb002c45a800300b614cc032893700ba220c0458077061a02b409390a08117220c02e883711fe000c02d808b19ca23c2045c4b5095e24644ce890c80bb019449b805d126a12f447884bf11be0db42ca8db3125501e60018e9700b5019644180651492012a032c0030a66002c45a808f135a049a02ec00300b6017442583990221017600588b5050e0174001805b0e4202542c490c300ee089c0f6834880bb0e6400588b50006016c4918127050e0194331805d0096022c106807911e212f4257883706ea243203cc00b116a01e446f809508560c4203cc4bb0006016c00b88f100f231b425f883680f30d6c7b28078811f000c850805a8017062c486800b1262023c49185130006016c47f8459123e220a047c08f126a000c02d83230022246405388df097e20dc0e2819711e204842488c0a816305f4491408f8136023c491800b1262062c00c90648137026c00180ee811f000c058808f097e20dc07780c5096e2462077c4bf0229023e00589310316006404740b190963a0c49580170ac21be2053c00b1262062c48683cd011f1f540be400b81de02c403b808f02720e6449588df000624d4491800b0cae04b409388f1097a029a09cc595126e3844441408f8b06) (ReplayFast.packedGroup 6 0x17fc2f784bb097a046c051800d024a12d40e2800b19ba074c2e68003025200941ad847b0112045407a808b00fe278c76981670ffe134c6af407f914e240443a81650e8d009600880030bfe17bc25e807f004a0202094c0110cce106403f902a8237004425e811b0c0d04560088cdd024a045208fc0e3020e0d8c075411b8236004409284b5001612ec2ff8cdd0b9217bc08f8401041202240948285048610748a08061022b075408a412980223374093c3d30261047e05d804c8237004425e84bb0006045c03f85ff0bde02ec04041178c0e0042026c0110bfe17bc0264115807e3f0a089c1e109060aa2088c09309f104260e98f98820f03ac51181d2820306944ef40ff9cfa3fdc24b8fee810f2fbc6ec80871b8903ce6548497196503c67678ec9092e38ea06dc09708d101a62118068817b036c0084033806602f206dc4b902f61acc167800301b603be09080e59b6203946d4917d1b56021c8a18be681cb02140418daf143e36aa06dc4b9000612d406d80f10a0e049206dc4b9096a036c16786b3000e000c0b680fd0bc2381419b40db897212d411e40d3997606ac6144095812a3b047688087186d02560698095014a30f2069cc33011a3b1a067cc8f010e3eca066c2e1017e07d2044c011011217bc23a85fe81872f84043832e81130044066800d0032030c25a842b2286022406788f9124a22b46408910819f028447d8019125a244c26784bd07ba13da066c4b50815030e061888101e60332044c2cf0111033625a8879003210ac25e888510ea21b441084cf09e9030e2d584b5008a02fc227837b12390306246816f0c01005e1c88016816f0ecc00b40a58772005a04ec3b7002d02561dd8016811f0f0400b408d878a005a043c3bd002d02161df801681070ed400b407b8786005a036c397002d01a624983e2808f34f404140338a6602da012c5b7004a121404d4025a28642cc0a6401980320092015c0cf002d009e0d98016803300640238bf0803302a402385b9003208040194019815e011c2c280270b2216e400c802b01b604fa019c601002100ae023802b0ba2150c2c28003015e0064013858b00d20d6c00b917d006501a601580470ba2150c2c8858b005201b4528806880db00a42c58e568067045c17081370252030a00cc5930b0a0c342658f3d1f220062015c0470b0a00ac37f85910b721f3c1d08069062a01ea015c02b00d202bc2c28027014a00ca034c0a50c2d00ce019801d05d205dc196404d80d2005a023c0470b1602a422f829f009a0c540ab82ea809b162c22f802b06dd011e057804d008e12fc2534047809a02bc02384bb094d01966008010808f02bc0268315008e02a430b85b709be13042018246808f16dc0268315018e161402380a703a1011e0268065008d01362c980af009a0c6404a404d9bbe01b40438085011e076201ac0af0911009600885ed015e17fc2448035011a00442f680af004a08540b4832101c5009600885ed0c02031423a80350022162c04680af013a13cc0538d0f0182005c5f88147004a08040e782230099031666e8010813b00442f685ff08ea0272061c2e10a7a066204ec585006a162c6878017011a02bc0618201039e404c00e801b144209040ae82230976025404e404d809a04da061c0110b16343c00680af0052030625d8094811b00442f685ff011a02be0038010815710c400b40a5862a0dba050c55d002d027602681370049025e1b28016801712bc005408f861a0bb2028c26121850136028804d077e0ecc6aa8ef504763d8a026c04d01420ee46a5823b1dd90146028808f076a3d64775823b1a91023e7b68eff04763572028cd4f1ebe08ec7784025804a3b0476883b51d7100960128ebd07723ad2012c3bf07663b1a003ccdd09f600942a4802519ba17b482c800d0c2e0bcc0558017090a001c00184b70972141c741903f024602940478d0f012e01443ed4097826a20d440e8c71104900962f6905919ba02ac012858b1a1e12dc06985b8804b33742428133097202ac00b8007004a18a40a3809d1df9009666e8485000604843bd898b0bda185c0558017000e12b400580af1a1e198477e80c10b2a101c0198031062a08ac0ac8025012e030c10080fe815f001c0018cdd090a04843bd82c30bda185c05580170052078c100869b03fe12dc062809701fe1a3c33b8557023603b406680af00b5033608389e112b5025e0018121071a041c04b40c581561dec2f6861700521a6c25b8cdd0402121400181210586005c00384ad08460544062814501fe046c1c6893d07aa0a42060c42701f502ae2828cdc81433b9c11d8d44811f029c29c405d983e125c64a40259a3205840a188ed0ace41941a78fdc800f337401280e509f612b424284b70972141c28285ed0c2e028421385910846167420480c90bda185c00184b9024212dc00b86090ef6045c0a380c10156427c0fe82bd06fe40fc0c4814301fa213c3ed85390ac2017401c8037000e07ac139808e8143000c6ef801704ba17b4066831501f603bc12280a10afa150c1bf80e5028d03be00b81cf05ee051a076c0ed002d034e06980e584021dea069c48506fe032e0a38016804b009412340c58afe067a026cf5b07723d52012ccdd002e141425c84b7009a12d4012837f028e05046874025895a17b47418025040d030e061831b0452)) (q (ReplayFast.packedGroup 6 0x75c25e81cf011e00bc2a58019015e013c05880851d1e34447508e8500723a62027c03f015200cc04b8595039e023c017854b003202bc25e81d701623a247498e7f1d36342c01cced90496072c0104033897a12ec01f80c508ee002c01f8019015e021c0198d0f0152028c053804f22860af401c80f50115013e00c80af089e021c06581cf009e015c0768fd6806700fc6878019015e02a41ad8033019602b40e784bb0016028c05382232166045402b80ed1da23f9c02f8130806700fc00c80af01520b1c019408383a600ac09880cd1fda3f7404e8cba80d73b3c76a80851d7500fe05d84ed016601ac06180c12286404c005801f1bfe00fc0268fc51f52020c7d940c1818601ac0128093016600fc06880c1019d034605d84ed07dd033e0678fc48183000c06040c3817613b4128406b804a02ec27680b3097a12ec23a803f00d6023c2dc811d020502ee05d84b501b102ee25a80bb11ed030620c80fa817712d448d800b0bc60334307406583a63b5406a80648173003c099406580ca0fca016c0bb005902ae6ab802c812f07fc016409381f200b2047c201005902360fe802c80ff12d4043407b81d202e2032c4c9053900be01780650a0e021a035c06b00f602140478c9080f7322c03d8fbe80d73e94642808d1f5501960328507005d019606e802e80bf01b409b4055815e041c03240398186043a016c0ff005a271407982c08067028c01c402d805a03fc78685492286061a016c033005a0106020805390ea3ca443c40419c2200ee0718f2900bd00b60168901007601b449280a1020100ee01680ff125900e600c8055089d00ce05580c1015e00cc00483af025a01fc63a4033822e00cc00184b901ca02bc0b680c109da01040358053007231e47b8803b026a3a94216810b023501ae07284b9022e00cc00180391c01010608b8033000612e407280c1007212e408b803309da38040e7806b1ee234e4020813501263a940b381851052025c06840e58006045c01984b901dd03060018117006612e409080af01ca05b442782fd0252016a055c11700660302049cf7b228631e202bc0570156024c4af40cd898a134c48d40a38146047a058c0a3019900460588010826f028c1ee400d801a0042053c0a7002104d605190ea815b028c05680108267028c09b413181460592081c0a3020504be051828a825b028c13440d981460362094c0a304f5049e0518198824b028c1704123814607d201fc0a3007d0426821801081fb17fc00840f98bfa0042074c5ef0021038e05188a681af028c45240b381460752043c0a3038901f605188a280f3028c45640738146209202fc0a31155011e05188b0807b028c45b4033890a004200ac073171500165c284c916f500066ec8001000a371400a8bee805f19ec00840058716021c000c03303fe36646ca81c9000a369c1268dd9039e00040108a55034e152c6878dc48043010c11d867d217e18ac34a81e5017e1aaa00ac07b03ce36ea002c033000a12d41008bef1bb2042403d81331b750016008803303fa36646ca80210c5a41dc00a81c90402001484e82c1139e427c0c0802f1bae36d402f82551baa104c89f85fd021203e46e6854b0af60d5a002c0a3006607f46cc8d95004218b483b81c91aca02cc6da87150146004401980210c5a35940fe8d991b2a072483b80b31b6a37542fe820117de00f46ec8dd7008e01f407182d3000a35dc33b82e31b42197c2a5854d02e23712002cd651bae064c8a8908101d206a403c8149000a131419e8a35075901f6001803303fa36646ca81c90c5a41dc0598db5062a054a023c0a3032600cc0fe8d991b2a0724010862d20ee02cc6da915103aa095c02682d3034201f46bb4021802a00cc1008bef2202365200ac0a3002200cc6ec801503fa36646ca820117de035c6c48047038607146b48d3d01fa0cc40568d65033a057c6da8d771bae0afc01080e90cfa1a0483a903102aa4564690410997de021c6ec807b1b763a0c8be4007800e20a2023c0a3008d03f6051812e80fb03a40a440339f2e048c25c8109018200cc7bf810900fa36bc001803922fa3e1a019c10900fa36bc001803302863e6c060804501f900ce00881230212003425b803282471224084c011090a1dec005804d021101f6008807d0eee343a03ecf8700063e6c0418f7f08f201f4091400791c6001c09280a3114a239c6408872824b028c008800711e6229419c88e6800f0044003811b1476000c4f2828f02da0aaa08dc873014638444524115809e0cbc041810f84a627da05ec42501d5028e00880a3024a02f4244410180221ddc6878f8c81ff1ddc00840f581ea2484050892881eb02fc08740f3805e061a051c011059e028c19d8011059e1dec0bd82890976002c0e9844f023a01347cc4081823a0202051c011059e1acc25e817b01460a2400881b720661dec2d340a3802212f40bd82cf06690206026808080bb028c069805d01ea01ec0798c2481eb3f3c24b8e6c80bb0234042805c81a7034c04680851935034e659807b1fa9028e0698369011e03fa040cfd51fee01ec659407fa2fa287c7b7808f1ee90136026835f12350136269807e804f04047874025802212ec25a85ff19ba17bc0128127009a00442ff85ef004d01fe26488f6804f00248a18026804b004430380250b72080402640258022) (ReplayFast.packedGroup 5 0x1400480e901fa042425d84a7005d004600280c9018e12f400480e90212003c04790130976007400f809b005a025c1d4807b00e216540d2400589760012006c00901d2042408e4005803612f400480e901fa0044007800b08ea001406581cf015600342ea852d0a522704013400d8012025c0384005801612f400480e90022003c01081cf015627044ef800500aa165400681f10ed9003625e800b004227044ef800901d203f400681cf01560094330802b08ea1f8400d81090052005408e80f0802b12f400480e9021202c405c4005801203a407e8021097a00340e780ab00160094330838b08ea1f8400d8109005200140358131024a01bc0898132800b002407480fd08ea1f8400584bd021200a40668131002a001405f80648057023c0104025801203a408480bc8043002400d80e901fa11d40658661001612f40848efd084e00c407589df00b9003600d84bd001203a407e8109001e003400c85830976002c09585b903a601a4047858d00ba032c03a82a113bd006e00480e9021212ec24f4017848e0742009c00901d211dc07e4009896a00240128df5011e00940e78009075e12f400d8013004a073c00483af0052005c0158e851d423b046888097004100ae01281cf00120ebc014800f05a602946868e811d3a037c021823b0b5a025c745818f049a019c13381cd1d2a0fa42528ebe802f009400483af00523b4476380b722863af2009c025039e00241d780290056025c4e280331da23b1c7518e871a2e38fc7488ded081a0384021824d0392004c00b80588067073c01480331d0a3a847608d1100433a3c12681c90042157a019c1cf005202140528d0d1d6a3b0c7408e9d008608ec23c85ad012e0cbc048824d1d1500ae01281cf00120ebc25e801b826204dc036802b1dea35547b1823b003500ae02280a102460034092401b848e04ca004c4bd004a00a400782d308ce032480991432166073c0048549003600dc25d800b011e277c04d8115089e015c07680011cfa039c7684025801e002c0128093005602d450f866122fa395c1d782a100ba032425e89de80570094015802f88ea032a015c40b1a1e002c00c81d3005200ac01780950112013476a402f801600640e984bd001a04c409b8125019a01b40508fec805712f400c800d001600a4041802b026e02840924029897a01fa008c5cb08e203f2007c03f018a026401f800f08ea0312007c03f015e006400780330022102c0144011807e1674008400f806600fc017854b003202bc054808f039e025c2ca8179097a075c00782590071003e120800f0266345c7488ea300263a1a01cc03f015200cc04b859502f2))) (q (q (ReplayFast.packedGroup 3 0x1400480731042384441c40098006016c0858be2800f00040034005800200d40624001801e002425e8005018e032400a83a90976007c04f800d0002002c18a80a70b2a005a005c00d000a0024064801522ea12ec0748109094e002c00881d30101003600480e9000a032400a83a9021245d425d84a7097a15040058011005200642c18bf103a6003403580d300de0494093853b0265003600480e902120fba000c0050012032400a83a9003e03a4007808d002645d425d84bd013e0424253807501ee14ac19e8661002200a41698467025e018412285a505ce07c40068023000204640248a35106a039c08840158022) (ReplayFast.packedGroup 2 0xe64147835b125a24cc73589f30fc60434082845500c64282006c05b110a000442688f300a2339402588051071002e0048005007a0e64023803b096e038c03b849b00f9002600484bf001212e4002800b124a000447988e106da4104480400b80163844029400b8002035c03c807d06da41040714009800e)) (q (ReplayFast.packedGroup 1 0x1e004800b0006001c00084b91c22213a003c0090006016c25c8be3000d00260008005000600240058041001a08cc39188f300b614cc44285491d06) (ReplayFast.packedGroup 0 0x18005000e000448088f300b622141478c97107212fc470845101b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26283 : (runProg 6 (evenMask 217) (s26283,get4 s26283 0) p26283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h72 h76 h82 h84 h91 h100 h107 h110 h116 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26283 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4685,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1013 84),(R Z5424 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1963,(R Z6754 u28 28),Z1963,Z1963⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7250 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1217,Z5586,Z1217,Z1217⟩,⟨Z2209,(R Z6845 u28 28),Z2209,Z2209⟩,⟨Z3503,(R Z7404 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z446,(R (R (R Z4875 u12 12) u76 76) u107 107),Z446,Z446⟩,⟨Z1565,(R Z5695 u100 100),Z1565,Z1565⟩,⟨Z2487,(R Z6928 u44 44),Z2487,Z2487⟩,⟨(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R Z7564 u82 82) u116 116),(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩,⟨⟨Z705,Z5197,Z705,Z705⟩,⟨(R Z1760 u100 100),(R Z5804 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7073,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4356 u91 91),(R (R Z7744 u28 28) u44 44),(R Z4356 u91 91),(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R (R Z5455 u91 91) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1280 121),(R Z5621 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6864,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3613,Z7439,Z3613,Z3613⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4891 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1605 u91 91),Z5715,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2535 121),Z6959,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4044 u12 12) u76 76),(R Z7614 u44 44),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5277 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,Z5837,Z1787,Z1787⟩,⟨(R u119 Z2873 119),Z7113,(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z4456,Z7769,Z4456,Z4456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4773 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5475 u91 91) u107 107),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2058,(R Z6794 u82 82),Z2058,Z2058⟩,⟨Z3378,(R Z7308 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1360,Z5650,Z1360,Z1360⟩,⟨(R u110 Z2396 110),Z6886,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3691,Z7469,Z3691,Z3691⟩⟩,⟨⟨Z618,(R Z4940 u100 100),Z618,Z618⟩,⟨(R u1 Z1669 1),Z5748,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7002,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z4104,Z7654,Z4104,Z4104⟩⟩,⟨⟨(R Z808 u72 72),(R Z5317 u91 91),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1831,Z6714,Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R Z7150 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4510 u100 100),(R Z7791 u44 44),(R Z4510 u100 100),(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4794 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5508 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6820,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3441,Z7364,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4858 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,(R Z5670 u100 100),Z1484,Z1484⟩,⟨(R Z2448 u107 107),Z6904,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R (R Z3975 u12 12) u76 76),(R (R Z7520 u82 82) u116 116),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨Z1718,Z5772,Z1718,Z1718⟩,⟨Z2672,Z7045,Z2672,Z2672⟩,⟨Z4296,(R Z7714 u44 44),Z4296,Z4296⟩⟩,⟨⟨Z882,Z5375,Z882,Z882⟩,⟨Z1920,Z6732,Z1920,Z1920⟩,⟨(R u57 Z3029 57),Z7182,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4624,(R Z7821 u116 116),Z4624,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z5441 u91 91),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1977,Z6758,Z1977,Z1977⟩,⟨Z3211,(R (R Z7255 u28 28) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1226 84),(R Z5597 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6850,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3519,Z7415,Z3519,Z3519⟩⟩,⟨⟨Z458,(R (R Z4879 u12 12) u76 76),Z458,Z458⟩,⟨Z1581,(R Z5699 u100 100),Z1581,Z1581⟩,⟨(R u110 Z2495 110),Z6937,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7588 u28 28),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5211 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u100 100),(R Z5813 u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u119 Z2855 119),Z7077,(R u119 Z2855 119),(R u119 Z2855 119)⟩,⟨(R Z4376 u100 100),(R (R Z7750 u28 28) u44 44),(R Z4376 u100 100),(R Z4376 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4741 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5460 u91 91),Z1070,Z1070⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6777 u116 116),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3326,(R (R Z7288 u44 44) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4830 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5627,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,Z6869,Z2336,Z2336⟩,⟨Z3644,(R Z7448 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4895 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5720 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2544 121),Z6973,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4056,Z7620,Z4056,Z4056⟩⟩,⟨⟨(R u71 Z751 71),Z5285,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5850,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u119 Z2877 119),(R Z7129 u28 28),(R u119 Z2877 119),(R u119 Z2877 119)⟩,⟨(R Z4474 u100 100),Z7773,(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4780 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R (R Z5479 u91 91) u107 107),Z1129,Z1129⟩,⟨(R (R Z2079 u72 72) u100 100),(R Z6800 u82 82),(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨Z3386,Z7323,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1431 84),(R Z5655 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,Z6890,Z2404,Z2404⟩,⟨Z3753,Z7474,Z3753,Z3753⟩⟩,⟨⟨Z625,(R Z4967 u100 100),Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z5753 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),Z7011,(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,⟨(R Z4196 u91 91),Z7673,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5328 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1874,Z6718,Z1874,Z1874⟩,⟨(R u121 Z2955 121),Z7155,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4570,(R Z7799 u44 44),Z4570,Z4570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4798 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5521 u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6826,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3447,Z7370,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4862 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5678 u100 100) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2452 u107 107),Z6911,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),(R Z7540 u82 82),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5031,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1725,Z5784,Z1725,Z1725⟩,⟨Z2680,(R Z7054 u82 82),Z2680,Z2680⟩,⟨(R Z4316 u91 91),Z7720,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨Z928,(R Z5383 u107 107),Z928,Z928⟩,⟨Z1924,Z6740,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7195,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4641,(R Z7827 u44 44),Z4641,Z4641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1028,(R (R Z5446 u91 91) u100 100),Z1028,Z1028⟩,⟨(R u7 Z1990 7),(R Z6762 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),Z7266,(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z268,(R (R Z4818 u12 12) u76 76),Z268,Z268⟩,⟨(R u57 Z1242 57),Z5604,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6854 u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3545,(R Z7421 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4883 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1589,(R Z5703 u100 100),Z1589,Z1589⟩,⟨(R u57 Z2509 57),Z6941,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4026 u12 12) u76 76),(R Z7594 u28 28),(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z722 7),Z5243,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1768,Z5821,Z1768,Z1768⟩,⟨(R u119 Z2859 119),(R Z7084 u82 82),(R u119 Z2859 119),(R u119 Z2859 119)⟩,⟨Z4408,(R (R Z7755 u28 28) u44 44),Z4408,Z4408⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4746 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R Z5465 u91 91),Z1075,Z1075⟩,⟨Z2041,Z6785,Z2041,Z2041⟩,⟨Z3353,(R Z7297 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4834 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z5636,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z6874 u44 44),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3651,Z7454,Z3651,Z3651⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4899 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1640,Z5728,Z1640,Z1640⟩,⟨Z2556,(R Z6980 u116 116),Z2556,Z2556⟩,⟨Z4072,Z7634,Z4072,Z4072⟩⟩,⟨⟨Z778,Z5291,Z778,Z778⟩,⟨(R Z1817 u107 107),Z5857,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R Z7135 u28 28) u116 116),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩,⟨(R Z4489 u100 100),(R Z7778 u44 44),(R Z4489 u100 100),(R Z4489 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4786 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5484 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z6809,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7333 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5661 u100 100),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2412,Z6894,Z2412,Z2412⟩,⟨Z3799,(R Z7481 u116 116),Z3799,Z3799⟩⟩,⟨⟨Z638,(R Z4995 u100 100),Z638,Z638⟩,⟨(R u65 Z1700 65),Z5761,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u119 Z2652 119),(R Z7018 u44 44),(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z4244,Z7698,Z4244,Z4244⟩⟩,⟨⟨(R u65 Z849 65),(R Z5352 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6723,Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z7160,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4583,(R Z7806 u116 116),Z4583,Z4583⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1205 u20 20),(R Z5526 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u110 Z2163 110),Z6833,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3471,Z7377,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4866 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),(R Z5684 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z6920,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7547 u82 82),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R u110 Z682 110),Z5040,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1731,(R Z5791 u107 107),Z1731,Z1731⟩,⟨Z2719,Z7060,Z2719,Z2719⟩,⟨(R Z4328 u91 91),(R Z7734 u28 28),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩,⟨⟨(R Z941 u20 20),Z5395,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1937,(R Z6744 u44 44),Z1937,Z1937⟩,⟨(R u121 Z3055 121),(R (R Z7213 u82 82) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4650,(R Z7840 u116 116),Z4650,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R (R Z5450 u91 91) u100 100),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6767,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩,⟨⟨Z292,(R (R Z4822 u12 12) u76 76),Z292,Z292⟩,⟨(R u121 Z1268 121),Z5613,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2313,(R Z6859 u44 44),Z2313,Z2313⟩,⟨Z3606,Z7429,Z3606,Z3606⟩⟩,⟨⟨Z485,(R (R Z4887 u12 12) u76 76),Z485,Z485⟩,⟨(R Z1601 u91 91),Z5709,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u57 Z2521 57),(R Z6950 u82 82),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R (R Z4036 u12 12) u76 76),Z7606,(R (R Z4036 u12 12) u76 76),(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5259 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1776,Z5831,Z1776,Z1776⟩,⟨(R u119 Z2865 119),Z7102,(R u119 Z2865 119),(R u119 Z2865 119)⟩,⟨(R Z4424 u100 100),(R Z7760 u28 28),(R Z4424 u100 100),(R Z4424 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4750 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,(R Z5471 u91 91),Z1082,Z1082⟩,⟨Z2052,(R Z6789 u44 44),Z2052,Z2052⟩,⟨Z3372,Z7301,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1352,Z5642,Z1352,Z1352⟩,⟨(R u126 (R u110 Z2390 110) 126),(R (R Z6879 u44 44) u116 116),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3666,Z7463,Z3666,Z3666⟩⟩,⟨⟨Z602,Z4926,Z602,Z602⟩,⟨(R (R Z1656 u94 94) u128 128),Z5737,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6994 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4090,(R Z7646 u28 28),Z4090,Z4090⟩⟩,⟨⟨Z787,Z5309,Z787,Z787⟩,⟨Z1824,Z5864,Z1824,Z1824⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7146,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨(R Z4504 u100 100),(R Z7785 u116 116),(R Z4504 u100 100),(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4790 u12 12) u76 76) u107 107),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5493 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6813,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,(R Z7351 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4854 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5666 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2427,Z6898,Z2427,Z2427⟩,⟨Z3866,(R Z7506 u82 82),Z3866,Z3866⟩⟩,⟨⟨Z647,(R Z5001 u100 100),Z647,Z647⟩,⟨Z1706,Z5765,Z1706,Z1706⟩,⟨Z2667,(R Z7023 u44 44),Z2667,Z2667⟩,⟨(R Z4268 u100 100),Z7707,(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5361 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,(R Z6727 u44 44),Z1898,Z1898⟩,⟨(R u57 Z3019 57),(R Z7165 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4596 u107 107),(R Z7812 u44 44),(R Z4596 u107 107),(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4806 u12 12) u76 76) u91 91),Z194,Z194⟩,⟨(R u84 Z1209 84),(R Z5530 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2177,(R Z6841 u28 28),Z2177,Z2177⟩,⟨Z3495,Z7385,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,(R Z5688 u100 100),Z1558,Z1558⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6924,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4010 u12 12) u76 76),(R (R Z7553 u44 44) u82 82),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R u110 Z691 110),Z5048,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1746,(R Z5795 u107 107),Z1746,Z1746⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7064 u44 44),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4340 u91 91),(R Z7738 u28 28),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨(R u84 Z950 84),Z5406,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6749,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7227,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨Z4667,(R (R Z7849 u44 44) u116 116),Z4667,Z4667⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R Z5429 u91 91),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R u110 Z1965 110),Z6755,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7251 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5588 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2210 u44 44) u171 171),(R (R Z6846 u28 28) u116 116),(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,⟨Z3505,(R Z7405 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z447,(R (R Z4876 u12 12) u76 76),Z447,Z447⟩,⟨Z1566,(R Z5696 u100 100),Z1566,Z1566⟩,⟨Z2489,(R Z6930 u116 116),Z2489,Z2489⟩,⟨(R (R (R Z4016 u12 12) u76 76) u107 107),Z7567,(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩,⟨⟨(R u7 Z707 7),Z5201,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u100 100),(R Z5805 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u119 Z2852 119),Z7074,(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨(R Z4360 u91 91),(R (R Z7746 u28 28) u116 116),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4737 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R Z5456 u91 91),Z1051,Z1051⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6773,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3322,Z7280,Z3322,Z3322⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4827 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1282 u91 91),(R Z5624 u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2323 110),(R Z6865 u44 44),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3632,(R Z7442 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4892 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨(R u121 Z2538 121),Z6964,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R (R Z4045 u12 12) u76 76),(R Z7616 u116 116),(R (R Z4045 u12 12) u76 76),(R (R Z4045 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5278 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5841,Z1788,Z1788⟩,⟨(R u119 Z2874 119),Z7119,(R u119 Z2874 119),(R u119 Z2874 119)⟩,⟨Z4464,Z7770,Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4774 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5476 u91 91) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2059,(R Z6795 u82 82),Z2059,Z2059⟩,⟨Z3382,(R Z7309 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,Z5652,Z1361,Z1361⟩,⟨Z2401,(R Z6887 u82 82),Z2401,Z2401⟩,⟨Z3696,(R Z7470 u44 44),Z3696,Z3696⟩⟩,⟨⟨Z620,Z4946,Z620,Z620⟩,⟨(R u1 Z1672 1),Z5749,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7003,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z4112,Z7661,Z4112,Z4112⟩⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R Z5318 u91 91) u107 107),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1834,Z6715,Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z7152,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4530,(R (R Z7792 u44 44) u116 116),Z4530,Z4530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4795 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5509 u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2128 121),Z6822,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,Z7365,Z3443,Z3443⟩⟩,⟨⟨Z387,(R (R (R Z4859 u12 12) u76 76) u107 107),Z387,Z387⟩,⟨Z1485,(R (R Z5672 u100 100) u107 107),Z1485,Z1485⟩,⟨(R Z2449 u107 107),Z6905,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R (R Z3976 u12 12) u76 76),(R (R Z7525 u28 28) u82 82),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨Z654,Z5013,Z654,Z654⟩,⟨Z1720,Z5777,Z1720,Z1720⟩,⟨Z2674,Z7047,Z2674,Z2674⟩,⟨Z4300,(R Z7716 u116 116),Z4300,Z4300⟩⟩,⟨⟨(R Z885 u20 20),Z5380,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1921,Z6733,Z1921,Z1921⟩,⟨(R u57 Z3030 57),Z7183,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4628,(R Z7823 u44 44),Z4628,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R Z5443 u91 91) u100 100),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),Z7259,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z247,(R (R Z4815 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1232 u72 72),Z5598,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6851,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3521,Z7416,Z3521,Z3521⟩⟩,⟨⟨Z459,(R (R Z4880 u12 12) u76 76),Z459,Z459⟩,⟨Z1582,(R Z5700 u100 100),Z1582,Z1582⟩,⟨Z2498,Z6938,Z2498,Z2498⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7591 u28 28),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5212 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z5815 u107 107),Z1765,Z1765⟩,⟨(R u119 Z2856 119),(R Z7078 u44 44),(R u119 Z2856 119),(R u119 Z2856 119)⟩,⟨Z4392,(R Z7751 u28 28),Z4392,Z4392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,(R Z5462 u91 91),Z1072,Z1072⟩,⟨Z2030,Z6780,Z2030,Z2030⟩,⟨Z3327,(R Z7290 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4831 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5628,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2347 u125 125),(R Z6870 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3645,(R (R Z7449 u28 28) u44 44),Z3645,Z3645⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4896 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5724 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z6975,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4060,(R Z7621 u116 116),Z4060,Z4060⟩⟩,⟨⟨Z758,Z5287,Z758,Z758⟩,⟨(R Z1814 u100 100),Z5852,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2878,(R Z7130 u28 28),Z2878,Z2878⟩,⟨(R Z4476 u100 100),(R Z7774 u116 116),(R Z4476 u100 100),(R Z4476 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4782 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R (R Z5480 u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u72 72),(R Z6803 u82 82),(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨Z3388,Z7326,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1433,(R Z5657 u100 100),Z1433,Z1433⟩,⟨Z2405,(R Z6891 u28 28),Z2405,Z2405⟩,⟨Z3754,Z7476,Z3754,Z3754⟩⟩,⟨⟨Z628,(R Z4979 u100 100),Z628,Z628⟩,⟨(R u65 Z1694 65),(R Z5754 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7014 u116 116),Z2613,Z2613⟩,⟨Z4200,Z7675,Z4200,Z4200⟩⟩,⟨⟨(R u1 Z817 1),(R Z5340 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,Z6719,Z1876,Z1876⟩,⟨(R u121 Z2956 121),(R Z7156 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4572,Z7800,Z4572,Z4572⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4799 u12 12) u76 76) u91 91),Z141,Z141⟩,⟨Z1182,(R Z5522 u100 100),Z1182,Z1182⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6830,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3449,Z7371,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4863 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5680 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2453 u107 107),(R Z6915 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7541 u82 82),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5032,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1726,Z5788,Z1726,Z1726⟩,⟨Z2683,Z7056,Z2683,Z2683⟩,⟨(R (R Z4321 u91 91) u100 100),(R Z7721 u116 116),(R (R Z4321 u91 91) u100 100),(R (R Z4321 u91 91) u100 100)⟩⟩,⟨⟨Z935,(R Z5389 u107 107),Z935,Z935⟩,⟨Z1925,Z6741,Z1925,Z1925⟩,⟨(R u57 Z3034 57),Z7196,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4643,(R (R Z7828 u44 44) u116 116),Z4643,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5447 u91 91) u100 100),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6764,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z3254 119),Z7267,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z269,(R (R Z4819 u12 12) u76 76),Z269,Z269⟩,⟨(R u57 Z1244 57),Z5606,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,Z6856,Z2295,Z2295⟩,⟨Z3546,Z7426,Z3546,Z3546⟩⟩,⟨⟨Z472,(R (R Z4884 u12 12) u76 76),Z472,Z472⟩,⟨Z1594,(R Z5705 u100 100),Z1594,Z1594⟩,⟨(R u57 Z2512 57),(R Z6942 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4028 u12 12) u76 76),(R (R Z7595 u28 28) u116 116),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z723 7),(R Z5247 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1770,Z5826,Z1770,Z1770⟩,⟨(R u119 Z2860 119),(R Z7089 u82 82),(R u119 Z2860 119),(R u119 Z2860 119)⟩,⟨Z4412,(R Z7756 u28 28),Z4412,Z4412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4747 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5466 u91 91),Z1076,Z1076⟩,⟨Z2042,Z6786,Z2042,Z2042⟩,⟨Z3355,Z7298,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4835 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5637,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6875,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3661,Z7455,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4900 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1649,Z5730,Z1649,Z1649⟩,⟨Z2560,Z6983,Z2560,Z2560⟩,⟨(R Z4076 u100 100),Z7636,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R Z779 u12 12),Z5296,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1819,Z5858,Z1819,Z1819⟩,⟨(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z7139,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩,⟨(R Z4490 u100 100),Z7779,(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5486 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6810,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,Z7337,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4851 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,(R (R Z5663 u100 100) u107 107),Z1447,Z1447⟩,⟨Z2413,Z6895,Z2413,Z2413⟩,⟨Z3800,(R (R Z7484 u44 44) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z641,(R Z4996 u100 100),Z641,Z641⟩,⟨(R u65 Z1701 65),Z5762,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u119 Z2657 119),Z7019,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z4248,Z7699,Z4248,Z4248⟩⟩,⟨⟨(R u65 Z851 65),(R Z5353 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z6724,Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R Z7161 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4584,(R Z7808 u44 44),Z4584,Z4584⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4803 u12 12) u76 76) u91 91),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1206,(R Z5527 u100 100),Z1206,Z1206⟩,⟨(R u110 Z2169 110),Z6834,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3472,Z7378,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4867 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5685 u100 100),Z1553,Z1553⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6921,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7549 u82 82),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨Z683,Z5042,Z683,Z683⟩,⟨Z1735,(R Z5792 u107 107),Z1735,Z1735⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),Z7061,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩,⟨(R Z4332 u91 91),(R Z7735 u28 28),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨(R Z942 u20 20),Z5396,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6745,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z3071,Z7220,Z3071,Z3071⟩,⟨Z4654,(R Z7843 u44 44),Z4654,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R (R Z5452 u91 91) u100 100),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z6768,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,(R Z7274 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z293,(R (R Z4823 u12 12) u76 76),Z293,Z293⟩,⟨(R u121 Z1270 121),Z5615,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6860,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3608,Z7436,Z3608,Z3608⟩⟩,⟨⟨Z486,(R (R Z4888 u12 12) u76 76),Z486,Z486⟩,⟨(R Z1602 u91 91),Z5710,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2522 57),(R Z6952 u82 82),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨(R (R Z4040 u12 12) u76 76),Z7609,(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z739 71),Z5269,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1777,Z5832,Z1777,Z1777⟩,⟨(R u119 Z2866 119),(R Z7105 u116 116),(R u119 Z2866 119),(R u119 Z2866 119)⟩,⟨Z4431,(R (R Z7761 u28 28) u116 116),Z4431,Z4431⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4768 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,(R Z5472 u91 91),Z1088,Z1088⟩,⟨Z2053,Z6790,Z2053,Z2053⟩,⟨Z3373,Z7302,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1353,Z5645,Z1353,Z1353⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z6881 u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3668,Z7465,Z3668,Z3668⟩⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨(R (R Z1658 u94 94) u128 128),Z5741,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6995 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4091,(R Z7647 u28 28),Z4091,Z4091⟩⟩,⟨⟨Z794,Z5310,Z794,Z794⟩,⟨Z1825,Z5866,Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4505 u100 100),(R Z7787 u44 44),(R Z4505 u100 100),(R Z4505 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4791 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5497 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R Z6814 u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3427,(R Z7356 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4855 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5667 u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2435,(R Z6899 u116 116),Z2435,Z2435⟩,⟨Z3868,(R (R Z7510 u82 82) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z649,(R Z5003 u107 107),Z649,Z649⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨Z2668,(R Z7025 u116 116),Z2668,Z2668⟩,⟨Z4272,(R Z7710 u116 116),Z4272,Z4272⟩⟩,⟨⟨(R Z859 u82 82),(R Z5364 u107 107),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1903,Z6728,Z1903,Z1903⟩,⟨(R u57 Z3020 57),(R (R Z7168 u44 44) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4608 u107 107),(R (R Z7813 u44 44) u116 116),(R Z4608 u107 107),(R Z4608 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R Z5531 u100 100),Z1210,Z1210⟩,⟨(R u110 Z2180 110),(R Z6842 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3498,(R Z7386 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1559,(R Z5691 u100 100),Z1559,Z1559⟩,⟨(R u110 Z2481 110),Z6925,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7554 u82 82),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨(R u110 Z693 110),Z5049,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1755,(R Z5796 u107 107),Z1755,Z1755⟩,⟨(R u119 Z2757 119),(R Z7066 u116 116),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨(R Z4344 u91 91),(R Z7741 u28 28),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩,⟨⟨(R Z969 u91 91),Z5413,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1951,(R Z6750 u82 82),Z1951,Z1951⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z7232,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4687,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R Z5431 u91 91) u100 100),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u110 Z1968 110),Z6756,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7252 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1221 84),(R (R Z5589 u100 100) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2280,Z6848,Z2280,Z2280⟩,⟨Z3506,(R Z7406 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z450,(R (R Z4877 u12 12) u76 76),Z450,Z450⟩,⟨Z1574,(R Z5697 u100 100),Z1574,Z1574⟩,⟨(R u110 Z2491 110),Z6934,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R (R Z4018 u12 12) u76 76),Z7572,(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z5206,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u100 100),(R Z5806 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u119 Z2853 119),Z7075,(R u119 Z2853 119),(R u119 Z2853 119)⟩,⟨(R Z4364 u91 91),(R Z7748 u28 28),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4738 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R Z5457 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z6774,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R Z7281 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z298,(R (R Z4828 u12 12) u76 76),Z298,Z298⟩,⟨Z1288,Z5625,Z1288,Z1288⟩,⟨(R u110 Z2330 110),Z6866,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3633,(R Z7446 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4893 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1614,(R Z5717 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4046 u12 12) u76 76),Z7618,(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5283 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,Z5845,Z1790,Z1790⟩,⟨(R u119 Z2875 119),Z7122,(R u119 Z2875 119),(R u119 Z2875 119)⟩,⟨(R Z4470 u100 100),Z7771,(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4776 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5477 u91 91) u107 107),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2070,(R Z6797 u82 82),Z2070,Z2070⟩,⟨Z3384,(R Z7314 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5653 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,⟨Z3750,Z7471,Z3750,Z3750⟩⟩,⟨⟨Z621,Z4949,Z621,Z621⟩,⟨(R Z1680 u161 161),Z5750,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z7009,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z4116,Z7667,Z4116,Z4116⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5319 u91 91),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1837,Z6716,Z1837,Z1837⟩,⟨(R u57 Z2947 57),Z7153,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4548,(R Z7794 u116 116),Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4796 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5514,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u107 107),Z6823,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3445,Z7367,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4860 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R (R Z5674 u100 100) u107 107),Z1487,Z1487⟩,⟨(R Z2450 u107 107),(R Z6907 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7533 u82 82),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨Z1723,Z5781,Z1723,Z1723⟩,⟨Z2677,Z7048,Z2677,Z2677⟩,⟨Z4304,Z7718,Z4304,Z4304⟩⟩,⟨⟨(R Z887 u20 20),Z5381,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1922,Z6735,Z1922,Z1922⟩,⟨(R u57 Z3031 57),Z7185,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4632,Z7824,Z4632,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4702,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5444 u91 91) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z6760 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),Z7262,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191),(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z261,(R (R Z4816 u12 12) u76 76),Z261,Z261⟩,⟨Z1235,(R Z5599 u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6852 u44 44),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3522,Z7417,Z3522,Z3522⟩⟩,⟨⟨Z460,(R (R Z4881 u12 12) u76 76),Z460,Z460⟩,⟨Z1583,(R Z5701 u100 100),Z1583,Z1583⟩,⟨(R Z2505 u128 128),Z6939,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7592 u28 28),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5213 u91 91) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1766,(R Z5816 u107 107),Z1766,Z1766⟩,⟨(R u119 Z2857 119),(R Z7080 u116 116),(R u119 Z2857 119),(R u119 Z2857 119)⟩,⟨Z4400,(R (R Z7752 u28 28) u116 116),Z4400,Z4400⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4743 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,(R Z5463 u91 91),Z1073,Z1073⟩,⟨Z2033,Z6781,Z2033,Z2033⟩,⟨Z3351,(R Z7293 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4832 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5630,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6871,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3647,(R Z7450 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z519,(R (R Z4897 u12 12) u76 76),Z519,Z519⟩,⟨Z1637,Z5725,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4064 u91 91),(R Z7625 u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z773,Z5288,Z773,Z773⟩,⟨(R (R Z1815 u100 100) u107 107),Z5854,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2897,(R Z7131 u28 28),Z2897,Z2897⟩,⟨(R (R Z4478 u100 100) u107 107),Z7776,(R (R Z4478 u100 100) u107 107),(R (R Z4478 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4783 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5481 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6806,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z3390,Z7327,Z3390,Z3390⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R (R Z4848 u12 12) u76 76) u100 100),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u84 Z1435 84),(R Z5658 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2406,Z6892,Z2406,Z2406⟩,⟨Z3756,(R Z7477 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z635,(R Z4992 u100 100),Z635,Z635⟩,⟨(R u65 Z1695 65),(R Z5757 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z7016,Z2623,Z2623⟩,⟨Z4204,(R Z7676 u116 116),Z4204,Z4204⟩⟩,⟨⟨(R u1 Z823 1),Z5345,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z6720,Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z7158,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4580,(R Z7801 u116 116),Z4580,Z4580⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1197,(R (R Z5523 u100 100) u107 107),Z1197,Z1197⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6831,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3469,Z7372,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4864 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5681 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2454,Z6917,Z2454,Z2454⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R Z7544 u82 82) u116 116),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5034,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1729,(R Z5789 u107 107),Z1729,Z1729⟩,⟨(R Z2688 u20 20),(R Z7058 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R (R Z4323 u91 91) u100 100),(R Z7725 u116 116),(R (R Z4323 u91 91) u100 100),(R (R Z4323 u91 91) u100 100)⟩⟩,⟨⟨(R Z938 u20 20),Z5390,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z6742,Z1928,Z1928⟩,⟨(R u121 Z3045 121),(R Z7200 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4644,(R Z7830 u116 116),Z4644,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R (R Z5448 u91 91) u100 100),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z6765 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z3257 119),(R Z7270 u116 116),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z270,(R (R Z4820 u12 12) u76 76),Z270,Z270⟩,⟨(R u57 Z1245 57),Z5607,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,Z6857,Z2308,Z2308⟩,⟨Z3547,Z7427,Z3547,Z3547⟩⟩,⟨⟨Z476,(R (R Z4885 u12 12) u76 76),Z476,Z476⟩,⟨Z1595,(R Z5706 u100 100),Z1595,Z1595⟩,⟨(R u57 Z2515 57),Z6943,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z4030 u12 12) u76 76),Z7599,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5256 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,Z5828,Z1771,Z1771⟩,⟨(R u119 Z2862 119),(R Z7090 u82 82),(R u119 Z2862 119),(R u119 Z2862 119)⟩,⟨Z4416,(R (R Z7757 u28 28) u116 116),Z4416,Z4416⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4748 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5468 u91 91),Z1077,Z1077⟩,⟨Z2044,Z6787,Z2044,Z2044⟩,⟨Z3357,Z7299,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4836 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5639,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z6876 u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3663,Z7461,Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4901 u12 12) u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5731,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2570,Z6986,Z2570,Z2570⟩,⟨(R Z4087 u107 107),Z7637,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R Z780 u12 12),Z5297,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1821,Z5860,Z1821,Z1821⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7140,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨(R Z4491 u100 100),(R Z7780 u116 116),(R Z4491 u100 100),(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4788 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5487 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z6811,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,Z7344,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4852 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R Z5664 u100 100),Z1461,Z1461⟩,⟨Z2425,Z6896,Z2425,Z2425⟩,⟨Z3823,(R Z7486 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z644,(R Z4997 u100 100),Z644,Z644⟩,⟨(R u65 Z1703 65),Z5763,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2658 119),(R Z7020 u116 116),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨(R Z4256 u91 91),Z7705,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5355 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z6725,Z1894,Z1894⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7163 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4592 u107 107),Z7809,(R Z4592 u107 107),(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1207 u20 20),(R Z5528 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u110 Z2173 110),(R Z6839 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3489,(R Z7381 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R Z5686 u100 100),Z1554,Z1554⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6922 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4006 u12 12) u76 76),(R (R Z7550 u82 82) u116 116),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R u110 Z685 110),Z5043,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1738,(R Z5793 u107 107),Z1738,Z1738⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),Z7062,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩,⟨(R (R Z4335 u91 91) u107 107),(R Z7736 u28 28),(R (R Z4335 u91 91) u107 107),(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨Z943,Z5401,Z943,Z943⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6746 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7221,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨Z4665,(R (R Z7844 u44 44) u116 116),Z4665,Z4665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4734 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R (R Z5453 u91 91) u100 100),Z1047,Z1047⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6770,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3319,Z7275,Z3319,Z3319⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4824 u12 12) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1271 121),(R Z5617 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6861 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3610,Z7437,Z3610,Z3610⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4889 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1603,Z5712,Z1603,Z1603⟩,⟨(R u57 Z2524 57),(R Z6953 u82 82),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨(R (R Z4041 u12 12) u76 76),Z7612,(R (R Z4041 u12 12) u76 76),(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z740 71),Z5270,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,Z5833,Z1779,Z1779⟩,⟨(R u119 Z2868 119),Z7107,(R u119 Z2868 119),(R u119 Z2868 119)⟩,⟨Z4448,(R (R (R Z7764 u28 28) u44 44) u116 116),Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4771 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5473 u91 91) u107 107),Z1105,Z1105⟩,⟨Z2055,(R Z6791 u116 116),Z2055,Z2055⟩,⟨Z3375,(R Z7303 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1355,Z5648,Z1355,Z1355⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6884,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3670,(R Z7466 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z611,(R Z4928 u107 107),Z611,Z611⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6999 u28 28) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4094,(R (R Z7650 u28 28) u116 116),Z4094,Z4094⟩⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R (R Z5315 u91 91) u100 100),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨Z1828,Z5869,Z1828,Z1828⟩,⟨(R u57 Z2940 57),(R Z7148 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4507 u100 100),Z7788,(R Z4507 u100 100),(R Z4507 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4792 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5504 u91 91),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2100 57),Z6815,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3428,(R Z7359 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4856 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5668 u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2437,Z6901,Z2437,Z2437⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7513 u82 82),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨Z651,Z5005,Z651,Z651⟩,⟨Z1713,Z5767,Z1713,Z1713⟩,⟨Z2669,(R Z7029 u116 116),Z2669,Z2669⟩,⟨Z4284,Z7712,Z4284,Z4284⟩⟩,⟨⟨Z869,Z5366,Z869,Z869⟩,⟨Z1909,(R Z6729 u116 116),Z1909,Z1909⟩,⟨(R u57 Z3021 57),(R Z7170 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4616 u107 107),(R Z7815 u116 116),(R Z4616 u107 107),(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1213 84),Z5543,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2186 u122 122),(R Z6843 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3500,(R Z7390 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R Z5693 u100 100),Z1560,Z1560⟩,⟨(R u110 Z2482 110),Z6926,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨(R (R Z4012 u12 12) u76 76),(R (R Z7555 u82 82) u116 116),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨(R u110 Z696 110),Z5052,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1758,(R Z5799 u107 107),Z1758,Z1758⟩,⟨(R u119 Z2758 119),Z7070,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨(R Z4348 u91 91),(R Z7742 u28 28),(R Z4348 u91 91),(R Z4348 u91 91)⟩⟩,⟨⟨(R u84 Z1001 84),Z5414,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z6751,Z1957,Z1957⟩,⟨Z3107,Z7239,Z3107,Z3107⟩,Z4672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4688,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R Z5436 u91 91),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R Z1973 u118 118),Z6757,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7253 u28 28) u44 44),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4813 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1223,(R Z5590 u100 100),Z1223,Z1223⟩,⟨(R (R Z2289 u100 100) u107 107),Z6849,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3517,(R (R Z7409 u82 82) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z457,(R (R Z4878 u12 12) u76 76),Z457,Z457⟩,⟨Z1577,(R Z5698 u100 100),Z1577,Z1577⟩,⟨(R u110 Z2493 110),(R Z6936 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R (R Z4019 u12 12) u76 76),Z7582,(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5210 u91 91) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,(R Z5807 u107 107),Z1763,Z1763⟩,⟨(R u119 Z2854 119),Z7076,(R u119 Z2854 119),(R u119 Z2854 119)⟩,⟨Z4372,(R Z7749 u28 28),Z4372,Z4372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,(R Z5459 u91 91),Z1058,Z1058⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6776,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3325,(R Z7285 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1296,Z5626,Z1296,Z1296⟩,⟨Z2334,(R Z6867 u116 116),Z2334,Z2334⟩,⟨Z3642,(R Z7447 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z493,(R (R Z4894 u12 12) u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5718 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z6971,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4048 u12 12) u76 76),(R Z7619 u44 44),(R (R Z4048 u12 12) u76 76),(R (R Z4048 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5284 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z5848,Z1791,Z1791⟩,⟨(R u119 Z2876 119),Z7123,(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨(R Z4472 u100 100),(R Z7772 u44 44),(R Z4472 u100 100),(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4777 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5478 u91 91) u107 107),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z6799 u82 82),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨Z3385,(R Z7315 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5654 u100 100) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2403,Z6889,Z2403,Z2403⟩,⟨Z3752,(R Z7472 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z623,(R (R Z4954 u91 91) u100 100),Z623,Z623⟩,⟨(R u65 Z1689 65),Z5752,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7010,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z4120,Z7668,Z4120,Z4120⟩⟩,⟨⟨Z811,(R Z5320 u91 91),Z811,Z811⟩,⟨Z1873,(R Z6717 u82 82),Z1873,Z1873⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7154 u44 44),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨Z4560,Z7798,Z4560,Z4560⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4797 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5519,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2136,Z6824,Z2136,Z2136⟩,⟨Z3446,(R Z7368 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4861 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,(R (R Z5677 u100 100) u107 107),Z1490,Z1490⟩,⟨Z2451,Z6910,Z2451,Z2451⟩,⟨(R (R Z3988 u12 12) u76 76),(R Z7539 u82 82),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨Z663,(R Z5027 u107 107),Z663,Z663⟩,⟨Z1724,Z5782,Z1724,Z1724⟩,⟨Z2678,(R Z7051 u116 116),Z2678,Z2678⟩,⟨Z4308,(R Z7719 u44 44),Z4308,Z4308⟩⟩,⟨⟨(R Z888 u20 20),(R Z5382 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1923,(R Z6738 u28 28),Z1923,Z1923⟩,⟨(R u57 Z3032 57),(R Z7192 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4640,(R Z7825 u116 116),Z4640,Z4640⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4704,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1025,Z1025⟩,⟨(R u7 Z1986 7),Z6761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7265,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z267,(R (R (R Z4817 u12 12) u76 76) u107 107),Z267,Z267⟩,⟨(R u57 Z1239 57),Z5602,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6853,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3524,Z7418,Z3524,Z3524⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4882 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1588,(R Z5702 u100 100),Z1588,Z1588⟩,⟨Z2507,Z6940,Z2507,Z2507⟩,⟨(R (R Z4024 u12 12) u76 76),(R (R Z7593 u28 28) u44 44),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5215 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1767,Z5819,Z1767,Z1767⟩,⟨(R u119 Z2858 119),(R Z7083 u82 82),(R u119 Z2858 119),(R u119 Z2858 119)⟩,⟨Z4404,(R Z7754 u28 28),Z4404,Z4404⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4745 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R (R Z5464 u91 91) u107 107),Z1074,Z1074⟩,⟨Z2036,Z6782,Z2036,Z2036⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4833 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1317,Z5631,Z1317,Z1317⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6872 u116 116),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3649,(R (R Z7451 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4898 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1638,Z5727,Z1638,Z1638⟩,⟨(R u121 Z2550 121),Z6977,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4068,(R Z7630 u116 116),Z4068,Z4068⟩⟩,⟨⟨Z774,Z5290,Z774,Z774⟩,⟨(R (R Z1816 u100 100) u107 107),Z5855,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R Z7132 u28 28),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩,⟨(R Z4482 u100 100),Z7777,(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R Z5483 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6807,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3412,Z7332,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4849 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1438 84),(R Z5659 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2407,Z6893,Z2407,Z2407⟩,⟨Z3757,Z7480,Z3757,Z3757⟩⟩,⟨⟨Z637,(R Z4994 u100 100),Z637,Z637⟩,⟨(R u65 Z1698 65),(R Z5760 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2634 u55 55) u179 179),Z7017,(R (R Z2634 u55 55) u179 179),(R (R Z2634 u55 55) u179 179)⟩,⟨Z4236,Z7697,Z4236,Z4236⟩⟩,⟨⟨(R u1 Z830 1),Z5348,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,Z6722,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z7159 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4581,Z7803,Z4581,Z4581⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1203 u20 20),(R Z5524 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6832,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3470,(R Z7375 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4865 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5682 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,(R Z6918 u82 82),Z2463,Z2463⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7546 u82 82),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5039,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1730,(R Z5790 u107 107),Z1730,Z1730⟩,⟨(R Z2692 u20 20),Z7059,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R (R Z4324 u91 91) u100 100),(R Z7733 u28 28),(R (R Z4324 u91 91) u100 100),(R (R Z4324 u91 91) u100 100)⟩⟩,⟨⟨(R Z940 u20 20),Z5392,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z6743,Z1931,Z1931⟩,⟨(R u121 Z3046 121),(R Z7209 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4648,(R Z7835 u116 116),Z4648,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4720,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,(R (R Z5449 u91 91) u100 100),Z1041,Z1041⟩,⟨(R u71 Z2007 71),Z6766,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7272,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z290,(R (R Z4821 u12 12) u76 76),Z290,Z290⟩,⟨(R u57 Z1248 57),Z5609,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6858,Z2310,Z2310⟩,⟨Z3550,Z7428,Z3550,Z3550⟩⟩,⟨⟨Z483,(R (R Z4886 u12 12) u76 76),Z483,Z483⟩,⟨(R Z1600 u91 91),(R Z5707 u100 100),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),(R Z6944 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7605,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z733 71),Z5258,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z5830,Z1773,Z1773⟩,⟨(R u119 Z2863 119),Z7101,(R u119 Z2863 119),(R u119 Z2863 119)⟩,⟨Z4420,(R (R Z7759 u28 28) u44 44),Z4420,Z4420⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4749 u12 12) u76 76),Z35,Z35⟩,⟨Z1079,(R Z5469 u91 91),Z1079,Z1079⟩,⟨Z2047,Z6788,Z2047,Z2047⟩,⟨Z3359,Z7300,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4837 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5641,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z6878 u44 44),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3665,Z7462,Z3665,Z3665⟩⟩,⟨⟨Z599,(R (R Z4903 u12 12) u76 76),Z599,Z599⟩,⟨(R (R Z1655 u94 94) u128 128),Z5736,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2576,(R Z6990 u116 116),Z2576,Z2576⟩,⟨(R Z4088 u107 107),(R Z7641 u116 116),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R Z783 u12 12),Z5301,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1822,Z5862,Z1822,Z1822⟩,⟨(R u119 Z2914 119),Z7145,(R u119 Z2914 119),(R u119 Z2914 119)⟩,⟨(R Z4494 u100 100),Z7782,(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4789 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),(R Z5492 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2093 57),Z6812,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3422,Z7347,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4853 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1464,(R Z5665 u100 100),Z1464,Z1464⟩,⟨Z2426,(R Z6897 u44 44),Z2426,Z2426⟩,⟨Z3854,(R Z7495 u82 82),Z3854,Z3854⟩⟩,⟨⟨Z646,(R Z5000 u100 100),Z646,Z646⟩,⟨(R u65 Z1704 65),Z5764,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),Z7022,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4265 u100 100),Z7706,(R Z4265 u100 100),(R Z4265 u100 100)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5357 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z6726,Z1897,Z1897⟩,⟨Z3018,Z7164,Z3018,Z3018⟩,⟨(R Z4594 u107 107),(R Z7810 u116 116),(R Z4594 u107 107),(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z4805 u12 12) u76 76) u91 91),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1208 u20 20),(R Z5529 u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u110 Z2175 110),(R Z6840 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3491,Z7383,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,(R Z5687 u100 100),Z1557,Z1557⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),Z6923,(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7552 u82 82),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨Z689,Z5044,Z689,Z689⟩,⟨Z1743,(R Z5794 u107 107),Z1743,Z1743⟩,⟨(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),Z7063,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩,⟨(R (R Z4336 u91 91) u107 107),(R (R Z7737 u28 28) u44 44),(R (R Z4336 u91 91) u107 107),(R (R Z4336 u91 91) u107 107)⟩⟩,⟨⟨(R u84 Z947 84),Z5402,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6748,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7225 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z4666,(R Z7846 u116 116),Z4666,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4735 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1048,(R Z5454 u91 91),Z1048,Z1048⟩,⟨(R u71 Z2016 71),Z6771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,(R Z7276 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4825 u12 12) u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 Z1279 121),(R Z5618 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6863,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3611,Z7438,Z3611,Z3611⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4890 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1604 u91 91),Z5713,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2525 57),(R (R Z6957 u82 82) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R (R Z4042 u12 12) u76 76),Z7613,(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨(R u71 Z742 71),Z5275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1782,Z5834,Z1782,Z1782⟩,⟨(R u119 Z2872 119),Z7112,(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z4452,(R (R Z7766 u28 28) u116 116),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5474 u91 91) u107 107),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2056,(R Z6793 u82 82),Z2056,Z2056⟩,⟨Z3376,(R Z7305 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5649,Z1358,Z1358⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6885,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3689,Z7468,Z3689,Z3689⟩⟩,⟨⟨Z615,Z4931,Z615,Z615⟩,⟨(R u1 Z1663 1),Z5746,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7001,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4095,Z7652,Z4095,Z4095⟩⟩,⟨⟨(R (R Z806 u72 72) u76 76),(R Z5316 u91 91),(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨Z1830,Z6713,Z1830,Z1830⟩,⟨(R u57 Z2941 57),Z7149,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4508 u100 100),(R Z7789 u116 116),(R Z4508 u100 100),(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4793 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5505 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,Z7363,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4857 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5669 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2443,Z6902,Z2443,Z2443⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7516 u82 82),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨Z652,Z5009,Z652,Z652⟩,⟨Z1717,Z5770,Z1717,Z1717⟩,⟨Z2671,(R Z7034 u116 116),Z2671,Z2671⟩,⟨Z4292,Z7713,Z4292,Z4292⟩⟩,⟨⟨Z881,Z5371,Z881,Z881⟩,⟨Z1919,Z6731,Z1919,Z1919⟩,⟨(R u57 Z3022 57),Z7179,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4620 u107 107),(R Z7819 u44 44),(R Z4620 u107 107),(R Z4620 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4809 u12 12) u76 76) u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1215 84),Z5571,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2207,(R (R Z6844 u28 28) u44 44),Z2207,Z2207⟩,⟨Z3501,(R Z7403 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z440,(R (R (R Z4874 u12 12) u76 76) u107 107),Z440,Z440⟩,⟨Z1564,(R Z5694 u100 100),Z1564,Z1564⟩,⟨Z2485,Z6927,Z2485,Z2485⟩,⟨(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R Z7559 u82 82) u116 116),(R (R (R Z4014 u12 12) u76 76) u107 107),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩,⟨⟨(R Z699 u94 94),Z5054,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1759 u100 100),(R Z5800 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u119 Z2761 119),(R Z7072 u28 28),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨(R Z4352 u91 91),(R Z7743 u28 28),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5419 u91 91) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u110 Z1961 110),Z6752,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7242,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26283 ok26283)
