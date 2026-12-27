import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s45662 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136349911965724) (lf 7305793455477668479024) (lf 155653)) (node (lf 53328528744465) (lf 136352327270458) (lf 53328528744465) (lf 53328528744465)) (node (lf 8338874188302428700867) (lf 114359947362336) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175128805) (lf 7453376395475658784780) (lf 16175128805) (lf 16175128805))) (node (node (lf 42334217805837) (lf 16644866187) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503646887) (lf 8855473093253559795784) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 130854635290686) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 8191048005539336503318) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 918820090991296540) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 136354877915238) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 7231817306008113594376) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178773) (lf 7453340374375221149722) (lf 3178773) (lf 3178773))) (node (node (lf 6789122479188201341064) (lf 119858847760442) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184565) (lf 114358605185036) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 8191237149027105013768) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 7453367401470543560740) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 116560447496246) (lf 936856486981271620) (lf 1204363)) (node (lf 123705863938193) (lf 119853881704506) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167502018) (lf 1130496976098770982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 199018987479114) (lf 7231817312605183361044) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 647185) (lf 1116987275788779544) (lf 647185) (lf 647185)) (node (lf 1515685) (lf 136353133084748) (lf 1515685) (lf 1515685)) (node (lf 981897982089117834) (lf 1130534361910591562) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018041) (lf 7674611229068567592982) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516071190661) (lf 1026943870812553244) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686289) (lf 16845930564) (lf 11879686289) (lf 11879686289)) (node (lf 114912724066449) (lf 6125057697579801018376) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326235) (lf 7305658338692754096160) (lf 3326235) (lf 3326235))) (node (node (lf 8043492070650799079562) (lf 136355549446256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 1130514567077117972) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 7453151215494289850380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3318163) (lf 8781442903887011250214) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 918839886160166976) (lf 8781532989073698357310) (lf 4630683653)) (node (lf 11476967587) (lf 900825487046672448) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 1130512369530224682) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 7674584206371291693076) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 954873082366459928) (lf 1695919) (lf 1695919)) (node (lf 95669055742090) (lf 1008926170412744794) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062963875027697860) (lf 7453115184498247565320) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1157561459784024256) (lf 7305793441184017317910) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1252030385236410391) (lf 819749698637578284) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 99517816152213) (lf 1130496974085505032) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 7453232278088559411208) (lf 14698569923) (lf 14698569923)) (node (lf 3162411) (lf 1071957877122252832) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575436) (lf 8265006136212335362102) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926223028272) (lf 1130517865746268182) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 7010483400919983849484) (lf 17248821471) (lf 17248821471)) (node (lf 3457393) (lf 7674755353052736733222) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 131955623518320) (lf 8781650089261079969866) (lf 1122313)) (node (lf 12148056197) (lf 105561572851776) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 138001461477438) (lf 114912455614601) (lf 114912455614601)) (node (lf 202317723713616) (lf 7674701299961603538964) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940557) (lf 7379472334386467536924) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907620) (lf 8855473106447699329120) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 5682272789415183171592) (lf 14027448523) (lf 14027448523)) (node (lf 3211529) (lf 7674566195271317061658) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 8486484153190006341676) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 1130484879725854732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966907031) (lf 855785093397463048) (lf 14966907031) (lf 14966907031)) (node (lf 3211583) (lf 8191291205416773091360) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 1008906380545622070) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231053472) (lf 1130517866014703642) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789605) (lf 7453277316283856453644) (lf 15369789605) (lf 15369789605)) (node (lf 819738704393715736) (lf 7305793452179133595690) (lf 819738704393715736) (lf 819738704393715736))))) (node (node (node (node (lf 548883) (lf 981879286095626284) (lf 7674737344151785357360) (lf 548883)) (node (lf 87046201075363972919820304) (lf 109959619084346) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342723) (lf 1130494776941264932) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974503) (lf 8191264172823892541452) (lf 1974503) (lf 1974503))) (node (node (lf 9887797121271134814221) (lf 16644137066) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11208532105) (lf 1117024662405906504) (lf 11208532105) (lf 11208532105)) (node (lf 12175328513094859710530) (lf 114362363281476) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 2056403) (lf 7453205264187376533526) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 85770363158556) (lf 1220629) (lf 1220629)) (node (lf 1369129474381414416) (lf 136355549003888) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 62128917192777) (lf 8191047997842755108872) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162391) (lf 7674737332057157451802) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 136352865091656) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711688377) (lf 1130485979774369812) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331868874) (lf 8191246156226359771144) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293515) (lf 7674737337554715590692) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 136351656796214) (lf 936857586492899398) (lf 1597587)) (node (lf 123708011454609) (lf 123152416636986) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 1130511269750145062) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177901) (lf 6051252713483388846100) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 7084369463003828371480) (lf 1187975) (lf 1187975)) (node (lf 1450121) (lf 131956697890928) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 5460866824533992112136) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056429) (lf 7674638250666331865110) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 8855473069064303984668) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833297) (lf 16846143582) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966728) (lf 7010501413119470108680) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3244321) (lf 828759099197227040) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 918834384642457654) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923899934) (lf 1130534358286712852) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15101321423) (lf 7305586270103599759372) (lf 15101321423) (lf 15101321423)) (node (lf 3490145) (lf 909828290939273254) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 116561655455816) (lf 7674755366246876266558) (lf 11074084997)) (node (lf 12013887651) (lf 8486484164185122619456) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 1130525563669954602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143666995278) (lf 7453250299084138692628) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2214731789) (lf 8855355973274968883224) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 125358956331098) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027648652) (lf 5682263782215928414216) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3219847) (lf 7453376400973216923670) (lf 3219847) (lf 3219847))) (node (node (lf 12282175639) (lf 981879282807029804) (lf 12282175639) (lf 12282175639)) (node (lf 828761849185206420) (lf 1130507969201946632) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295802005) (lf 828755799051681800) (lf 14295802005) (lf 14295802005)) (node (lf 3309867) (lf 7674701306558673305632) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 1116998272918487094) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 1130493676758532122) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101206689) (lf 7674566187574735667212) (lf 15101206689) (lf 15101206689)) (node (lf 3252619) (lf 7453277332776530870314) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143287027277828) (lf 1035947770123173978) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 125906229502117) (lf 1117004871196311624) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 13960151120) (lf 14027399365) (lf 14027399365)) (node (lf 17248952559) (lf 8191237155624174780436) (lf 17248952559) (lf 17248952559))) (node (node (lf 11879587985) (lf 1116987276057215004) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 136354475262048) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 6493929528659879837704) (lf 13893198023) (lf 13893198023)) (node (lf 3326217) (lf 7453232287984164061210) (lf 3326217) (lf 3326217))) (node (node (lf 10805780631) (lf 8486511174787770613804) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651826838) (lf 1130491476795719692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 936849886690279432) (lf 2040021) (lf 2040021)) (node (lf 3350935) (lf 7305676355290286866468) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 1035927978309894198) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 1130494776672829472) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 891813890684928012) (lf 130307497435301) (lf 130307497435301)) (node (lf 981868290710913048) (lf 7674737340853250474026) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 1138821) (lf 1080958477897957420) (lf 882809992917844030) (lf 1138821)) (node (lf 106113677910173) (lf 1080976068271767610) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182403) (lf 1130507971080994852) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974501) (lf 6493929535256949604372) (lf 1974501) (lf 1974501))) (node (node (lf 112711552835717) (lf 136355549110384) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450151) (lf 1117012568046256204) (lf 1450151) (lf 1450151)) (node (lf 120410416455883) (lf 1130514570432561222) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 7453223278585886048278) (lf 1728691) (lf 1728691))) (node (node (lf 1243006692703223812) (lf 864776897476165660) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1369155863667154960) (lf 16845586458) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 101553901283135817486237712) (lf 828750301493461000) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293463) (lf 6493992592248802672672) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 16644735156) (lf 50031738707987) (lf 50031738707987)) (node (lf 172627486793770) (lf 1130494775867523092) (lf 172627486793770) (lf 172627486793770)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (node (lf 3244369) (lf 8191291207615796346916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 119856096297018) (lf 999910180299456586) (lf 872488965)) (node (lf 8265006124671624773776) (lf 126450951569466) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630151028807) (lf 1130517866820010022) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080994217999302828) (lf 7010483405318030360596) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302667) (lf 900803493190123544) (lf 1302667) (lf 1302667)) (node (lf 58827831877675) (lf 1080990368634110054) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 6051162634893771505672) (lf 114912724082829) (lf 114912724082829)) (node (lf 210015244632158) (lf 909828289865531414) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 7822122132367603810436) (lf 1080949680932519964) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320592) (lf 1130484879457419272) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609772716176) (lf 7674584199774221926408) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227941) (lf 7453277327278972731424) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 1035927976698921014) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 1130494776001740822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 7231817308207136849932) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391851) (lf 7674701309857208188966) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221601413) (lf 116561923891276) (lf 8191246189211708604484) (lf 13221601413)) (node (lf 160531180961796) (lf 1026943873228472384) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120453641) (lf 1130507971886301232) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957436235982) (lf 7674638249566820237332) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288473609) (lf 1026943870544117784) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 1080983764853407834) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 6493920521460625080328) (lf 6376005711) (lf 6376005711)) (node (lf 3285391) (lf 8191264178321450680342) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 864785693569187884) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1130512367248523272) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728663) (lf 7674611221371986198536) (lf 1728663) (lf 1728663)) (node (lf 3260721) (lf 7674728328156437577760) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 8486421108292781178934) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 1130500273828397082) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 7305658327697637818380) (lf 15504023779) (lf 15504023779)) (node (lf 3416479) (lf 891813892698193962) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9731907717) (lf 1080983766665396314) (lf 9731907717) (lf 9731907717)) (node (lf 1368103) (lf 981894678385999944) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 138004682702958) (lf 13490495625) (lf 13490495625)) (node (lf 16175177937) (lf 7674755343157132083220) (lf 16175177937) (lf 16175177937))) (node (node (lf 1204243) (lf 7527091322972686172188) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 16644866154) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 3260685) (lf 7453250302382673575962) (lf 3260685) (lf 3260685))) (node (node (lf 88520954912905) (lf 8855473077860397006892) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107974297) (lf 1130500272888872972) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843353) (lf 7305766411889671651336) (lf 1843353) (lf 1843353)) (node (lf 3391811) (lf 855785095276511268) (lf 3391811) (lf 3391811))) (node (node (lf 8191210140627843104918) (lf 900825483422728250) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 104464342564896) (lf 13624713411) (lf 13624713411)) (node (lf 196819964190790) (lf 7231979437793722482700) (lf 196819964190790) (lf 196819964190790)) (node (lf 125354527219736) (lf 8781587021274110623786) (lf 125354527219736) (lf 125354527219736))))) (node (node (node (node (lf 1138823) (lf 16644472967) (lf 999903583229689918) (lf 1138823)) (node (lf 123708011454623) (lf 16644735034) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 1130514568150859812) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974473) (lf 7453160227091591118868) (lf 1974473) (lf 1974473))) (node (node (lf 7527046280383705464964) (lf 1026906487148216344) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416589989) (lf 1035940072937799756) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 1130534361642156102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023655) (lf 7453232285785140805654) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670547) (lf 1117004868243521564) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 16845717546) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 7453205256490795139080) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195163) (lf 7453223284083444187168) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426501148690) (lf 16644866228) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738356244535) (lf 104463537258516) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 5903624713299868942348) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211615) (lf 8191120071929467584550) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1409392645) (lf 131950724382778) (lf 1071978769453793374) (lf 1409392645)) (node (lf 2617548835) (lf 16643866682) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558448218178) (lf 138001058709546) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 62129856929871) (lf 7674566191972782178324) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433735) (lf 1026926278357811224) (lf 1433735) (lf 1433735)) (node (lf 1342130966965354539) (lf 14228111466) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 130306155323589) (lf 828739306377019400) (lf 130306155323589) (lf 130306155323589)) (node (lf 17249018049) (lf 7305766419586253045782) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 819749694074175532) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 87970057289736) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 828753600028393480) (lf 14295916691) (lf 14295916691)) (node (lf 3227943) (lf 891813892027105312) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 100064014319670) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144030826654) (lf 1130507970141470742) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818464) (lf 6051252709085342334988) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309935) (lf 8191237165519779430438) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122439) (lf 123159530496096) (lf 8191264204709729747014) (lf 1122439)) (node (lf 125906229436579) (lf 1035933474525855808) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 1130514568956166192) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317645164718) (lf 909828289731313684) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 1080947480969691160) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 1035953273654001760) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 8043699245025388494892) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 1130517864806744072) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 7305703361494888349704) (lf 2023623) (lf 2023623)) (node (lf 3359035) (lf 8191246169420499304480) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 1008922876978135094) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 1130511268944838682) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 7231889365801174908940) (lf 15504007331) (lf 15504007331)) (node (lf 3473791) (lf 1071957877793341482) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1400971) (lf 125359359058016) (lf 1400971) (lf 1400971)) (node (lf 1324114369164140578) (lf 1080989268317175880) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1646729) (lf 1130514569895690302) (lf 1646729) (lf 1646729)) (node (lf 17248952497) (lf 8781587009179482718228) (lf 17248952497) (lf 17248952497))) (node (node (lf 10134659219) (lf 1116992773615435804) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 136354877751398) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 8781325793804024987656) (lf 44535523156041) (lf 44535523156041)) (node (lf 3244303) (lf 891813891624452122) (lf 3244303) (lf 3244303))) (node (node (lf 12416393365) (lf 1117024660526858284) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 1130511268005314572) (lf 12416639129) (lf 12416639129)) (node (lf 15101239449) (lf 8781505937789120135176) (lf 15101239449) (lf 15101239449)) (node (lf 3227975) (lf 1071957877390688292) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777241) (lf 125357210992698) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 108862389141536) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 7453367388276404027404) (lf 16577781959) (lf 16577781959)) (node (lf 83571944439832) (lf 936849889374634032) (lf 83571944439832) (lf 83571944439832)))))) (node (node (node (node (node (lf 286725) (lf 94567328596012) (lf 7453367408067613327408) (lf 286725)) (node (lf 53330676293657) (lf 105561572507706) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 1130517866417356832) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 7674737324360576057356) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887652997286160605188) (lf 1080990363466727526) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8486322024707295297670) (lf 1035937873914544200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 1130534361105285182) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 828750302432985110) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 981870486714007580) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 136355548889194) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 7305604282303086018568) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195157) (lf 8191210137324945391642) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 16644472890) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1130517865075179532) (lf 12416622745) (lf 12416622745)) (node (lf 52232909840411) (lf 8781532959386884407304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 7674728330355460833316) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 1008906381149601846) (lf 999906881764573252) (lf 1335435)) (node (lf 123708011454621) (lf 1080983764853276730) (lf 123708011454621) (lf 123708011454621)) (node (lf 7822338331541218279556) (lf 1130500274633703462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 199018987479082) (lf 7305604288900155785236) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 647199) (lf 125356406407192) (lf 647199) (lf 647199)) (node (lf 1351817) (lf 125359359688800) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 1130525566220091472) (lf 1679437) (lf 1679437)) (node (lf 2039993) (lf 7231916392896497319958) (lf 2039993) (lf 2039993))) (node (node (lf 117108257235077) (lf 1117015863359963164) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686381) (lf 16845946950) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 6272631650169745866760) (lf 132506252353741) (lf 132506252353741)) (node (lf 3375389) (lf 7453232291282698944544) (lf 3375389) (lf 3375389))) (node (node (lf 981871590655615114) (lf 16644472958) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705567) (lf 114359142055956) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357932668928030) (lf 7674512144379207122956) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342687) (lf 855785095410728998) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 136352327852096) (lf 7453376422963449479230) (lf 4630814725)) (node (lf 12013838499) (lf 8265060184905422045248) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 111062083518506) (lf 13893165251) (lf 13893165251)) (node (lf 61030076833871) (lf 7305658332095684329492) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7600842271574581133446) (lf 900803496814116888) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 94569476931722) (lf 8855446081551400173658) (lf 94569476931722) (lf 94569476931722)) (node (lf 936861435992506508) (lf 7674476113383164837896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371))) (node (node (lf 1252030385236402194) (lf 864785690750566444) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 101716973625493) (lf 1130500272620437512) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 7674593206973476683784) (lf 14698569875) (lf 14698569875)) (node (lf 3195179) (lf 7231979448788838760480) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 1026926280371077174) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926223028256) (lf 1130525562327777302) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321377) (lf 7231844329804901122060) (lf 15101321377) (lf 15101321377)) (node (lf 3482023) (lf 8191264187117543702566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852209157) (lf 16644735111) (lf 40133852209157) (lf 40133852209157)) (node (lf 15369412773) (lf 1080969472141819968) (lf 15369412773) (lf 15369412773)) (node (lf 1646791) (lf 138001998348358) (lf 1646791) (lf 1646791)) (node (lf 202317723713584) (lf 7305793440084505690132) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805715081) (lf 8043555121041219354652) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907596) (lf 1035951068054077536) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 5903633718300100444168) (lf 14027448519) (lf 14027448519)) (node (lf 3227913) (lf 7453223280784909303834) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 981879283881033772) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 1130485979237498892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 882806691161735176) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244351) (lf 7305658340891777351716) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 125356540411958) (lf 14966595743) (lf 14966595743)) (node (lf 1153027619828400288) (lf 1130525562596212762) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906676933) (lf 8781442889593360089100) (lf 15906676933) (lf 15906676933)) (node (lf 83572212318232) (lf 7453367404769078444074) (lf 83572212318232) (lf 83572212318232))))) (node (node (node (node (lf 548899) (lf 1008900883591462956) (lf 7674755358550294872112) (lf 548899)) (node (lf 87046201075363972919787536) (lf 981896874993221690) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853827) (lf 1130496975964553252) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040039) (lf 5903633724897170210836) (lf 2040039) (lf 2040039))) (node (node (lf 95118293082253) (lf 9060728938) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368229) (lf 1080973870188331080) (lf 1368229) (lf 1368229)) (node (lf 12175328519692063703115) (lf 1130517868833275972) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2056371) (lf 7674566193072293806102) (lf 2056371) (lf 2056371))) (node (node (lf 15944596496403) (lf 7379562406379015110684) (lf 15944596496403) (lf 15944596496403)) (node (lf 1369155863667154988) (lf 16845438984) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 53331750363153) (lf 6051252706886319079432) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211543) (lf 7674755346455666966554) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442067) (lf 136353133527116) (lf 50029725442067) (lf 50029725442067)) (node (lf 136902151184537) (lf 1130488178797658132) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126021967331868826) (lf 7674755336560062316552) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3342667) (lf 8191246171619522560036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 100064887291958) (lf 999907981276201030) (lf 1597603)) (node (lf 7084274890716363292816) (lf 123153758814266) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1630279) (lf 1130512369261789222) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 6125039689778361270292) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 7379517368183718068248) (lf 1302673) (lf 1302673)) (node (lf 1515657) (lf 16644866260) (lf 1515657) (lf 1515657)) (node (lf 44535388872717) (lf 5534653800828964536328) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105581) (lf 855785094336987158) (lf 2105581) (lf 2105581))) (node (node (lf 117110136348821) (lf 1035913684658733084) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460881) (lf 16846274670) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 7231862342004387381256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3277089) (lf 7010555469509138186272) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 981884780365168694) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070832541726) (lf 1130488178931875862) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15101321375) (lf 7453160222693544607756) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 125357748445256) (lf 8191264200311683235902) (lf 13221568645)) (node (lf 15235113123) (lf 981890278997311552) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 130853293113386) (lf 1646665) (lf 1646665)) (node (lf 13503584177088541573198) (lf 828759098391920660) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3288473613) (lf 125358553890840) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 1035947768177016922) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 5903624711100845686792) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 7674737329858134196246) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1035922479140782124) (lf 12282159251) (lf 12282159251)) (node (lf 99517749035156) (lf 107761266884616) (lf 99517749035156) (lf 99517749035156)) (node (lf 117112082825364) (lf 7231889363602151653384) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178801) (lf 8781505950983259668512) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 864791192469504054) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1130494776270176282) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821409) (lf 7010501415318493364236) (lf 17248821409) (lf 17248821409)) (node (lf 3449251) (lf 8191147095726255112234) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989885118226436) (lf 1035947770391609434) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 125905692565637) (lf 125358554284104) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 138002669437008) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194321) (lf 7453376399873705295892) (lf 16175194321) (lf 16175194321))) (node (node (lf 14027071633) (lf 136351522717724) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 126459138883686) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 828744803935240200) (lf 14966972619) (lf 14966972619)) (node (lf 3178765) (lf 7674593216869081333786) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 1117015864433705004) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 1130493675819008012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745049) (lf 999900281473581064) (lf 1745049) (lf 1745049)) (node (lf 3506497) (lf 7453250307880231714852) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 100064014712886) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1130496975696117792) (lf 5033746499) (lf 5033746499)) (node (lf 1062975421309026468) (lf 909828289194442764) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 981868290979348504) (lf 7674755355251759988778) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 1204357) (lf 136350985707564) (lf 891817192172601406) (lf 1204357)) (node (lf 123705863954589) (lf 136353132675130) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747322053) (lf 1130511269615927332) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040037) (lf 828744804740546580) (lf 2040037) (lf 2040037))) (node (node (lf 112711552966797) (lf 16644137086) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416508041) (lf 981896877409255500) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 114362497499206) (lf 120410282221763) (lf 120410282221763)) (node (lf 1126035161941164210) (lf 7674584207470803320854) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 99516071190675) (lf 1116998271173656604) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661712) (lf 16845635616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461298487312) (lf 7010483398720960593928) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326231) (lf 7010501426313609642016) (lf 3326231) (lf 3326231))) (node (node (lf 10404224882845128286226) (lf 119858847891546) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 172627486793754) (lf 1130496974890811412) (lf 172627486793754) (lf 172627486793754)) (node (lf 53332690034767) (lf 8781587002582412951560) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293521) (lf 6494019617145101828134) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 123154631229498) (lf 1071967774337515594) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 1080990361923141690) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630151012419) (lf 1130525563401519142) (lf 56630151012419) (lf 56630151012419)) (node (lf 1957999) (lf 7231844334202947633172) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 981868287690752024) (lf 1433739) (lf 1433739)) (node (lf 58827831861283) (lf 126458065305702) (lf 58827831861283) (lf 58827831861283)) (node (lf 130305886871749) (lf 6124949611188743929864) (lf 130305886871749) (lf 130305886871749)) (node (lf 210015244632126) (lf 936849887629803542) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7822230218758660702340) (lf 136349911859228) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 82472499068936) (lf 12282405043) (lf 12282405043)) (node (lf 1745107) (lf 8191093033839028895752) (lf 1745107) (lf 1745107)) (node (lf 3309861) (lf 7674638256163890004000) (lf 3309861) (lf 3309861))) (node (node (lf 1279039888305635348) (lf 100062672142390) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935550638) (lf 1130496975025029142) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (node (lf 3457387) (lf 7305793449980110340134) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 1008918475777507404) (lf 7674755369545411149892) (lf 11074183301)) (node (lf 11611185315) (lf 1117015865775882304) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 1130511270421233712) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436235950) (lf 855785094202769428) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 8855446045267516456984) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292621) (lf 136354072445018) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 828743704423596040) (lf 7449747535) (lf 7449747535)) (node (lf 3293443) (lf 8781559988681230073878) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768341) (lf 1116998272247398444) (lf 18143619768341) (lf 18143619768341)) (node (lf 170428463505430) (lf 111059801817096) (lf 170428463505430) (lf 170428463505430)) (node (lf 1827015) (lf 8191120055436793167880) (lf 1827015) (lf 1827015)) (node (lf 3309873) (lf 8191237162221244547104) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 918834386655871030) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 138001058578458) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (node (lf 3359103) (lf 909828291207708714) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7379382255801213173892) (lf 136354072715354) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 161631833481250) (lf 1026943873765343304) (lf 161631833481250) (lf 161631833481250)) (node (lf 1712329) (lf 1130511271360757822) (lf 1712329) (lf 1712329)) (node (lf 16175177905) (lf 8191264177221939052564) (lf 16175177905) (lf 16175177905))) (node (node (lf 1543675923) (lf 8043600157037493141532) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 136355549839472) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 7453160220494521352200) (lf 16040845519) (lf 16040845519)) (node (lf 3293453) (lf 7305703371390492999706) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349909) (lf 1035922480751755308) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297269) (lf 138001058463756) (lf 136901614297269) (lf 136901614297269)) (node (lf 2040009) (lf 7453340364479616499720) (lf 2040009) (lf 2040009)) (node (lf 3227973) (lf 891813892295540772) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 918839882200645690) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1130507970812559392) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 7453340366678639755276) (lf 15504007367) (lf 15504007367)) (node (lf 1035911486239457304) (lf 882806693846089776) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1204359) (lf 16644472971) (lf 1071961177267748926) (lf 1204359)) (node (lf 106113677893785) (lf 1008926169741606970) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111747289221) (lf 1130517866685792292) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040009) (lf 7674521155976508391444) (lf 2040009) (lf 2040009))) (node (node (lf 7527046286980976582794) (lf 1116978479695626264) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879620745) (lf 136353132920908) (lf 11879620745) (lf 11879620745)) (node (lf 927853687049044106) (lf 114362765934666) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781943) (lf 7674593214670058078230) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283283) (lf 8486484144393913319452) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686383) (lf 16845766704) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 7674566185375712411656) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244315) (lf 7674584212968361459744) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 136354878357606) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 1130507970007253012) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 6493920523659648335884) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244383) (lf 7231916401692590342182) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483134469) (lf 16644137018) (lf 7305793463174249873470) (lf 2483134469)) (node (lf 2885984291) (lf 8456585274) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558850879559) (lf 104465013653546) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 69826572574823) (lf 6493992585651732906004) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695879) (lf 864774698452910104) (lf 1695879) (lf 1695879)) (node (lf 1342130966965346338) (lf 136355549708400) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 114912724033677) (lf 7010393326728413020168) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248952545) (lf 7453340372176197894166) (lf 17248952545) (lf 17248952545))) (node (node (lf 30238650343447) (lf 7084369473998944649260) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 1130491476527284232) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 7010510420318724866056) (lf 1794259) (lf 1794259)) (node (lf 3260711) (lf 909828290536620064) (lf 3260711) (lf 3260711))) (node (node (lf 88521223348365) (lf 7379562420672666271798) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015575691422) (lf 1130511268676403222) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457250336) (lf 6125039685380314759180) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342703) (lf 7453376409769309945894) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1237127) (lf 123159530528864) (lf 8191291226307494019142) (lf 1237127)) (node (lf 12148121765) (lf 8855473088855513284672) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 1130517867491098672) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407076245678) (lf 936849887495585812) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 1080947481909264408) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577765) (lf 125359358820448) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 7453151213295266594824) (lf 6375989319) (lf 6375989319)) (node (lf 3482023) (lf 7231844337501482516506) (lf 3482023) (lf 3482023))) (node (node (lf 1261025489527685140) (lf 1117004869317263404) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015777091735) (lf 1130525561388253192) (lf 105015777091735) (lf 105015777091735)) (node (lf 1630359) (lf 7453277314084833198088) (lf 1630359) (lf 1630359)) (node (lf 3391803) (lf 7674755349754201849888) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 8265123229802647207990) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 1130512368456482842) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1035953273856082082) (lf 7453250294686092181516) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539327) (lf 7453340383171314171946) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1663115) (lf 1035951068658057312) (lf 1663115) (lf 1663115)) (node (lf 12282290339) (lf 136354744303688) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 114361960628286) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 7010456384819777716246) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403094675) (lf 819740902544556060) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 126452293779558) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434573) (lf 5903651732698609958920) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260687) (lf 909828290133966874) (lf 3260687) (lf 3260687))) (node (node (lf 101715631349897) (lf 1080958477025542188) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622839) (lf 1130512367516958732) (lf 16711622839) (lf 16711622839)) (node (lf 16711852233) (lf 7305793433487435923464) (lf 16711852233) (lf 16711852233)) (node (lf 3293511) (lf 7453340379872779288612) (lf 3293511) (lf 3293511))) (node (node (lf 53328528777233) (lf 1035933474257109050) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 1130512368859136032) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 7674728317161321299980) (lf 15503777959) (lf 15503777959)) (node (lf 83572212875288) (lf 1071957878195994672) (lf 83572212875288) (lf 83572212875288)))))) (node (node (node (node (node (lf 548869) (lf 918828891043889196) (lf 7674728336952530599984) (lf 548869)) (node (lf 87045020344130017658339344) (lf 981894675969933370) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 42336097181763) (lf 1130525562998865952) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892581) (lf 8191246158425383026700) (lf 1892581) (lf 1892581))) (node (node (lf 9887797112474236461060) (lf 136354877988966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879637157) (lf 1080973869248757832) (lf 11879637157) (lf 11879637157)) (node (lf 58829979607107) (lf 1130512371275055172) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 7231844335302459260950) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 85769020981276) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 131949851967594) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 7453178234893030866952) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227925) (lf 7305793443383040573466) (lf 3227925) (lf 3227925))) (node (node (lf 32437673631771) (lf 136352328220736) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 1130525561656688652) (lf 16711622837) (lf 16711622837)) (node (lf 190221820584010) (lf 7453376393276635529224) (lf 190221820584010) (lf 190221820584010)) (node (lf 3244363) (lf 8191237164420267802660) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 1071964475802632260) (lf 1597579)) (node (lf 106113677861009) (lf 119855223881786) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412634141899923931268) (lf 138001058676774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177957) (lf 7453178241490100633620) (lf 16175177957) (lf 16175177957))) (node (node (lf 148439304486928) (lf 136351522684952) (lf 148439304486928) (lf 148439304486928)) (node (lf 12416589961) (lf 126459139752038) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 1130534362313244752) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056411) (lf 7305703369191469744150) (lf 2056411) (lf 2056411))) (node (node (lf 117110136316053) (lf 136354743943196) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766673) (lf 16845979722) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 6493992579054663139336) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178785) (lf 7674593220167616217120) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 864791188308705334) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11732417495893935570974) (lf 1130517865612050452) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12913288357382577569822) (lf 828744804203675660) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375457) (lf 882806693175001126) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 105562445430848) (lf 7674737351848366751806) (lf 9463472261)) (node (lf 15235063971) (lf 1117004870659440704) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1130514568553513002) (lf 15503777987) (lf 15503777987)) (node (lf 69826438324303) (lf 7453232284685629177876) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 8265060162915189489688) (lf 1187857) (lf 1187857)) (node (lf 95668988559498) (lf 1008926171754922074) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062963875027697804) (lf 8190984947447971807240) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 900814488306401324) (lf 10268893331) (lf 10268893331)) (node (lf 101167217918116) (lf 12349145096) (lf 101167217918116) (lf 101167217918116)) (node (lf 14295916741) (lf 8191102041038283653128) (lf 14295916741) (lf 14295916741)) (node (lf 3244331) (lf 7305766425083811184672) (lf 3244331) (lf 3244331))) (node (node (lf 87971467526284) (lf 8486367065097252634678) (lf 87971467526284) (lf 87971467526284)) (node (lf 1441187619047604256) (lf 1130534358420930582) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025113761) (lf 7305631306099873546252) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506545) (lf 8191291208715307974694) (lf 3506545) (lf 3506545)))) (node (node (node (lf 40133852274697) (lf 16644735115) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369281669) (lf 136352327778368) (lf 15369281669) (lf 15369281669)) (node (lf 13490512009) (lf 13557497930) (lf 13490512009) (lf 13490512009)) (node (lf 202317723467824) (lf 7453367392674450538516) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 11879456905) (lf 8486276978811053899804) (lf 11879456905) (lf 11879456905)) (node (lf 1062944631225090188) (lf 1117024664016519264) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 6051207670890045292552) (lf 14966989007) (lf 14966989007)) (node (lf 3260681) (lf 6272640667264605274138) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929289) (lf 981879285223211052) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 1130488178260787212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 891813890416492552) (lf 1843413) (lf 1843413)) (node (lf 3277119) (lf 7453232293481722200100) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 1035927976967716918) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1130534358689366042) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 855785093665898508) (lf 15906676901) (lf 15906676901)) (node (lf 918817895927611416) (lf 7674728333653995716650) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 1161964990027153412) (lf 1035922481624170540) (lf 8191264192615101841456) (lf 1161964990027153412)) (node (lf 87046201075363972785569808) (lf 1035940071326974010) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289283) (lf 1130500274499485732) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892553) (lf 6051207677487115059220) (lf 1892553) (lf 1892553))) (node (node (lf 112710479126669) (lf 9329164394) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 125358554316876) (lf 12416589991) (lf 12416589991)) (node (lf 12175328519692063694914) (lf 1130525565414785092) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1859795) (lf 7231862349700968775702) (lf 1859795) (lf 1859795))) (node (node (lf 10182728842672787832836) (lf 8043645193033766928412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1369155862660481040) (lf 16845471756) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 62127843385361) (lf 6125039683181291503624) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227927) (lf 8191264180520473935898) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 119860995981402) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150449853405433594008) (lf 1130491477332590612) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1126021967331803290) (lf 8191264170624869285896) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178833) (lf 7674755351953225105444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 109960491499578) (lf 1071965575314260038) (lf 7158066364012550996100)) (node (lf 8264866511433774596240) (lf 16644866106) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 43435608825923) (lf 111061815083046) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906676909) (lf 6493974571253223391252) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 819738703521300504) (lf 1433745) (lf 1433745)) (node (lf 828759099600830600) (lf 15302557822) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082885) (lf 5682227753418909384712) (lf 114912724082885) (lf 114912724082885)) (node (lf 17181917420) (lf 882806692101259286) (lf 17181917420) (lf 17181917420))) (node (node (lf 117110136283269) (lf 136349911695388) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174817457) (lf 1130480481410842632) (lf 16174817457) (lf 16174817457)) (node (lf 8855378520966094717072) (lf 7305649318299359805448) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3178789) (lf 7231916398394055458848) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 1008906378532044854) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 1130491477466808342) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 7674521151578461880332) (lf 14967070927) (lf 14967070927)) (node (lf 3539297) (lf 1071957877524906022) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 125357748478024) (lf 8781587032269226901566) (lf 10000375941)) (node (lf 1315075282931302404) (lf 8855419045659984740416) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120453701) (lf 1130534359763107882) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584177088541540430) (lf 7305703368091958116372) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 5435957261) (lf 136353670168600) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 8855473103149164445786) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 6051198663690790535176) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 94565114003500) (lf 12282224791) (lf 12282224791)) (node (lf 101167217803412) (lf 1130511267736879112) (lf 101167217803412) (lf 101167217803412)) (node (lf 1827027) (lf 7305676339897124077576) (lf 1827027) (lf 1827027)) (node (lf 3211569) (lf 7305793446681575456800) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 900819989488533558) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 93468823470106) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345375905) (lf 7305649320498383061004) (lf 141302345375905) (lf 141302345375905)) (node (lf 3187075) (lf 855785095679164458) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989885655097348) (lf 119855827992666) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 125906229436549) (lf 1080980472224153672) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646789) (lf 138003608961118) (lf 1646789) (lf 1646789)) (node (lf 16175194289) (lf 7674737328758622568468) (lf 16175194289) (lf 16175194289))) (node (node (lf 14027202705) (lf 819740897981153308) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 1080990369707851878) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 7010438362724686807048) (lf 16040714443) (lf 16040714443)) (node (lf 3195149) (lf 8781397861293667696666) (lf 3195149) (lf 3195149))) (node (node (lf 10268893321) (lf 136354744074284) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719541) (lf 1130494775330652172) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843401) (lf 1071957875511640072) (lf 1843401) (lf 1843401)) (node (lf 3522881) (lf 7010555471708161441828) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 1080963974583681078) (lf 14966579351) (lf 14966579351)) (node (lf 1450199766641705027) (lf 1130500274231050272) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455)) (node (lf 1008889888475185176) (lf 8191264189316566958122) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1335429) (lf 94567329153068) (lf 909831590682116158) (lf 1335429)) (node (lf 106113677910169) (lf 112158642372666) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 1130512369127571492) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876169) (lf 7231799298206673846292) (lf 1876169) (lf 1876169))) (node (node (lf 6346382602072256233604) (lf 7379400274593406222360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515687) (lf 1117015866581188684) (lf 1515687) (lf 1515687)) (node (lf 120410416439491) (lf 1130517868967493702) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040055) (lf 7231871356900223533078) (lf 2040055) (lf 2040055))) (node (node (lf 117108257235091) (lf 864776898818342940) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 16845668388) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298454544) (lf 7231844327605877866504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3522841) (lf 7231862355198526914592) (lf 3522841) (lf 3522841))) (node (node (lf 10404368998033204142098) (lf 136354073051226) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 172627285327898) (lf 1130500273425743892) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825498701915) (lf 8781650052977196253192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342673) (lf 828755801064947750) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 9060565050) (lf 999913478834339920) (lf 2483101701)) (node (lf 8265006124671490523280) (lf 126452293746746) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1468216364308684866) (lf 1130534359494672422) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 62129856929895) (lf 7305631310497920057364) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 83569997725720) (lf 1695883) (lf 1695883)) (node (lf 1342104577746755618) (lf 131955623329898) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 210015244501054) (lf 999900282413105174) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 7822230220957683957892) (lf 98967589699628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 1130485978969063432) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 8781388844198808289288) (lf 14698586323) (lf 14698586323)) (node (lf 3162407) (lf 855785095008075808) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 1080963973643714614) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565935550622) (lf 1130500273559961622) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332689952801) (lf 7453178237092054122508) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244399) (lf 7453367402570055188518) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221666949) (lf 1080976069815566412) (lf 8191291225207982391364) (lf 13221666949)) (node (lf 12148056227) (lf 136354744238144) (lf 12148056227) (lf 12148056227)) (node (lf 1477224663142154248) (lf 1130512369932877872) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1080995317645164718) (lf 882806691967041556) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 1117015863091527704) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 119855224012890) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 7010429355525432049672) (lf 5302214727) (lf 5302214727)) (node (lf 3318163) (lf 8191291199919214952470) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 864785694911365164) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091763) (lf 1130514566271811592) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023647) (lf 828759097586614280) (lf 2023647) (lf 2023647)) (node (lf 3326257) (lf 7453376406470775062560) (lf 3326257) (lf 3326257))) (node (node (lf 6375596059) (lf 1117004869988352054) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 104463939911706) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 8781397853597086302220) (lf 15369789603) (lf 15369789603)) (node (lf 3383707) (lf 936849888971980842) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 119855828156506) (lf 1155211) (lf 1155211)) (node (lf 161635054706722) (lf 1117015866312753224) (lf 161635054706722) (lf 161635054706722)) (node (lf 14027399305) (lf 1130512370872401982) (lf 14027399305) (lf 14027399305)) (node (lf 132507057660081) (lf 8781559987581718446100) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 8486322014807327686684) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 16644866174) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 7674521149379438624776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3162383) (lf 7453277323980437848090) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 1080958476085968940) (lf 10805780629) (lf 10805780629)) (node (lf 12953526455) (lf 104463000387596) (lf 12953526455) (lf 12953526455)) (node (lf 1646745) (lf 7674701293364533772296) (lf 1646745) (lf 1646745)) (node (lf 3162439) (lf 909828290805055524) (lf 3162439) (lf 3162439))) (node (node (lf 53328528793629) (lf 981890277923356730) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 107762877497376) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 7674701295563557027852) (lf 16040911047) (lf 16040911047)) (node (lf 1080947482513244184) (lf 891813893100847152) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1335431) (lf 100064886734902) (lf 891820490707484740) (lf 1335431)) (node (lf 123705863938201) (lf 125358956036154) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840311429) (lf 1130525563267301412) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117024664420122824) (lf 8191029990041315360788) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7527046286980775231620) (lf 1026915283241369624) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450149) (lf 1117024662674341964) (lf 1450149) (lf 1450149)) (node (lf 981897982156300426) (lf 1130517869235929162) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023607) (lf 7305676347593705472022) (lf 2023607) (lf 2023607))) (node (node (lf 99516339658901) (lf 1117012564825030684) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 2056376) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556937) (lf 8191075019440519381000) (lf 123709085556937) (lf 123709085556937)) (node (lf 3277083) (lf 6494001599448057430048) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 16644472938) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211743) (lf 108861583835156) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364451359) (lf 7010429357724455305228) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277151) (lf 7305703377987562766374) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 9060728890) (lf 7453367415764194721854) (lf 4630618117)) (node (lf 2886000675) (lf 131949851967546) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558850871362) (lf 1130507971483648042) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 62129856897103) (lf 7305649324896429572116) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 1116998270905221144) (lf 1433759) (lf 1433759)) (node (lf 783720904639398026) (lf 131955623444592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 7231754255613330292744) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248952513) (lf 7674701301061115166742) (lf 17248952513) (lf 17248952513))) (node (node (lf 10256632915856673923090) (lf 8043600165833586163756) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 819754100241744018) (lf 1130493675550572552) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728707) (lf 7231871349203642138632) (lf 1728707) (lf 1728707)) (node (lf 3309863) (lf 936849888300892192) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 7527136373262611120182) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 1130512368188047382) (lf 1581121) (lf 1581121)) (node (lf 193520556703776) (lf 6493974566855176880140) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375473) (lf 7674737338654227218470) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1368199) (lf 15302557831) (lf 8781587036667273412678) (lf 1368199)) (node (lf 11611185285) (lf 1080969471202246720) (lf 11611185285) (lf 11611185285)) (node (lf 14027399367) (lf 1130525564072607792) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 7305766418486741418004) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 136349643423768) (lf 10805715085) (lf 10805715085)) (node (lf 130303739076749) (lf 136354744500320) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 7674512142180183867400) (lf 7449731143) (lf 7449731143)) (node (lf 3514795) (lf 7305631313796454940698) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929301) (lf 125358554054700) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107859607) (lf 1130534357481406472) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 7674638242969750470664) (lf 2023575) (lf 2023575)) (node (lf 3440955) (lf 8191264183819008819232) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 8486484158687564480566) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231119024) (lf 111061009776666) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676963) (lf 828759097855049740) (lf 15906676963) (lf 15906676963)) (node (lf 702645114081869848) (lf 7674701312056231444522) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1155085) (lf 1080987064931844192) (lf 1155085) (lf 1155085)) (node (lf 12282355879) (lf 125357748371528) (lf 12282355879) (lf 12282355879)) (node (lf 50033081294923) (lf 1130517868430622782) (lf 50033081294923) (lf 50033081294923)) (node (lf 141303419117745) (lf 7305604289999667413014) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013707411) (lf 864776894657544220) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 1117024664419172454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 6125012661583527231496) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293455) (lf 936849887898239002) (lf 3293455) (lf 3293455))) (node (node (lf 10805780617) (lf 100067638591542) (lf 10805780617) (lf 10805780617)) (node (lf 12953526453) (lf 111060070252556) (lf 12953526453) (lf 12953526453)) (node (lf 16711950489) (lf 7453367386077380771848) (lf 16711950489) (lf 16711950489)) (node (lf 3342663) (lf 7674701308757696561188) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293661) (lf 105560230330426) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 111061412429856) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 8191237151226128269324) (lf 131407143297191) (lf 131407143297191)) (node (lf 774704907143184412) (lf 7453340386469849055280) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 286739) (lf 116559776374828) (lf 7453376415266868084784) (lf 286739)) (node (lf 87046200935750735069642768) (lf 1035937872303685690) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953832472922519257092) (lf 1130534359092019232) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175128777) (lf 7674755338759085572108) (lf 16175128777) (lf 16175128777))) (node (node (lf 9887797121270329483268) (lf 126452897923174) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416508069) (lf 109959619362888) (lf 12416508069) (lf 12416508069)) (node (lf 12175256455500821782594) (lf 1130514570298343492) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2056419) (lf 7305631311597431685142) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 136349911302172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 16644030570) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 7674539163777948139528) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293461) (lf 7453376403172240179226) (lf 3293461) (lf 3293461))) (node (node (lf 50029859676187) (lf 125357748813896) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526425) (lf 1130534357749841932) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 7674737322161552801800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260747) (lf 7453376408669798318116) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335443) (lf 1080963975187660854) (lf 909835988728627270) (lf 1335443)) (node (lf 123708011454617) (lf 125359358738490) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 1130507971215212582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177933) (lf 7674539170375017906196) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187979) (lf 819738698957897752) (lf 1187979) (lf 1187979)) (node (lf 1515697) (lf 15302557802) (lf 1515697) (lf 1515697)) (node (lf 44535388921869) (lf 1130534363252768862) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105595) (lf 7453277321781414592534) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626117) (lf 1035913683316555804) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607917) (lf 16846028880) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579089) (lf 828752500516749320) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211553) (lf 7453250305681208459296) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 900819985864540214) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732696719620923932702) (lf 1130525562193559572) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15101321435) (lf 7231799293808627335180) (lf 15101321435) (lf 15101321435)) (node (lf 3473761) (lf 891813892429758502) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 116561655423048) (lf 8781541996272953114686) (lf 10000343173)) (node (lf 11476983971) (lf 8265123235300205346880) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1130517867088445482) (lf 15503843527) (lf 15503843527)) (node (lf 69826438291535) (lf 7674593213570546450452) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 1026932875427676184) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 136354744451162) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 5534689829625983565832) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3195139) (lf 8191237156723686408214) (lf 3195139) (lf 3195139))) (node (node (lf 10671562903) (lf 918828887084318764) (lf 10671562903) (lf 10671562903)) (node (lf 101167217918100) (lf 138001058430984) (lf 101167217918100) (lf 101167217918100)) (node (lf 14295916693) (lf 8781397851398063046664) (lf 14295916693) (lf 14295916693)) (node (lf 3260715) (lf 7453340377673756033056) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 864791191127326774) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 1130491477735243802) (lf 175926222913568) (lf 175926222913568)) (node (lf 17248821457) (lf 7453205258689818394636) (lf 17248821457) (lf 17248821457)) (node (lf 3539313) (lf 8781650069469870669862) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1188963496839159812) (lf 1008926172627337306) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 99517413499013) (lf 1026932878648901704) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 138002266783818) (lf 14027399365) (lf 14027399365)) (node (lf 16175194349) (lf 7674728321559367811092) (lf 16175194349) (lf 16175194349))) (node (node (lf 14026940553) (lf 8855211860285916020764) (lf 14026940553) (lf 14026940553)) (node (lf 1062946280693858444) (lf 1080987064327864416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 6124994647185017716744) (lf 16040730831) (lf 16040730831)) (node (lf 3293449) (lf 7231871359099246788634) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349911) (lf 1026943871886295084) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 87970325725196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 909828288926007304) (lf 1745097) (lf 1745097)) (node (lf 3309887) (lf 828755800930730020) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 8855473083357955145782) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1130493677161185312) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 882806691430170636) (lf 15369543845) (lf 15369543845)) (node (lf 116558434197528) (lf 7453376411968333201450) (lf 116558434197528) (lf 116558434197528))))) (node (node (node (node (lf 1106053) (lf 94567328989228) (lf 8781560002974881234992) (lf 1106053)) (node (lf 88521357631641) (lf 112157300195386) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311491) (lf 138001058660388) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712081637) (lf 6124994653782087483412) (lf 16712081637) (lf 16712081637))) (node (node (lf 95118293049477) (lf 136355549077616) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637129) (lf 136353670594636) (lf 11879637129) (lf 11879637129)) (node (lf 113813212455107) (lf 1130534361507938372) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 7305649325995941199894) (lf 1859763) (lf 1859763))) (node (node (lf 10182728842672787832836) (lf 1026926278626246684) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333661712) (lf 16845553686) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553310987325458780586000) (lf 6493974564656153624584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277079) (lf 6125057710773940551712) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 15302557876) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 1130493676355878932) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020317460381850) (lf 8781559980984648679432) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211601) (lf 8191264186018032074788) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1089541) (lf 119855827861562) (lf 936859785516154954) (lf 1089541)) (node (lf 8265006124671624773784) (lf 15301853242) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 56629748359235) (lf 1130514568285077542) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906480301) (lf 828750302298767380) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 864774695634288664) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 126458065141862) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 5903588682303826657288) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438225983) (lf 891813891356016662) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6641530511650192507012) (lf 85770363551772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 81372987424776) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906933904) (lf 7453223270889304653832) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195173) (lf 7305703374689027883040) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 125356539854902) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 1130493676490096662) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 7010456379322219577356) (lf 14967070879) (lf 14967070879)) (node (lf 3408231) (lf 7453340380972290916390) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074117765) (lf 136352864723016) (lf 7674737355146901635140) (lf 11074117765)) (node (lf 1315075282931302404) (lf 981890280339488832) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 40136939708425) (lf 138001058758704) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538450182222) (lf 7453277320681902964756) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2214731785) (lf 981868290106933272) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 1035947769519194202) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 6124985639985762959368) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 7674755344256643710998) (lf 3260675) (lf 3260675))) (node (node (lf 6715326495144419672198) (lf 94566456180780) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 108860778528776) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 7453250292487068925960) (lf 1728711) (lf 1728711)) (node (lf 3244337) (lf 7453367399271520305184) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 8043699250522946633782) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1130496975293464602) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564843680) (lf 7453223273088327909388) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3219847) (lf 882806693443436586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989885655154697) (lf 119856096428122) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8412526040113556504708) (lf 1026940575230410824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 15973417070) (lf 13490495625) (lf 13490495625)) (node (lf 132507191877809) (lf 8191246162823429537812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252833928) (lf 7084369465202851627036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 136354878750822) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 3244301) (lf 828755800259641370) (lf 3244301) (lf 3244301))) (node (node (lf 12416393367) (lf 1035922479409578028) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 1130496974353940492) (lf 12416639157) (lf 12416639157)) (node (lf 2040033) (lf 7231979435594699227144) (lf 2040033) (lf 2040033)) (node (lf 3547567) (lf 7453277329477995986980) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 136351656689718) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 138001058627616) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1071957875780075532) (lf 61029808136231) (lf 61029808136231)) (node (lf 1008889888743620632) (lf 8781559999676346351658) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 1597573) (lf 14228553863) (lf 936853188446388286) (lf 1597573)) (node (lf 123705863954585) (lf 15302557754) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 111061680865316) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040049) (lf 7305586274501646270484) (lf 2040049) (lf 2040049))) (node (node (lf 7526974222789667537028) (lf 954848893110288408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1368201) (lf 136354744336460) (lf 1368201) (lf 1368201)) (node (lf 981897982156300482) (lf 1130525565549002822) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16712130743) (lf 7305658333195195957270) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 8265042150715703230492) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 16845684774) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858317001) (lf 7305631303900850290696) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162395) (lf 7305649331493499338784) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426501156891) (lf 15302295658) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564735) (lf 138001058529300) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 5534689831825006821388) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473755) (lf 7453250308979743342630) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 9329000506) (lf 1071971072872398928) (lf 4630585349)) (node (lf 1335331) (lf 131948912394298) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347394) (lf 1130500274902138922) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 69826572574827) (lf 7453205263087864905748) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302663) (lf 83571339903000) (lf 1302663) (lf 1302663)) (node (lf 1342130966025822242) (lf 16644735082) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 130305886871693) (lf 6493884492663606050824) (lf 130305886871693) (lf 130305886871693)) (node (lf 1720444884026638398) (lf 1071957876451164182) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7822230220957885309060) (lf 136351522848812) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 1130488177992351752) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 6494001586253917896712) (lf 14295916739) (lf 14295916739)) (node (lf 3211559) (lf 882806692772347936) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 136351656132662) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935485086) (lf 138001058545686) (lf 105565935485086) (lf 105565935485086)) (node (lf 193520556818512) (lf 7674539165976971395084) (lf 193520556818512) (lf 193520556818512)) (node (lf 3285391) (lf 7674728331454972461094) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 136353133191244) (lf 7674755370644922777670) (lf 13221798021)) (node (lf 15369281699) (lf 125357211500608) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614661) (lf 111062486171696) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957436039342) (lf 891813891221798932) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5436088337) (lf 136354743910424) (lf 5436088337) (lf 5436088337)) (node (lf 130303739125901) (lf 1080983765792981082) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 3326211) (lf 6051252716781923729434) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 954875282731925548) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 114358336749576) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826967) (lf 7231916385199915925512) (lf 1826967) (lf 1826967)) (node (lf 3424567) (lf 7674737335355692335136) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 918834387998048310) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 1130507970409906202) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 828755799320117260) (lf 15504007363) (lf 15504007363)) (node (lf 3408255) (lf 999900283755282474) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1269899) (lf 119856096591962) (lf 1269899) (lf 1269899)) (node (lf 161635054829607) (lf 125357748207688) (lf 161635054829607) (lf 161635054829607)) (node (lf 14027399305) (lf 111063425695806) (lf 14027399305) (lf 14027399305)) (node (lf 17248952529) (lf 8191291198819703324692) (lf 17248952529) (lf 17248952529))) (node (node (lf 1812127763) (lf 819740901202378780) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1080990361923174502) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 8191029983444245594120) (lf 1712209) (lf 1712209)) (node (lf 3211535) (lf 855785094605422618) (lf 3211535) (lf 3211535))) (node (node (lf 10268876937) (lf 94566456573996) (lf 10268876937) (lf 10268876937)) (node (lf 106115288719513) (lf 1130507969470382092) (lf 106115288719513) (lf 106115288719513)) (node (lf 2039961) (lf 8191210127429340741640) (lf 2039961) (lf 2039961)) (node (lf 3211591) (lf 936849888569327652) (lf 3211591) (lf 3211591))) (node (node (lf 35736342732825) (lf 1008911876090232890) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 1130511269347491872) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 7305793435686459179020) (lf 16040911015) (lf 16040911015)) (node (lf 136349643497496) (lf 909828291610361904) (lf 136349643497496) (lf 136349643497496))))) (node (node (node (node (lf 1597575) (lf 864791193341919286) (lf 909834889216999492) (lf 1597575)) (node (lf 106113677893777) (lf 1035947767908483130) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 1130534359360454692) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 7010456383720266088468) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 774702705905336344) (lf 253969) (lf 253969)) (node (lf 12416491657) (lf 1080976069211586636) (lf 12416491657) (lf 12416491657)) (node (lf 981896882577490058) (lf 1130525565817438282) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105593) (lf 7453250300183650320406) (lf 2105593) (lf 2105593))) (node (node (lf 117108525703317) (lf 981870489130188828) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460909) (lf 16845881406) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 8781370829800298774536) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293467) (lf 7231871362397781671968) (lf 3293467) (lf 3293467))) (node (node (lf 711654513434574986) (lf 12080627818) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956087) (lf 1130512368053829652) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 7305577262904345001996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293535) (lf 7453277330577507614758) (lf 3293535) (lf 3293535)))) (node (node (node (lf 2483200005) (lf 9329164346) (lf 7674728344649111994430) (lf 2483200005)) (node (lf 11208532131) (lf 16644030522) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 1130511270018580522) (lf 13490512067) (lf 13490512067)) (node (lf 69826572574799) (lf 7453223277486374420500) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695903) (lf 864774699795087384) (lf 1695903) (lf 1695903)) (node (lf 783720904639398026) (lf 16644735102) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 7305541231908302716936) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248821441) (lf 8191210135125922136086) (lf 17248821441) (lf 17248821441))) (node (node (lf 1252017190694215698) (lf 819749697295401004) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 101716973740181) (lf 1130494775062216712) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728659) (lf 7305658325498614562824) (lf 1728659) (lf 1728659)) (node (lf 3326247) (lf 999900283084193824) (lf 3326247) (lf 3326247))) (node (node (lf 87971467575444) (lf 8043645207327418089526) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356162593) (lf 1130514567211335702) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321425) (lf 828750301761896460) (lf 15101321425) (lf 15101321425)) (node (lf 3441009) (lf 8191246172719034187814) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 126458065379430) (lf 8191291228506517274698) (lf 1630343)) (node (lf 15369347237) (lf 136352327614528) (lf 15369347237) (lf 15369347237)) (node (lf 14027399367) (lf 1130534360165761072) (lf 14027399367) (lf 14027399367)) (node (lf 62129856716849) (lf 7453340371076686266388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 774704901707366428) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 125359358984288) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 8781316786604770230280) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 7453205266386399789082) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 136353670332460) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 81373255860236) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161600663) (lf 8191147077034557440008) (lf 14161600663) (lf 14161600663)) (node (lf 3473723) (lf 8781559994178788212768) (lf 3473723) (lf 3473723))) (node (node (lf 10805829783) (lf 981884782781349942) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119008) (lf 1130514567479771162) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789637) (lf 7010555458514021908492) (lf 15369789637) (lf 15369789637)) (node (lf 774702707851493400) (lf 8781505956480817807402) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 24740152582149) (lf 136354475335776) (lf 24740152582149) (lf 24740152582149)) (node (lf 15503581351) (lf 1035937872572366920) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 1130525565012131902) (lf 50032947060803) (lf 50032947060803)) (node (lf 9445818464107209818288) (lf 7453178242589612261398) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161191059) (lf 900805692213379100) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1080990362862747750) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 828747002958528520) (lf 62127843434569) (lf 62127843434569)) (node (lf 3326223) (lf 7231979445490303877146) (lf 3326223) (lf 3326223))) (node (node (lf 12416458905) (lf 136351657132086) (lf 12416458905) (lf 12416458905)) (node (lf 106115288703129) (lf 1130514566540247052) (lf 106115288703129) (lf 106115288703129)) (node (lf 1117015867118911640) (lf 7674728314962298044424) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3424585) (lf 7305793448880598712356) (lf 3424585) (lf 3424585))) (node (node (lf 35736342700049) (lf 1080969471201902650) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 1130514567882424352) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 8781532961585907662860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 981870490002604060) (lf 7674701315354766327856) (lf 981870490002604060) (lf 981870490002604060)))))))
set_option maxRecDepth 524288 in
private def p45662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31341da82c9183e0b2c5c3804f00ea20243528c0721de0a7c5ae87510352025405590d103460d3c1ad835917ca2f1461a80f7047a43e23a8c0d521de1d440f781eb03ce329c5e28be521ae055c890c0f7223f029488ec6f922371b3488cc70d027d1d461dd83b706b60d641de8bc5186a055c11e8750a22f079c8624809876a1ff462680ad016602f417b82ed186a317c11e82c90596307c5c3804f012a06a440483b3077a0f2c6039115053e2d7288ac75102a205640ab8ba9178a444e07c814e8ea3035487782050e4a1ca439586c50d9a1b4437a87350dc61d44052827500de019c18885ed086213fc01b8c99194a115c6474809815a02cc3fe8c4d076a0bb462f82c9183e0b2c5c3804f012a0bdc61a823d069e0d6c5e2829f16ba443460381b703762022886c2730e6a1b1436f80d121de43e40ab90ff8002019a87cc157027a437613988e38e1e1edc39d480997ca03dc0e88ba9053e2d740aa803301a21e1e09e80670e121c0e3e686de8a2f1f3c38143b58a2e1e1c86e83b3076a145c3c390dd11c61ff487c8c4c8f0f1a9440488e30d121a0405581ef03d6079c0f08ca7178a2f9407b878721fd43761de86a50a2e2024471910d015a03041768c5f21be43746528c0720f6329c86b90e7019603445c38b5d221f011484c510b8946121a881cc0722030f2c63850f9a2122f1228bc7fd0a2e313287bc3c918e11ff603c90f68a2f43e41de91032202238c352910b194e443c1de805b11c60eec1a7835b06be30d411e82730e6a1ce436286cd0e961be43fe8c5f0a2e0c223fec8e306560f3c60387fd0186132c27280a501ae32923fecc0700ea01dc5c381c117ca06b43fe510ba1f20ef4881805b2202238c86b910b07760d3c1ad835f186a08f413987390d9a1be405280c50a2e0f3c60380c901ae2e1c652807521d2030c5f284e10b06328228bc0c5077a016c3538c5f07c6437c06580d1194a2e1c5ae8075008a059403980c30a2e0262885d0d70d4a02cc06082ed21d2317c5f290e70b06437c065910b19414446258849ca1f343e4881510b893a32942588b86a20744044718bc522060edc1798c4d22134424864c0f101ee4322881d103194e440447186a5077a442c887c0ad016603041768c5f21ba437c603907b1949442e880910ca2072f1488088e30d4a435c881858317ca01dc0d390f701e2313488483bd221644361dd837518e1442e03b86a50346238c05680c105da317c86e90e7180e032c0db8b86a2130ecc1db834f05ee050c61a91078e2208f413991058daa1cf2881c5910d4a1a2434090fea2031a94344868103de07ac0f38ca717ca160c87fcca121fb42c42b147b18fae1f443d850fb8e7a029436a86fca1f30ed41d950e98d4a43a287bc2f3058143d683d8ca691c743bc60388e317ca07445e28c7121e70d6c878c3cb0765238e8778c07038e027c3528077034606d40d481b717522e1c01c80830dda1b243a690ef180e071c04f88e3076e0ef41e7830918bd43be0e386a50392072c5f28bc500ee43a2875c23d04e5238e0e386a50166030417b82ed05e643ac61a8c5f189a329c11e85b111c60ecc8778be5034e04045e281cb0b86301a877c1d121db0ed45e248e3838e027c35283bd21da0c245f2874b03921b14603874104460ad40c7818511c543b635281a3034e088c0808c0703962f12875c6a503b207545e28be521d304040d350e78612439605290e38e9643863e686f4a1bf1a9406c83090e961b1437a80a5099a133c86a50dd8d4a0354184874b0ea21b1436886f50e56029486b8ca70b6216cc10481a921b6068c5f2478797ca301c86d90d70d4a160c4718195038206fc38c871d009a026436486d109461bdc3c38487014a0fa406b8c8f0976329286dc1a9035606b45d48b8721b3013404a50d78d4a136c26b90d5993242c465050d3816e02e41dd50d18156433e05683baa19b152409947c18fb2198c36dc6db0f81432e1f183b6a19343145f250c784c642ba862c6a5218701dc0d350c186b231c21dac35b18e10ece1da80bd076542fe17d865b017e0eda85ec14906cd42ee04684c8836706340d9476b86660d1a36ec24500590f0e3d486dd0ed60f0a08fc11f037d0c76197831d018542e633386aca16f009c01485da857b0bcc15e47d38c56106426045318d6219843e987d50f7914a629480af0a6142d60098029084542ce1a080fd025d42c603d84e907ee1282857c37d068942b618690ab8e6a42a63e6874aa14f02ac05785b0a14b02bc05f822ca147017c34c8448a1430164071817100e5427e3db870e8bf311242f985f90d25427605a80bb0059091612182450d25426e351817f0afd426602c80eb02fa425e23a8072a12b038c0ef81650455424e2668512a123038c0ef81650459423e071805902fa42362378072a117160483d907ea11305d42bf508781f204c211ac0a9016e08c2117c235015608ba842c4e50a5d420e21a850f21031dd43e6878c8b9b1734356507f96aa160c5ad507d8d7e1ab283bc07b07e241da22bc4e300be115c1f78448a0f7078c2e284e50b6141e602c80e708d601ca83bc4ad09c2126283ac53d0a7e1a441a2907384da0964016507185ea0b02837c247057941b631786aca0d71f543e945398a6e14e401650698c720292833c3030cc9419612382f10505418e28285091529) (q (ReplayFast.packedGroup 6 0x137c26e83b5231742c464b5189820e44e43fe913ea30f1c3409e51858d4a134c26f8c4720f631228c1c0f101ee445c5e7518180ce000409e5169a2d202928bfc0cb007645f6041830922f71bb48bcc7cf0e9945de03d84e1018545d68b880a4a2db45b405251738f921c3252dca6314ba190452d51718e1a45be3e486f8a29b2d1c0688bef17a645340ab80f722db1bec8b5d09f0279041e1458106a2d31bf418791678daa1d4a8b2d15d17c607645d5515d83a207545e1510d800a10da13dc0d901a22d62083c2f700ea442402e86a90d4e1a2c34482e104f644341db83bb077a0d641af910307c6030c8a1915b020e45745db8c4f17a6074426580750d121a1c87380d901a231ac5a3804509c2138c04c909d097610028afd15f22c20b248b1cbd103a22ed28b0cbcf03a22eca8afcbaf03a22f228aecc4f22b34564607515b80ea06ec86c5159859230e28abc783091145563e68708a21b06240e381ef03d6079c0f0910d181a2ebc5e48be7183a035426f912102ae303c1498b3ca2a701d40d481ab012a01345c7510d831207840f581ef038e44345f68bb518ba137c8a88b430526313a8a8c035019e055c8a7c06722930294870d0e10dbd44360c482f700ea442489f823b03c2079c0f781c7017e1aa417082c9052a452403a86a501aa03648868c0322222ffa8a4d1490e961b1437a914d98da137c052514980ea1a94186865f18d644348888c66a27f0a5461c51158f6e1c72886c6a509b2187c4b182b70e861b2437b80a501aa2f1c2c18c0484f70bdc353827b07660eec0f0829507c5440e35380ab01ba432a609cc13167a113c60a43b598b230645ff8c9f0592035426f90e683131aa41da913f00ea062419282f722060b84884c2470589440e1928c7122030f24877c35907650c960c48c1f186a08e41da82c70d520c9404f81c721de301c8978c5f05c20bcc1dd83b721ef0d3c1de9146864b062460f8c35047244fc03a83252202317c176910321ee0eec1db834f079209cc39c87c90ea21be406184cb014943de1da913f05a631340f78ca721ae029437c86cd0e7243ac1a790f6a2070ed48808c5f225e301c0678b5d220607ac88490f7a1ee0eca884c68b0d020a941b3510385da0c7c1db51018312307c61a8239076a0b1c35482ff05c20bcc88090c101aa301c8918c70a2030bcc89f8075058a007419284cb21ae030c0f78ca6a183029487386f9077a1b341d98739069e09ca0c4d13f076a0b1c16a82d9189a317c0c481c703de07846538c0721ae035405286f90d9a1ce48608c3521ce43b687583bd21930d3c1d950c18312071c89f83b505b2317c0f78ca721ae078460380d5014a1bd4362874b058e0c241de90c10765062689f83b505b2317c16386a7219206a48948be503120bdc1dd83b706b20d7c1de83e3178a0a240e88b5d01a243d20c4d0c9035244a45f2913f076a0b546268c710312301c1e590f3178a07448844189a27e0ed416c8c5f22922d7406882d5189a30d411e90c9035244a45f2804f064a01d404b82c721de43b41d983bd0612437c3a58ca50d8a12ec25886c30e82323c65082b5006e0fa40c4800c8e071c0c39a50f58d4a437c8738ca521ae43d2864d10302a244fc8868c0722862f94880834f076a0b5462691150d8a1c2439a90eb186a0d7c5e290c92297074409e5115a2060544880913f076a0b6462f914916ba03448868c07058e1a2c34086df0e96019c88a830900660ef45d483b702e60bdc1b35103a2020d3c89f83b505b2317c8a48b5d01a2443460382d5189a0c9488183b704560bdc0dd8c35175243ac01987350d8a1b7c0338c7102aa0d6c5e25103a21a440a8a1c1b7225144068868c0722020eca88ac15102ba019c0198ba8a21b44348a48b5ca21b44fc1da82d5189a450c17b8c35047a02e416c8c5f21da0ecc1de9114a1db44fc1da82d918be0b54626823d069e44348765149853e31c28a3c309215609ca8a2c7cd0e69450e0f9913f076a0b6435383bb076e0dd41f1513fa27e02c48a1513f970e0ed489c912f180e0324354913f05ca450c0f781eb03ce329c5e28be5228e055c8a25147a1ae43bc8905143876a44e41769142a28b0a6c5ae5143a1ee0eda8a0c7cf0e3144fe5c383b5227244bc60380c921de0bb416386a505a20b1460f8027005600ec88b8be5035a020c37586c50e2e44fc1db80bf03de07ac2508ca7178a328407b8583032944fe1da90f722731aa417182e700f20bcc89d4325876a1aa405380ab015a0edc192913905c644f6173913b84820b1289cc3b5015602b41db832518be0ef416380e101ba329460390ef21bd420e25186a5216212d42588c99191e329426783e7089a44d465384eb0b6216cc84151378f9a1dd289ac4cf03aa029437c86cd0ef210d2899c195014a1c64898c7cf0ded44be0f082ed079e0eda1dac3b518e1447607b911ca25b0edc06183bd09960814895c0a521c21c92894c6a521b701dc0d150d3a1b606b403a8b8690131a9c1d983bb05da0f8a3a8c68b0d02016c02e836721a50ed63fe8c4d076a006400d8059015202dc05c90c516ba0edc8918be50792301c86d875118bd0ed63fe8c4d1012448c60383b518be0f241d9834f06b60d645e28c35047a0a641528273183e2d7439a8035019e055c893c6c5224b1b7c033512383c20f2c1db43b58ffa) (ReplayFast.packedGroup 6 0x138488851b18d4a47648d880d501a22cec59b8b552116187c56551d989b2137464851b18d4a46c46158bdb192225ec30f873914622b2c8ebc6cd031e47328d8d1d712f61cf488686d516aa1dec8d851d78d4a2f2c617861f07d628c45658437031e47563be86d9814a1b6437f510d8e6a1cf436286d50dbe1dec88651cb820e472403a86810d0e17fc0f59193031211c46108c411682137406891cb01c2474c0609111188a0fac21b87750ef61b1436a86df0e7a01ac0018274a3a707ac8c98bcf00b60eec061834f09ca09dc62491d18e7207548e7c6cd239b1be405251cb8d521a9c33f91c6a39301d40f582f305820eec16a835b0559471e13d86a5179e31046238b4109ba197c5668a33031e471605286f50df21b1436686df0ef24436886806aa3871f243bc51c185e630e28dbc1eb23260edc1dd83bd069e0c443a586c50dea1cd40528277236d46fe2258477237546f639e87a10ef546ee34086870bfe1aa4353867f232d46e657b8a3305620c328cbc6a5232e134c32f8af7159a28cc158830d0e961b1437a8735014a25ec8dbc18f1795465e6188c9512f6137439e86d50ef610ea8cac27521d308dc16246d181aa1b444bd8be921e630924bdc23d04e91b4606a80a10e7a1b543bd86d117f643cc63146d1889610ea238c1070312308c8d0897b21d20314368805b03d611c461b823d232e0114155919518b6035c5f6816500e6112c8db82750e7a1b543bd8465087631528dbc5ef08ca31528d8c3eb086d4656022823d03d6464c5e8807523621cdc39e86c90daa46543bd8c5d09ca46848888c59236b158462a91b38bde46928d8c1eb00b6468c1a7880902ca425a8cbcc2303d611c461b823d23262f4406286a51686033c0698bed18b643cc83d82ad18ba013c8ca86c90e6e09d42f7855b18a9465603a91a10e861e0c8cb911118b2187c2c182b709160b1c8c7c4a30131444603a86a522211b4687480c5013e25ec0c4810718462ed48c78471186e08f48d88b43019e2fb48a1919517a209cc07b873b0da21c3c09e815102aa313c5ca83cb037608aa8d8c2ab189d46ae1588a32a31f43a404f81892342041c0f0918f234f1a9c345868106ce0f8c1d951a587d610f2874c189234243a40e381eb03c24692874c97b00ea041c611818908e230dc8d880b9018243a48b191aaa1d308f48d086a523262f4487482750bda17bc62a90b1234e3164052861f0dee1b243c1856118ba160c56a848d0c760f9456891898c321122874d19317a2468439c86cd0df2029487481d517da462462e51b1820e308c0c4897b08e230dc11e807523421a9434586870d020edc1dd8375069e1d44881836704e6030c8c9873917a21b3437c80a503aa317427784eb0bfe315462c85ef0c3e28c40c78aca88e301d48d08c230d4e1a2c34082f305820b541db83bb058a0dd41a78015003a08dc881836707c60ab413981650e7a01cc36a844b08e211943bd8c5318aa0f9c8d7c5ef086d46b601382c4a357468405286f90d9a1ce48d19195234b313c8c7c2a10556463a8d1c27321d608dc61b919d85e60b128cac34f233a0eca8b1c07521d2458c8c8d14317d925ee0c491a1020e308c352913916e21ff461b897b0766468c8d29195014a0eec05980c121d22fb48c88bb522c607648948c5d2353088c2d85191847a1a948c991a717a231540ea85ef18ba09d483d919118b543a60e481cb17a243a45da51a7a3262f440ea856118b9469611e86a50dee1be436486cd0e861ce413a85ef18aa42c462c861f056e0b3460682a1189d468e4bd83b316e203245f6919d8796313a8ccc04b00e525ee0838c2322721ff461b823d16e206248d0834f04e61ce436686f912f646560e381e1014a03245f6497ba32a316c61191390ffa30dc11e834f04e61ce436686f90e6e1b243c18b7123421a2c340897b014a03140648bed233a0d9c1bc83752331468635284d909ba467e62c90b118a946768c98bd100b644e43fe8c3716e21a9483d80eb18ba137c05280c71686465c8ce83ad0186004484c519d82ca466e07591998b9208ca8cbc4df09c2138c62c8c550c3e0fac2c1848c92f71a944bd919317a207540e48c5d20f62fb28cacc2322721ff461b823d069e09cc39c86cd0df22dc406684d3014a071c4bd919317a207540e48c5d23222fb28c9c07721d1464626987390d9a1be406680a5038e1cdc3648783231213ac2778c5918aa187c25383eb09114626352917f8b8616c28a6c5ef087525ee0e3868b0d020d9c5da837906ea072c0ec83b717da317405683b58b8608ca083c18905ee041c89c9189076a071c1db83bb06ea0d7c1408c4f0d4e0f8c1de81c7013e01743528b7305962034184874b0e9a1b1436487410dda25ec83d80eb22ca030c89481b509c206a4041800300720adc30f8ba092f7071c35486a70cfe205432f8bc103a20a2c5f08c1b225206a48bf481592e225ec4ba43b583124624083913905ee01741da81e122460edc1dd8281189e2dcc1de86a50596463426584d309be203406180eb045216c4651480d902a203c320880c92f719044bd43b585ee1a9c1da83e307660edc1a7835f03de079c6278bb7052e45321dac2f7050e0d6414983b307760ef40f781eb076a463c8c68b6916c62dac8a88b2ca31f2fb46068b4322a22ed28c6c2cb0196439a1dac6a509b2))) (q (ReplayFast.packedGroup 6 0xabc35486a503aa160c4b182e105420a8c32780a50df21b34612873912f5193e0688b468b3b07ac2b086a52162464c02d8bdf185e327c0ea823d09be430406280d501b203440658bff193a2d545bf847782ca011423080728567158435290b123260b1c16482cb0566197432f8303060a11dc5ef8c2f193e07544bd84df21f5147e8b7873888ef136430f84770d4e1a948e580750a3e1b3439c897b18622f2c60480e109c6160c027845f054214bc52580950b33088c1f1451f80ea1a9437c87b5014a193c0ea8599039e16745e48be115822f1c525804f01c2088c04a4477970a30746198ca300ea013c070809912f6128c25d8737191a1b241f49156856715848c982b309b2187c32487b50d9a1ce423b897b186511de352851f0c1211dc565451f8d4a2b4423bc97b0b062f2a159c2cb05920b1c2b086a52162464c5bf8bdf185e306464f897b009e137c0ea87370e721b2436687190df21ed4052864901b20ac464e80750d4a42c48c98bdf01c202542b081a9193e137c0ea80a50326035407a8bff22b62e820fac1eb2326062423881070d521a9c34386810bfe11dc28f81f500ea0acc16382c911ca203433f861101c24444575861f0562324460c8a07009e0a8c04c8b550976113c64348e585920b1c35386a50cbe46fc18183050562296457d8acb11ca18fc0709111123602940c7859d17922f8c150907b07c5246e03a86f70df21b2436687830e7225ec6158c2f18120fac244804f231d23966188c9517c225ec26e91d70e7120368d58af6856707d428f81070d021a1c2ff81eb2326062423886a90d4e0acc5e5823d12f61cd439b86c50d921d2c3a182b70c3e2f7c888867f17c2036432f91b885671aa428f82af05660b8412f81f508ee041c34086870bfe062423886a70d4a203433f88e51236252c32f91bf1862325411e897b09ba0a8c39b827b0d9243043a1818f056e258631b8ace929701d40f591930d4a24a457b8acd14662bfc04591b10126191413d849d018246da48dc6a5193a476461780d90cbe08f48608acd031e28ca406c6a90a3e0abc15982e104be07d423b81070d021a1c2ff81eb2326062423880e12222476448d88e5185e08f44bd87370d921d0c15b82b5129624a48d8880c92971a9431b8acf0546063c5aa80d12181246e35482af05c2097c32e82a3101a239630f8aea901b30bc5aa897b01a242b2159c1f50a3e11dc08386810d0e17fc0f5919308e2062435486a70d4a25844a5896f12e625c4159861f0c8a19fc0709111185e2f7c0c7818d2182239406a80d12362422c5ff41f58a3e041c34086870bfe07ac8c9818908e21aa435386a5227246ec0e091d123a60b2c0658961129625bc48d897111ca0acc060867f031a20345e58bc712d207d486051d396da2d945b4897b01aa072487d480d8d4a20344b0894b12de25c4472861f0a46063424e8bdea3a31a9426584d309be13748ec8b7b192a325c03d849d059616c42918970a37711dc0f5847103121a948e891bb09a6137c26e8c9520f6325a8e8d193018a036406880cb17062cb48d885c9212146ee89c851f020e1a0434385ff03d6464c0c484710d4a46ec05680af076e246c11482cb0b62472a8ddd1390a3e11dc08386810d0e17fc0f5919308e2062435486a723a219fc8dd897105962dec5b28b830cbe114449491b1165947460f591930d4a41ec8e582cb23ca246a8e5cb6d16ca2e148e8897a92371a944b0894b12de25cc31b91b68a3f041c34086870bfe07ac8c9818908e21a9428f91c918422f3c6208b4109ba03448e58b6f00621b44228844f188e30fc83b8c45123603ac83d91e523a631242c1886a92372dbc5e786a503822fac0d691e3124e120448d51e583d6464c02d81690b9208cc11683ad2226070a8f1c1c9035a4786052808523b71bd43e686eaa397476c28f810723922d046208075239611442278c47187e038425d91df80a202628edc4710a3e041c8e48b4101a2062462084dd184211dc0f591930d5244e4170825f00ea472c0278451089e311c61f80e10976474c21480970182152429585c9037d472603c82f30582472489c451f88ee07ac02d86a70a3e01e417982c1058a0edc1dd9139002a0d6c06d807302ca0f8a28fc477020e1a0434385ff03d6464c0c484710d5230845e78c4109ba147c07391b123b60a8c1708c0b047209d439a86c50e9647745b780cb059e0c328eec075008a02528edc6a90d4a0a8c1708c0b047209d439c86cd0df246fc8ed89270c6e24aa8edc185031a02941828960a37f28d431b8a3092531a945668a33031a24a28d8c05b233201cc0b2815f037d466602280470385147e0c48c4109ba11dc08386810d0e17fc02d84710d521a9c352867f188e036432f8acd14662a048db844d015a30fc0b6919888ef041c34086870bfe07ac8c9818908e21aa435386a50896476c89c87fd0a3e2dbc6108bcf1882032c26e86d1168211dc33f8c470cbe2b34519818d236e24a48e090f303811b46018910d00d609d436f800b0d8a1dd421b451f83d6464c8ed91390896041c34086870bfe062423886a523ba1b448df91b100f6138424e851f23be0b2c4b8c96f12e618dc4b851df96da2dec596897b09ba44328eed1bb01b2032c5c151db8896041c34086870bfe07ac8c98471031211e48e591db04f646ea8edd1b12223) (q (ReplayFast.packedGroup 6 0x1a942508029222e309434086870d4a42c42ff86a90d4e239433f84f7222241ec8b28af723ca325c26f918c95ef13748c68b7291cb47c45de85ef15ee25a447282cb16c547c66318bd309ba17bc0e8918d15ee25a44728b72a3d30f2c8e851e58d4a01ec858849d16f612c464a51d18b3a07d40c481070d4a47446178bb117d242c423284dd1855474623882ab15d60a842ce81f503121a9487682c9175e30648f490b10396305426e899e95d703540688b3a8b3b11c457591d101aa03442ce83cb23ad16768e8859d23ca08f40c4861f15d611c41d9834f06f643ac39b86c90e860adc1808a5ea3a306248f2861f23a22bac2ce84d908e2267c0e381cb03a243b416482cb23d20a845e4914316d547ae52c8a5b0c7629828f4c2a117cd43b611e82b70e821d0c36286c90e961cdc8768308a3cf0e1c1bc83b2933f029437a86f90d8a1b343a5873912f643ac1a783b3077a0df4188863b133d47968e88aeb031213648f287fd23ce2fac8f482ab168147a60e5915123d1479e0c4847103ea13642ce8aeb23a247948f591e70ffa460c0f083cb07660d3c8f8914316de0b3c8f451f1a2c247be05286f923db1b343868142a3d71ff406280d501b203440658beb188e2d045b781e1079601640bd804500e601d404c851d0465479e3fe91eb039645848f38beaa3d7430411c91e98542302a8f3c7fd03ce431407d8b93225206a41e5914307662dbc1a7803901061bac37686c50d921cd43a68277061a18d431d8976a3cb2bac35491e505420b828f2d13900ea0b1c8e88aeb0b3a062426c81f508e2041c17982c50566009c11b911723a6430406a80d123af0aac59d51d3839607445e351d195d616740c484d903ea11c408391d1176601e417982c1058a0acc1638027046e2eb488b80d51756072486051d18d520abc30f823d05560a8459a8baf05c203441648969056e25dc31d91798e8645be8bc830c95d707d45db810703ea469c15980c103c21a04345836707662bac0e881d90d4a2f4c8b78c6c95d7041c0fa91a705660bcc05986810d160d9c1d983bd03c243442ce818909b211c43528c39231a2dcc8a18bd301ee2bac83d8c6d0b064744068910f168d474611e90c1014a0b1c16486f7181e1b240278719012a06a40ca4aeb8312041c0fa91a705660bcc61c861f0b3a136423886a90d4e19fc63580d90cbe2baa8e5c2c916d5428602390a0a39300cc03351a98d4a07440ec8bcb186645be8d491288b3b041c58b446583960aac1508b3f22a23022159c68b0d0207848918367077507d6083818903d607d415982f308ca0eec1ad8c630bde309223bcc2f0bde3242159c1f503d6464c0c48471020e1aa435386a5056611dc865859d185e01ec8588c2b09ba46dc57d86350c8245bc33f911109c241dc5b6849d18520b2c01e84a3061a45ee8bd8086a3771f3c376516f8d4a2b5c51e82b1031e4396872830c95f7041c23891b7031245bc57d51b781b2032c8d5cc3122222db257dc189020e1a948588c2b09ba11c435486a723560c343a586c515f6258c5689139222219fa8d5c2c918120a84612516f8cbe18ec618911122722db416589768b3b062408381eb232607d423b90cb056611c4352916f216216748c7c2c918320a84633516f831217bc11e8471192245bc4b282b70e821d0c36286c90e961cdc875834f07660ef418583090cbe032c64a911116f525960c485ef08e21a9432186350c8246ac888913916f625944a780cb231d46ae23886a90d4e1a9433f8c9515ae28f406c918f831e43028b7c1890bde11c435486a705920b2c60a8b7b0546444433f8c9504f6134c32f8aeb0c820ac451e4aeb847a1a945688a3715d6063c36280a50e961be418886cd077a1ce41d99157869e43aa865c6a517962f7c2f790b117b511de0f5919303ea041c0c48477179617bc2ad8bda88ef041c23b8b16a1171a9406a80d917d241ec6184afb8dea1d0415b82b90476063c60480a50546034459f4477831207d42f78477164615845944aeb8dea1d04052818f05752b4e64a8561194525ce5bd8561170911de0fa81890566187c352858315aa18ec568861715a50ace0f5919303ea062423881070d4a30845e785ef188242c42b08477188a312426c81d50b06029437a86f70df21b1436486cd0e961c643c18739056625cc139834f07660ef41888a078c7618d456a4973858e1a942f78c412162311426c86a90d4e001c0058239032a12342438c0b035218d4320808115ae21dc5b7867f12e30384327c04f01290ace26c80a50dee1b243c186f50d8a1d2c860830d001618d424641f583d6464c0c48471020e1a940fa90b10ac20acc2328c2118922f3c62284df08ee158462481d50c9e029487386f9077a1b341d98739069e09da23bc05b018a035406c80d101962fac6238b4108ee2dba327c1eb0ac231242c181d523260b1c32780a5018a036406880cb188e2d045b791dd08c246c2327c2c70dee1be436486cd0e321e0c39c827704ea0d3c003800b21a20eec0ca8487016606a4251808101362dba232c07905e60b048e48465227207ac02d86a90d4e011406d82a3055601cc170816505e6432a159c1eb03ea15848c9818908e2041c159859d0c3e25a45e5864f186525a611e897b12970adc48dc737101b1f3c3a1464f8312041c23881f503d60acc2ce861f09b2) (ReplayFast.packedGroup 6 0x9cc11c82a318151d4e184874f0f921ce4371875304ee43ac13985ed16823104001865300d619ac2288c468ea70c243a987a10f262f2c6158b3f1022197432b84cb09e6439c0ea8c32902347dc61880eb0cd6139c40880c2a3ef1a94267845121ca14540ea85b318660c4e27985b086170bfc0fa82fb0d4e481c1de83e303c20eec1a7828106be194c32d865d0cd613c4279828b052e09ec18583130e9e1f24365870d23ee460e624918303b2050a8fbc2fb0cb613cc27884ed23ee45940ec9117192e2d6c60e8c9f01e208ec01a920987d60032185c27b06162f045de874f175e2cd422887c9006a1b8c035520787660a0485f430789b6135c183520583d60d6c1dd520381b64772900c0fb222d436605580b121b147fe8ff920116c206ac5b25201836206b45c551ff971a2f1c0d78b68971f2e3c0a98baea3eb47f48fa437787760ddc1db51fd85f61b248fdc0bf23f3196c3048656a3d3016c0f591e8a3ef194c32d865d099645a28fac2ff03e947c65ff81cb177d47a61ad814ea3a705ec1e580e3045547468e98bab03922eb28e5c1c717d607240e58bcf23262eca8b5d16b0df61cec052864704f1470605291310e8546e63e6874091cb23948e58b6ea36f055c03351a98d4a31148588c40a18301e417982c1058a0b1c11b90c0a34f0ef418851618d4a12748f284a322bf00c404250d1847a17bc13c4b79a1d609dc2f78c4095f7147c8754af78f921ce2576cbb317262d0452cc1550279259606880cb1659239616782cb1815236e39488158f921b8a366c6a516aa42c45a846c58b6608222cec61f185d119635284d909ba0c1e61790b1185507d608381890d4a11c40fa859d060e30bc5d891b700f642c461584dd0d8a1b341d9834f08ca2fa489180c1094200a488b8bcb0f6b074436ac0f723dd119626e84648d9b0c1c083859d185e062423881f50d8a1a948588c2b09ba2ec41e5846517d11b1635290b1185613745d891b70d161a041b391a70766078415983bd01820bcc8d48c21231a2db405291110dea30c4362865f0e960c42183c1f5031211c408386a50d161a04183875106ce469c1d990d1056602cc06082f30f6a42c4250801700520f941f891170d9a2ef45dd8bb309ba17bc4bd873d0daa1dec21b844b089e2cd40be80728d9b1a9485883bd1872318c5e9823d09ba17bc0e88275231a1ce45b986cd22221be463587d581b202923dac3070b3a319a183c2a1060d1d663ea87588d930edc1ba83ba860f479c183859d03ea062423886a505561b248588bbf18322d5411c80d1006a1ed440a88db061a0c2431a83bd04ea1cd436286df00ce055c5ff81e12335236e3a5874f0d8a1b3439a86e304e6019c1a7815707660f2c5ff481581a23274269865f061a1d2c3a786c50d9a1bd439a86e304e6019c09d80a48f6b0b1c16487fd18891b26155859d031211c408386a90d4e1a1c34085ff0d92306460a8b3d11ca13742f787b50cfe306c32f84511502185457647b5967a3054352911120ee2dac60986d08d93062423881f50b3a1b248f3810704721ed45aa847723b23244068803504ea1cd488686c508a21b7c64e806702ae2ffc0f083cb23351ed611c818908e207d42ce86c9020e1a0434385ff23ce0c1c35486a70d4a01ec3da85ef0c6a19045a888150cfe13dc27091e509420b3c0148965222e432a40ac6a911b6055c5fd912305e60b8462082c910291ed623888e500f608e408386810d0e17fc8f386a90d4a09d439a86c50dbe1ed45a8803500ce055c0aa8bfb173e078489183cb015a03041158233094212740dd85c9133f0fc426448e581a2032c13d911116591ed60c484dd0e6a1b143a586eb00f611c435288e5133e44442709077165a12745a682cf007a1ed24cfc18908e21aa4353867f16b2197c18691b9058e1ff45a048e58e6a1b1437586df00f61a9401a910d00ce1144227815711ca300c645912307e2030425048e580f61a9488884e120ee2de424e82cf0f6b128c04346c98d4a2efc5d78b35177a08e406884dd0bde09d48868451089e2f0483b8bba860f041c23881f50b3a239418382af0d021a2c1d98367069e1aa435286870f6a01ec85885ff0d924744150912305c2302406082c9094225bc0148afb222e2f2a364c1070d021a940c484710b3a23941d9834f0d1607d41b383070f6a42c4157823d21d61cdc3648743056e0b2416591d105560a840f08b6b182a2cf48a184dd01a2457c4cf47b5985e08f487587370d921d0c15b82c905423062183c189060e3114617807905e60b0416282b3076e0b1c11b8bff038e07bc06a8af6860f0ecc1a781890d4a1a1c340807b216217fc8e080c105e612846108c41005213742f7911714b209dc8b087390d9a1be43da80a5060e19228e0c6a521621a2434091f1076d23962ce81f5020e1a9447291c1177e2ecc03d91f4a38323942ce81f508e2041c0c486a523d201ec8e08c2123eb0bcc16282b30056469c250837523e702fc1dd51c18d161a048fa8367238247ca8fac6a5216201ec1ba83cb23e6030417984a118822fac1f284dd0bde03540e591d5087947ce35290b10d121a041dd91f183de158a8f4cc45185e01e417982c1058a0acc1638237234e2ffc1ba80d503960eec0f78af7a182137c64f48e58b3a47a4633810703ea47a48d382b3018202cc1de818908e2)))) (q (q (ReplayFast.packedGroup 6 0x43ac13990e9179d0c2e1bd8301243a07d42388bd106162f2c49f83b3076e42fc1a780bf03c217b432b8bc704ee197406a90ac927f0dec180847117a20c2c5e58753227201d40fa921d0d4e0ef48fe875122060f8c0f083bb01860d3c2738be101b243b41848bcf0e9e0b143e4823711171ce4139430b8ea644e403a921d0d52442418586c9850e0b82238d21d0d161a0403b91931116079c88b86c9004e0d9c162830b189d0dee180868b0d020dec90e8471127e464c44581e70d920edc1b3831f065a0a044ba8653243225ba49fc30106f624fc1d983c917a524fe180847106f6487449f831f065a1ff44ba8bcf05222f2c4b485ed0c76194c192493f86020dec90e868b0d020edc0f5893f054e0d9a49fd21d076e07bc5f181eb1756071c8978bc7050a0a3c9038bc9166e062426f915088e30dec90e868b0d0225dc18f83b3076e07ac153829106cd0dee1bd868b0d0211c45eb893f063e22d4153923093d70a9c1b1493f88e22f5c1bd868b0d0225dc1cd83a112a224fc1ba9230938f25dc1d0893e916b22d41cc83a114c122d64f5839b138d11c6153919306f61a2c340836508e20c7c4bb88b5127d11c6345868106ca0dec23889c714c222d61d08c6088e31a2c340836506f631841cd839913d50dee34586811476253418f831513fa0dec9169193054e0d94920437b876e079c45a43018d161a041bd8a3b060211c490e8a292326222c0f386c9076e0d9c1968281146e28c43299218945311c4180837b116b2f4c8978bc7243a479c1529205247622d2238c30106f611c4916488d873e26ca41ac28506c511c651d868b0d02464c1538365136611c491e89fc88e320d441b86a5144228ec35386a907be0c64196832b03ba28dc0d191430186088c514859518da139427584c518d6141c507430186f628ec345868108e222348c9924306023144915922913f948ae163897d186e464c5da8c5124861a9c1ba83e1136607749198351050e308a180d243060227f41c48a388603490c8c98a3b0d161a041809229873e48a44d9430186020b1c4be9193177230f491582c90596309c6088b77047a0a7c91082bb16922e6c3a2922302aa49163e486e300cd490e8c98a3b0d161a0435383dd06ca27f4920c9b3247b0e7c630488d97a62f441bd847117ae20dc51d82c70d4a1a9c91e80ad017a03044468bc905920b3c5e78b6505860bd400a8be5013202543578be30b62490451b830313fa088c1f052418d4e1aa4291867e911b0dec2388bd1247a20dc1638287053e2cdc068888d179603045eb8bd114762f3c17e823d05761d143a187c90f9e1ce43a690eb12f60e7c2f6923f86221974328523d86f620dc16382c1179e0b241508bc8a44b19743294471858e1ff490e8471179e2f4c8f39123240a489445a8bc724772eac0ab8b36a47307ac1b34471a43a0b1c3fe81e7242a1b24627437b858e1a2c340837b0ffa487491c923b2326222c0f3921506ce0edc1488471186e0b341458c0ca4772f4c91cc37b243a1b240f38b1086f70dec58f523798c248ae143828d18220b24628521fa3ca31e2582cc7909b2320a4bec0771609223612082c2911748743c4c1e707750dee16386a7072e25f41bd834f07420e64446888b14c21e245e782c30582009c12380bd05d22f2c1ee8351070e053c5d54789911a0b1c8c98789160b0b0c1608027017a43123c4cbb306a244fc610437b92fa0e5c163868b0d021a9c582839b06f61e2403b919306ca271c1ee8319058230e23c4c2c7179e1e2403c8a5e960b25f41cb82c7111a48ac8c98bcf0f12297e11b82c286f7487c1ba837b14bd1e2616386a50d4e1aa45e7807905860b0400a802b0482091c05680c105d20bd42508bc917962f445f28bdf059e09cc26c8b650e7a02643d084a30dfa1e2424483e917b212ec5f0867f01b2197c05283a3160948c6148836292fb25f4918923585422f4a918cbc905922f44916c2a717a525f61cb86a712fa0e841cc8a61245a48c491b81dd246948de3539233246b0a9c1f05233855e0f4c8a188e516e20b3460652318d4e0f7c0ee914316e60b34607522d8d4e48b41c48b0692fb464c1cb868b0d0248ac1cd897d24620a1c1b5921fa43e271a918d1930d161a043538365138e48b614e83dc92fb464c3458681245a0d941a2897ca45b1a2c916836f215e271a916d193245a25f2917c1dd228548b63458681245148ae345868113d60d94914c29506d5489e90983e2a44b0a9414f8bd105922f228c9c1e52325488603b86a52441488e03b86a5006200cc5bb8b9b244303ec0dc81a4a43f0dd41be897ca43b0bec90dc2ed03e9486631d818888e3079c353847116e20bec8a192178d920f8a90ac1e723261a2c34086a705fe07d417d86c907760edc1b383e322860a2c472521381ba456a5b0c15702aa2e348a18b60a4230bec907c4e7241b19ac32b51f5979e187c5ef507fa0fe2cda3a9d1f505fe1a9c0fa82fb0ea60ecc1dd81e107c51d4e3fe91f506160bfc0fa82fb0ea21a2c34086a7069e0d9c0f583b7077a0f8c3a9920b89e247de2fa865a8ea7464c3a980c50142032c06c91f723f202d427684e709e609ec6188b8317c2328c64e8c9521d6011404c83eb0b061cf425187a10f12121a8fbcb6f188e01d4408c4e701851d4e8c983090e9e1f2439c87530f2643ac61247939842) (q (ReplayFast.packedGroup 6 0x301a5ddc14103060c040ee81e92326071c5d88bad1786498c067929b1766029437c87c90ef24adc1a78bbb177e187c9598bc4977702fc05e80b701621a9485884a1177a00ac1f283f105062eec2f692b9889e10da95bd19303d22f0c94d81e7177205045d881dd175a033c0e380a50df61edc3b292b3178a1abc1d483bf176e0a345da52b58b6a1452959c0bf017a481e2fb865a828307740f49193038e481c0a08bad1786033c94d80a50df21f2439c924b817a02c4875827321d22eca0a0c1dd00c2050492592b1819e2bac5f6524ba40e07740f49193038e02fc05886a50f0e490c0ab8b8d180a03ec0d281a9255e1cf43d0924aa55f02f405890eb04e64a8e8748bea8f0f46043d0873d04e6001c00187868283481c0ee81e9038e02f405892a3028230140ab91810f421cf4875827321d231228c0c6e70e224602951d20703ba071c05e80cf018e2da491082d3171a2fac0aa80f321d6238c09e4141a40e071c05f80bd02821edc37d873b04ee17b4052865b04e3137c86b41418282481c8c981e70d161a04138836b03060c040ee81c7017e02f495192af25620c8c32b89ed180e18d4834851f8a3e09da958c9b912fa25041588beaa55f077405f80bd0d5e49bc6034141a40e079c0ee81c724462fcc067815700ce1b7c3e6870902814ab63368c06a5571a94954c9df073626aa953cbff21622fea951c70f038e055c0a0529f814a0ea437d92998f6e1d92949c1c701621a940ab813d040a03c494c5207a526060c18081dd03ce464c3538bad019e4a7c1f09291232607745d681e717720efc0f48bc32536071c05e80a521ce1bd416387cd12fa1d2c5d98311056219749038a02a53f464c0f48bc3253607745d680cf03060c040e380bf017a02c435280a50dea1f34375929f16c600c49519243171203ec0d281a9010a020c25182c7093a25f45df8bb3094e187c952cbc121da2f12951d193253e2d8c01881e917864a6c0ee8bad019e4a860e3914ea24f449c37a529fa32607a45e1929b03ba2eb406781c7014a1bd43e686df24422e24019929d82b2019a94dc6a509ae136c5df90b117794a4e0ee81e706a2488c5f980cf02ae019c36f86e10f9a1f3c37a87090dda4a4a94cc1a903494a4e0f381dd17e6055c0e3929317364a5e079813ea52b135c052529383ce07745f980cf03d231fc0e380bf01621a9407d81a50352029426b84d109b6458463c529198a20d445da528f839644a43528077034e03ec0f981c501be03c40d4823d027a1c2438787cd0f6e1c9437d873b040e029413c85b30d4a01dc0d3801b0996190c06185b105de435c653528d85da1e22945d1730e354a2644689fca263003405291310d8d4a1e37e82b5250b1e843a45283981a30dc89dc07922754a061ad90bea4ff155c624527da4fa2f9292fc24124bd49f61c78c4ca4db074c936527b84820b8a93cc2e9184149de07c91e8a4eb1da43be42d380ea0b4c16052738996119461a927185de49be3368656a4db0e940c9876724d71e8438f5269a3b60292933c6f7014948be06780c717d248bc5b65265986e0e3c628526380f2091a930c1a9035a48cc5b9525f80f20b44161524382aa490a92ec8db040949660639258a4b705545cb5259810601a492bc8150ddd495607b813ca4a7079c17683b6a4a3445c052524fa18a03ec0e2524d85d20b12925c6fd0de6029426884d709b645845ff52498fae1d6e3e8875aa48f033c0e58205027a45cc3944b618f6e1d1a0d1c0770d4a068c86280fb038a01f48c98b611712490e0ac8baca483020c91ec74924771e84379523380ea037c16c864ea46344bc5e846d98db21e52123c24705e20b12915c44f17b148a63a4800d24331e843695207a32602fc0f4865717861abc5e251fd8d021a248f3c1690ac5438605290e100d144ae8958208a22f1edc37d50ed8cde195a85fc3c9076542a622f852c901f1bf405246c997ae464c5dc437b976e0c2e8c98bd286031a94180837b0616203c58891930d9231445dc90a917e6072c87680bd017e07a463f9117187a0b1401582410942304463c84d7217d445e06a91171906195c32d865d0bda43944b484db184e17f463a511789be47f2876d1930d922ee48548bf30396314440786a5034e068c013802901f607148768c3d222e479c64191fd099613642508c78a3fb035405286f718c21f3c3a18295056e08f461351e78d021a248fc84f322df13c42b1511798a230f406a80c1222e0be46138969047a17b415b86510e8619748b7511785fa442614a8c60a1db464c5dc81cb0d4a25f416282d50126030417a8c11093a320c63c84d9217f454463090ad85562d22854c80f0d92464c5dc8c510d4a07740d381a32286009c01480fb03522ddc5cd80cb0072020c37686eb0f9e1f3437b874d0e8242a416280c105ea12841868c8318f2197c26c8c7d014a41ec0ec8c7ea15330f415b823d0476309c514cc11127f0a1c63048b5858a30f2364d1930d4e1aa436488b5127e25bc1ee83e103ba450c15082e6916b203c34586810d520dac1b2827d22120a1c1ba82e112a11b26407868b0d021aa41de8951111a0dac1b2827d22121b22446c3bd116a223451d49c78e8242a418449778cbe28da4a8c94d12ee0e6c4a84975847a252e4a590ea92df22d44fe493f938e2532407c6a900f201d4171880e88e3) (ReplayFast.packedGroup 6 0x1284617858324e60c9c61180d122d149ce35289bf149e0e844fa5175847e2fa40f18c33017a04e41598c2702822f2c35286810d120e3c8ba8b1713e945d605e823f17d202fc3788c350cae19740f18c33060e08448ba8c2307a630928bac1c7015602c40689169058e0b2c1648b6d0c9e3022378c23f17d2078c61980bd02720acc613868102822f2c35286890d5e1bc4610838f144a2c5e2c190fd185d1bc611f8be903c630cc05e81390566309c357830702822f2c0e380bf01621a9416282c100560b1c2508c2f0b06293c61283d318460344873423fa4e62c5c11f86f122ea0d3c85f8c24a2eb49cc58b823f03de30cc18381411796055c06781c722ea4952963c6fb01491bc658b81ef017e02f40fa86f10cb52e2e1f7854908451bc609c86810d1217d42b1423f82ae033c11f87290f921b8c386806702ae071c000813e847f1bc40f78157019e071c1058205035208fc384870f0f9a1edc36f874b0df61cec033802f000600c401b92c718ba16d45c552c7838e02fc05580bd01620c2418880a504ea0b1c32e863d012a195c5c34b8b815602c45b88c53259a316a11fc1c7019e055c10281a925aa1a9c11f834f076607cc37883e302824b1c5e4813f01e203cc5c58053068605e409752d58de2055c0678141017a02c495886df0dc61f343e487090e9e4b1c5e88309058e0b241608bcea58f071c930c0f7027d1bc611f834f03de055c0678141038e42fc5e98c6d01ee1bc4607911da5a64ac2378c14117a6055c06781c7017e02c49308205223a1cac05287b709a2135c26d86f122c2319a58bc1c7162e461c58b814124e6055c06781c7017a2f2c61380f724aa4b1c923870d16da06a40d587c917221d8c86c92d518424af61c783a4962f49cc95e8b16a5af446c3a252d5858e0b4c16a8c23181200d418492d180ce20543a752c782822f2c9398157019e071c05e80b1035a081495f872b071e1edc61086f105820b1c0188082a57f03dc95f52bd8282055c06781c706a22f5c07b92bd03524b2c10252bd86a2033c09c81c7015602c48af92d118fa4b540178031006a00dc5bb8c1118e6025404b9233058e12d49488c79099a439a939c157019e071c05580b1077a49cc1a783b3257a0d44963915f25a231f496a802f006200dc5bb8c73012e12d463c84cd229201ba96ac14117ae03dc0ab80cf038e4b52968d15f02822f5c07b8157019e071c96892d580d24b4e36f87cd0e1204fa968c0ab016200bc018803716ee4b3463948b5817a02c411b823d1169457e0f98139028207c422592d118fa457c639844f259d4b4622892cf8aa631d28afc14117ae03dc0ab80cf038e02fc055813f0e121f343758725259e081c2d9852b094612ec8af8b76a59f02ac05881ab035a2e6c5bb804d259b12ec04b52c782820d3c1d9835117ae03dc0ab80cf038e06a496382072597446c39452c783e605040e0834f07660d445eb80f7027207c40ab81c7017e02ac2d9813f0e121f3436f92c70896154c63a844f08a231cc63e84bb0a554b1e0ab80cf00dd4af61de9273069e0ecc0ab8141038e2f2c61380f707320e7c61288b7257a06a495fc19322361c6a95ec141179624240d58179172149ce0ab80cf0282071c11f8bcb24aa1c3c3db86fb24e60292958c03500cd490e0189242a4e70c1c61981ef184e0efc9398c22a54300c4033518782ae461a949c5ed0cb5490e0d68082a45f313492f8c1ea30f033c3c3423f82ae033c0e38786828307a40a0823f245e30ca11fd293253608fa5ddd0fd188908fe931823f177607740e3924317d6033c0ab80a50df24a843e48001230d4a865dd81dd24c62fac0ab80cf224d490e5dd81dd2326071c05886a525624a84921815717de4b245c6803101f602940d286f503521f34375808305964afa950d2b1047e2eec0e392a1000245b2958c1dd00c2033c57580c7257a2fb2950c1dd00c24b1c95892a0a58f071c96392bd229d4b265b4922117194af60c1830103ba02fc05e80cf01a6300c5b49111257a2ffa963c1c7018e453a949c23f177607740f481e7038e31fc60280cf258e029437a86f90f9a1f24392870d25260efc636828d18b94b1e93181e918922eec0ee8c0502ae02fc05e80b10d4a4b1c64f90b10942325c01483f1099e13740d28c8d1946329c0d48037089e444432b8b850cde49641658c5c847f2eec0a081dd03d2071c05f80bd016e02c4352834f047e30cc60280cf02ae31b41438c1d006a454403386df0f9a1dd49638c9f2162128464b802b07ca0fc41418c8d0bda113c21c52c7817e02f426a84d9192e329c2fec5fd0cb54b1630f8c9e847f08fc91752c3877e439a917c14125820c1c5dd81dd17d2055c91792a0a58300c40198b6d24422e42183c6a5060d08fe11f929b89be4acc86b423f847e1de43e486f903ba071c030929b014a033c57592bf851a2fb295ec61f21da301a94dcbef019e0292609c3bf062108fe11f929b051602fc05880610d4a306485884a1182a0f941f88c1308694aee9318c39050e302a94dcbbb03ba071c8a8829517dd08fe9318bbb03060c040ee81c7047e187c5f58c39050e4544605423f869e4a6c11f85ed234a4adc2fe8c15050e318a95bcc1f050e31c211fc0bf017a02dc141865b047e307a94dcbbb03ba071c05f80bd2536196c2f691a50bfa45445fd529ba2a2))) (q (ReplayFast.packedGroup 6 0x17bc3e68bdb235f1b7c972518d89be190c0f881df03d6071c05286f90df61f243db87790f3a2704587918d17e645845ff518d89be190c0e380a50df21f243bc89c1161e1bec3db879d0dea1f3437581f103d602f405891af0d5e46342c18c4505820b4c163924316fd46be05e80b1187a0b0416982c724862dda8c6c1c70b49458635785830b4941a63528c3d188a1abc2c18ace961f02fc05e80b10d4a11ec250802b07ca0fc41628c3f18422c5c8d449c189be190c0e380a50df21f2439c87790dea1f3437581f103be07ac05f80b10d4a1a1c34089c12162127425085ff09460f9458783f109ee4444834918d21ea2dec0d69160a31b30a45b68037035a021287ac5ef12f541a65f48bfb17ee2c5e2f792b8961f02c405f86a503e207ac0ef84df038e02944e084a107ca42c437c87c90ef22c3c5f48c0317f611448d74b0f841e07c40ef86a70b9e02c435280bf03d6137c0e380a50df61edc3b289c1093a128c85886f50f9a1e343758b0f0d5e0e3c1d38a35145607f42da91610bde30c2587cc7d18ea16d4228850e93832c7c35286af071e28944d6c5831649118e352846317e51bc630f8a208c8707c40ef81eb041e050405e86a5019e034406380d3178e2fcc6028c0717da2da460182d322222fac231cbff071e187c2c18a20847f118c2244217a1f609d20f8c1f1161d083e0f881ed03de2ee40f18bad041e2edc1df82a71769083e0f881ed176208fc0a08bab03de2ee40f18bad019e1a2c340836b038e02fc05e86a5041e09d42f686430cb62ed45e285ef177a42c45df84d9014a1bd437b87cd0f9e1bac3a1821717660e3c30f82ba8c8708fc5d680cf1772071c35382ff07c225bc9738bc50c864bb211fc0bd016208dc11e82c51765083e0f881ed03de2ee40a08bab1762078c5d680cf041e1a2c340836b038e02fc05e86a70e7a1cd43d087cd0dfa1d2c11f929107c20c444b7865d20d2195c5e2423f83da07c40f18bad019e05045d58bb103de2ee40e3873d0f421bf405287390f921d8c3a286f3017e02f410b8bb3047a0e3c1d382bb0c8a49bc5e24217828207b45d581e3175a033c05e80b105820b4c163924316c5083e0e380bf017a02c4352924b0e7a1cd439c87a10f9a1f2437e874b0ec602941d2838f17660b14160802b058e12841848bbf176a136426692a483e31a2c3408139047e1bc4107918d072e0dac10b8351135a03dc1cb81390282071c87a81f1162e270411c92e0a53f1a9426c84dd254d2c5e1cb814103e231b462e83d324e64b644d24217847e1bc4107918d06a204e43458681072e0dac4d680d12556085c87a8b17194d43d61a892cd13592c5e58b8c49071e26e496e89b2962f071c05f80bd01621a9416282c100560b1c25090e709b2327a10bc35101a24aac4d68141038e02f40588b17042e43d435784df253d43d687a927d25bf0b1c16052ab817e02f432d86570bda1974951d2df04ed26b60a081c7017e02f405889ad08e21cd439c87cd0f921d2c3b183a90d5e2f9432b865d25e62f440688310938302f410b838f25064a8c1e99273139606342ca88ef04262702951cc3924be303a10bc6a5042e26aa8c6c14125462f5c11f8bf30de222d409c80bd25d24aac10792e318c246349788c8325e64a4406892e6a5e702fc05e926ea5e3318445a8139038e137c97682a725214bbe30f8c3ca5db034405286f50df21f343e4874b0e720c4413a865d0c6a17b48f5518d916a071c05580bd016208441e9929101a24b9c64184df21ce0b1c1608c3d231a0b245bb864f18214b9e05f80bd0cb6195c2f6865d04ea4b7e8558310a54702f409c823f041e1bc40a082b3178e4b7c05f80bd01622fbc1e48bed01a24b9c603865b0cae17b432e83110e9e1f2439c827512f64a8a975c2c517d54b9e31981f4841f08fc09c8141017a083c9738bd705662f1a974c1e303de2fca973c20f077a4b7c58f52e58892112c03552e3916a03dc0e392e1a5b609ca96fc6f1047e04e405e82b307660d3c58b52db8e7a1e843888142a55731fc1598c04841f1bc411f81390282071c05e80b10d161a04354839706a20dac955888d041e26b496681f125b63174068878702aa2e9c96e89b9071e063462488fb058a0b040dd824105cd4b760e380bf017a4b7413b873d0f421bf4052864523f2329a96ec0bf017a17b4320865b194d4b6e1538c6ca5b302f4058838f031a312416282c105a608dc1638b8504e6031c0188083247748ec39e52cd86a24b3296ac23d071e0b1c15a52cd83c62c5e07b81c702861c3c3db873b255d26b65f181e3178d083e4468351072e04e40a0859103e2083c2c881390282071c35286810d12158c8588bdf09ae26b405291ef0df2001c445c7c9111526b635290b1028202fc05580bd01a2031c0698bd116ca2f8416985c908ba47d4297866f17c9083e1cb8139028216440f892ab038e1a94340868901ee160c10b839b031a23ec1078213115a27842c991ef0ac6034c03290b1139a117464e421781ee071c4dc859b0b2a47bc4d682170ada229c03289a68de308fc09c8141017a1a9434586810d122f2c5f482b303c60dac6138c330de22c5c8bac6a525560e641cf8a248de308fc5f481e318660c1c05e81390566309c345868106d605045e581c7017e02c435286f1186a195c32e917518420b14160802b058e) (q (ReplayFast.packedGroup 6 0x1bdc37c87cf0f921c643bc81990b06328485884a119320f941f88a39886a113c6474643828207c431c810724c62c7c0e380bf01621a943218a390c3e28a405286f90f921de45308a5d17be42c42508bdb14c70f941f8922b0869298651480bf01621a94357864114c2078c5ff90b109422fec1f283f1086e113c5fb4a61817e02c43528c9f2162128464b83e507e24632514c6a5253e137c5144a5d871e07c405f80b10d4a1a1c3548b1d164a28bc143849d0942293620785ea9473071c35286810d122fac5e7918503be078c0528c490df61edc3ce91611775190e0e38301111a0d3c3218beb230a077c45ac6d51765190e0e380ab01621a941c78a3b0d5e190c45a87430f9e1bdc052929f145313740f1918a91cf42c464f48b585720c0c51b86171471190e26c80a50dee1f3c38c87430f060aec15c800b000e0b1c16584890326128c0d4809b161918e60f880bf017a190c32b81070c720efc88446398c8607c405f80bd0cae041c35381f307c222d447392630282071c35286a9145218e45f28c4d24fa24fc4fa89fd05c6439c86f8483194a44446504639838e18e2514c1c7190618e687386390c7e2982473c1f124c6239c61e82c91451239e18180bf017a195c0f892630282239c4fe896f24fa0a048f548e7860602fc05e865703e2498c4738a030c6e313416492b691cf07c493182b1227d22d635381f303e202fc05e86430cae041c1f0926302821a9445a88e714c629344ff8a5d056231345e78c3d0d5e06440c683a1189207b45d9895182ae491a473d263077e48dc61e48b583e2498c05f80bd0c86195c08386a703e60f840a081c70d5225441df88b517ae01f40d681c105c6239a4a8d16914c627fc52e864524fa320a45ac0bf077e320c45a84d309b2137490f48b5838e4392321c1f303e2498c35386a9116a190c08383e112a20a2c170515f82ae49528a9d1d91932135465049518cba05040f89263038e454c0ab915f24b22544164929aa4b349fc5d9515f98fe07b45dc51538cba07cc0a081f124c6071c97192dd22a607b403e803103824afc165895117ae2ee48af81ad24b125461df893f12a245a44aa864517c94afe0f9814100fa07040f681f124c6071c5e78c3d176606b41df80f7257e491c1d08914a5c700d403386e30f921d3c1868c13059230f28a9c1f124c605040e380ab25ba07b49718baf18222f245b5915318160e3c95f52e3851607c2970c6f501494a6e0f8929b03da4b7660e828718d94b668888c78a537055c5d78287176d492e001806a927f0efc1c78942916b07c494d865d03e2498c0e38643020e029445a86f50f9a1d2c609893e916b029487286f50f9a1d2c6098c3d05923042321d2b303e1083e87180a483e3071c05f80bd041e07c40f581df0c86195c32e88b517d2309c6198307019e029437a87cd0e96492c6098c22a4974bcc32148b5817a190c0f881df041e02c445a924b180a033c9798c5d077e4b9c11b823d058a3122953c23d042d492e05f80bd0c86196c2f6865703e2077c0e386a524964ae4966821709ae136c95352cd81a2034c5f6866f18054ae605e80b1046e08f4975524b819e22d405f80bd0c86195c32e81c725e64ae492580a5077e438e8718310a57302fc05e865b0162135c26d92a5077e4b9c11b823d058a46a2952c5f518a9492e32181f103be18cc05f80bd0cae4a940e386d924954a969568beca49702fc05e86430cae197432d92f30bea19ac62a8c5b0b6a114428a5243871e286a45ac0bf017a190c32d85ed03e2077c0f5820f038e2fcc45a8c7f019e085c587c6a509ae136c63c90b118e9270619182c08c87190c0f881df03d6083c0e380bd0162270461a8c071906329c86b80a50dea1f343968b0f189a0b14160823704820b1c60f90d3806a093a587c14117ca071c86b80a50dee1f3c3a18719017e02ac05886a5071e08f415a82c721a6064c0cb80090002160c65090b1093a128464c84a307e2478c6478b87089e444489a8ca49383190c0f881eb041e050435289c1186631fc5f18b0f18920e3c92184d909ba462e8c58c9ea4872c3c624823d038e02fc05886a5014a1bdc37c87cf0f921d0c3bc82bb0c3e327c85884a1192e0f941f885ef231b4ae46464b0f838e02fc05e80b701621a94162802b046e09042508c1d193e00d426c8217014a17b42f786f5192e1f348d749c18c8607c40ef81eb038e1a9435384df231a0f844e09243014a1be43e48779161e492c5f48c27185e308c35792a4a5570efc527524ba4961a9c0f581df07c202f405886a5046e08e445a82c525061abc5f58c45254b0efc2c18a4ea497137c0e380a50df61edc3ce86f90f921ce437a87cd0e961a9c0f581df07c2085c139834f25561abc92592a517fe160c8ba52ab89be071c05e80b118f230f4628858305820b1c186863b0b49492e35792a5077e492c8ba52a589be1a9452792ed2497160c62c52438d4e07c40f581df07c2137c0a081c7017a02c45e58bd7178e2f445e783bf058a08dc97649c18d4e07c40f581df231a0f8426f8141038e27045e58bd7178e2f4411e83bf25d9463626f86430282071c05f80b10d4a46341808bcb24862f3c8fa80a50c3e42c425086f921962f6c1f283f10f922f643bc92b8a48705040e380bf017a02dc05882c505a600ac11b8b650062029410b86f50bda) (ReplayFast.packedGroup 6 0x1c6437a87cd0f1a1b7c05a80af09e23244228924b056a1e6c0c98a61801210d23cdc1a90d520b1c3cd809501360144260479b993a134435484c516fe020450a85950a1d18e62c181d5065e487c22ed1a90c721172197cc9d188a134403c8247058a07c411b920c8323063c0c68191065e298488180b905f61e6c63f5103978605048818c7f07760edc1a783bd12a230148918c6ca56f19741885103871e1e6c624801d00320b12530c18d031e298488184f7256e0bbc17d82f5245230f45878c51018e00c4165926901054c0e00f80c2a207298435286a9220601ec276849d09420f941f884c900fa4adc17d922908c64b8a95bd103241313b48fc511985921d4a881ca610b060cbc0c8818d02824bc463c82fb07760edc1a783bd12a22ffc8918c6694c3160c352838f2232007400c801f017202ec1628a60865f06440c7805b065e1e6c63f82fb240a31b23cdc1410d520e3c6248079048e0bd4160921f058a30cc64f82370482307401a879b1946139c95b479b81a6133410b80a50bda1bdc32d87cf09e21b1c9048c96865f016c88c879b25c6484402d91190f364b8c17d8141076e48142c186a50d524afc03d84ed093a1284061865707e20cbc88184c88f37016c88c8583031a063c35284db260613dc273921124521e6c63c53078f9e499a981c58300b6446435286a9257e01ec276849d09420f941f884c900fa4c0c17d846324514c0e3548583257e01ec35284ed093a12841f884c907ca016c0a080c301be118c63e920522054afe63c82fb257d4c0629380c2a57f481463351198b06063c0a086a9071e446496e8079048e0bd416082c5046e090490f8c91241a138c95bc657018619bc94dc0e105cd487e03c82f5058a00ac35284ed094148366488c9d185e13c406984d123c3196c89ac5ed042d44661c78583031a063c35284db08ba18e427b84e70b4a31145fb879b80f6127406380310946478231cc4db0b06050435286a903e201ec276849d09420f941f884c901ba118c06182f5188d07c66228c9d00f20bd406981f088bb136c2c186a508ba13dc27385a5188a2fac5fb807b093a033c01884a323c5169627382f52419117626d85830d4a1aa422e807b09da1274250802b07ca0fc4264807d08c62fdc17a82c488c7034c228913488bb2ffc6228c9d019e01e417a81f1858a11441208c19014a00d494d4141817a02fc0a0863901a2031c06981f117a22d945f0911121da487a0f8c63901a6031c06881f1017e02f4352846303c2078c95b91e526064c142d2845d18fe327c653838f0de111762d293030c72031c06980bf256e479423181e10d4a1e6c5108a2508ba1abc95f445d8f36071c0f8930308c6077c0f085a5017a02fc31c80d101a64adc98292fd0e361f243868bc501ee329464c86a5027e11740328a048f37118c0f080bf03e218e406880d3256e16941c78c7d18ea498c98092648b4b02f405f81f10c72034406992b7260a498c626846303c230f40f18c490d5e077c5d980f7188e310498180a1038e1a942d2845d0f3629c43e4806522314c1632b85fd18aa19bc64a5303a56e118c05f863901a2031c06991e526063274648930118b14c0e95b846303c6160c64b863901a6078c65180d118ba02fc980c0ab08ba172497fc67b0a5d4ade95b8462a5b32e148888ca2a59b2e1c8888ca4a45331fc63e8b770b064b625fbcc4916de311c2c191111889118e31c80d1019e07c45f6846322022fba231c639019e031c5b480d3180644445ff81f124c62fac9668c070c3e1a945f98463071e0fa45108bf708fe12ec50744638c72033c0638b6901a6300c8888bff03e2498c5f592cd180e187c0688bed17e6118c1c78c0503da2eb407b9229050a2f9a914c035047648a415d52cd8c72033c05f80bd259a195a97ecbc5190603dc97dc38f03314be65dc8bbf1452123297bd10118714b1635792c4a5eb1bfc05252f19786160c5df52ed994e160c86a52eb8e8a1f24974c70d24554b9e3e486caa5cb46a426c8c4ca1ab1a9486a52e38d4a31d463f90b10b0631e296ed1a90b06312295fc61f18f1435e25090d707e231ca95dc6af0b494ade0ef81e323094ace052929b8dea1f3436f806aa4ff15240b1857ea4b3128c24e523782aa04fa915c157027d18e60f882910c71487e0f89263028247ae18091f517c9123630f848c923f1a943578583123d476686b80a4a31b16448c2c42b227f1a043448562a1af1bd43e686df177700dc227806a94c312846224a5da20231b247fc1ad11fd28a61c780090016066424282ba8c7318e40f88295189d18e60f892b30c71190e8ea843a8c7307c40838b1f0c8607c493181070c7205040e386a7177628a40528a5d0df22f1c5f583e10f920e3c50189fd0ef2187c5304a2989b228a252ec1e30c7207c493186431776071c05286f50f9a1d2c86b86af189231b41438a5d1839435e0a081f124c6071c05286fb0f6e1d940ef8643074e435c5d9838f1755435e0f89263038e029437d87b70eca190c1d386f50f9a1d2c36f86a921ae30e495d8287006a0b84184806711ca05549098b92a1af071c1c783010562439a5ddc1f124c6071c6038c4d03c6329c86b80a50dea1f343a592b714bb0b24184464383e2498c08386390282071c05f80b10d4a2c7c3218be5180e49f40ef81e3178a329c07b90d7014a))))) (q (q (q (ReplayFast.packedGroup 6 0x24a41db53038df21f243bc85ef24194afe1a783baa39f01ec35291cea40b05046188c7d047a17bc1dd834f04f1460e63a83b7225e0ef41048bfa907b064434086a5135a42c434385ff08c607540a0838f240a1abc51a8a3b0c6a28f48fe883d01a6460a41ec6af14761a0435290b10d0e17fc51a8635147a1a9c354814123fa19fc13880a50dea1bec3e687b70f1a1d941d383bd107947f6270866e907b1abc51d86810d4a42c434385ff146a18d451e883d00f6050435491fd093a1284061866f25670fc4925c0df099147f635786810d4a42c434385ff146a09c405784e1249617bc8fe8c30a4970a9c63151fd947618d40a085ef08a2145495a85b317d247f41195205a40a031c06992cca40b30d411e86a5216201ec13880a50dea1bdc3e687cf0dbe1d0c15a893118be2eec16583f1170e12d424f51cf89c203b498184a0925f11444974931854e31c2497c07b0d4a165421a850f07ca128c24f44638d4a26b485881410d021a24498846324c630f417b892787760d7c2b14463832224c464189ad00f609c40ea86a508c6249c06082f305d212849718c2718a20fc42f780d1249631ca493c463032224c464189ad2636249a494c3c91849249e352807b058a00ac24f84a30942138416082c70d0242c434385ff04e2075435386a9014a1bd43e686eb0f1a4c8c99084b505a6024c33f892f0b2a249c4948513230730c42f78c94924f18dc31d91bf031a249a641c1891905118e49889ad032209c40ea8c3d08c64c6c8e7918288c74b744d6807b0d4a030425083e507e2118c95f51838e1a05041dd834f23062ecc9028c38926326b403d819104e207543528931018212841f8931d24c60bac96e8c3f186e00dc22780d125654c764d6807b0d4a24c406084a1005602e498e82e905864c9c995c0d101a64ca6987911118b54c9e16381910d021a944d690b10d0e17fc03d84a107e200a424e827103aa060c0a08689014a1bd437d87cd0f6e1b7c3b28bbb0d5e24bc888932707560d3c2b1814f02d2058c0e091ff12114c9e05286f50f9a1bac03d86a5093a128c0c68089161924be35386a9099219fc049892f031a28ec51a863514792eee64c8bbb191d4c764d6807b0d4a24c406084a107ca064496e8c4d08c64c740638bf6926326b498d8931264b498c58c531b80f6050406280d1018e034c5fb82c5003a030c2708c5b05a62e0a498c1910d021a944d690b10d0e17fc03d827103aa1a9c35480a50dea1f34375931b0d5e4c7416082c5058e00ac250849f09c2128c498818d147628d431a8a3d0cfe0b4c99093238062021a498c4a3058e029437a87cd0dd61a0434385ff0d4e1aa4044932105a6024c33f892f926224bc31a892aa6432e0c5b68b7b08a24c7e2f791c4a63b1abc0c8827103aa029437c87c90ef21bd43e686eb0d021a944d690b10d0e17fc03d92dd184217bc51a818d241a311c5fb84e100624964042531b80f605043528c4d05820b14163802b0482127c60f84a3210600d40438b868f37033c068879b17fd4c661e98c66a62f328434386810bfe11dc51a4a2b8b6a28aa8d7c079048e0b14617801d005608dc1208c19014a00d437a82170f9a17b48d78476a62b20543a2530180f613b435284a1003e4c0432b419183222ca2855c311215643aa989c4cd07d64c462288436a61343ac39a910d23bf1f342f6874b256e194a22ec3c918d90cbe16391de83231a940ea8583065e02cc06082ef05f20bec17a845d032230f49718c7918a2127425684a101a20f9498492a78bda482633586508323117427b832f05ea0be417780c10166160c0ea81910d4a4a9c858849d222212b425083e5257e4c3c33586510bda4c24615920918a94c2626d91cf26114c3e06880c716e14c263bc8739086e113c4bd8c28a57f160c0ea8bf7235230fc063803109b64afa953c2f505f20bbc0608c4518b230bc068866b241308f432885ed04ea085c39c859b0f9228f43a28763056a0c0c1d3445d865e0be417780c10166160c0ea86a508ba2c94858849d0942128c1f283f1241217b4328865d254e316c64a8c8b01a2136c8ec52bf889e4aca953c1d501a6134423180a5190a1bd422987cd25371e34288520983aa482462d8c951916034426d924b889e4712904c1d501a6134423192a71855117619782f50172160c0ea845c8cdf1a94337432f865e47e287cc14107760d3c2fb8c2f056608f487c8bfea2070c741e48750865f0cbc2c186810d1213c427692bf0ac51e6e8978c58865f483c197466f80f6128400f93008c7301e4162801d25350cbe904832f0cde160c0ea819125e2327407b80d309a2029437a86f70df21f343e787c90dbe1e3438c87430ef21ce40c986390cb617b49848c910bfa30bc1a8823d04f118e664e80d3016a02bc2788c9108a2492c3cd82b4865f160c0ea86a5065e18e403d84ed003e1282337c58303220504354805b2206139c32b866f25364c046228c59261e030c03a8b7f05c60b2c401530f98b231141cb86a70d5203ac0708bff07c24c365bf82e326170b2c49f53018d4a01ec980849ca5371aa403c82c1058a030c120929aa207016c0c886392412160c0ea8c9d01a6134405286f90f921de439c91030cb617b49848c910bfa25ec617530989a24836228843aa207160c64e80d303aa134405286f90f921de437b87cf0e86) (q (ReplayFast.packedGroup 6 0x487c16282c305d20b1c99990d518aa3214269803723ca45ec99653338d4a42c426e84cf191e4b345dd803724ae021a8a6c07b0d4a13ac25083f1028216c424e847b072e060c35391a9187e1374267844f189a311c888930120f614745b781c105de2fac1f081ad186e0efc4854c298d4a13ac03d84a107e20f9400f802b21624534123921f058a0ba405286f50df21f343e486df0ef22eec6148c15185530a621a843d089e17bc614514d8d4a13ac03d84a107ca11ec8d491d522994c860c891ab2642154c8a9532183a6064405286f90f921de49909263188a4cac998c55318814cae93183eb229a1394623932988a210d28a6c1410d4a16c421a845122994c86990819123ee4ca49958190a65f154c6154c1580f21be43e487390dea1f343a586df0282315499682c70586009c11b824104e630541a7835125622ef40a8814ea65b1a94184830d077e197c5fd907b19294cae2a98b22a653074c05286f90f921ce43bc842b264e30bc23b8275001610f2993c0a50df21f243bc81410d4a0fac2318b6b018216c421a8451183316fc6184b6b80f21bd43e6872d05820b1416382370482434c604446387d6029437c87c90ef211fa0c5c079014a0644174925f05a60b0416282c7046e062c2a98c910dee1f3c36386f50f9a1bac60a8b7b006a118a0c5c0a50dee1f3c36386f50f9a1bac5b5803514ba30bc5b683eb03152dae37b87cf0d8e1bd43e686eb18322dac1f580310317062c04151f783a6029437c87c90ef2311461091b3188215848fb5321832246ac1cb86a50d161a046268ca100f2091c61a932122a613342418561194a0dac5e2907b111a03dc1a88c07136606344a85321989a01e41238c3503a6029437c87c90ef24b8c64c856118a62f12971c1410d4a0fac21a8451194a139496cc5bf0b6148a637c87c90e721bd43e686df189a01e41238c35028248bc174823925620b141398151003a009c1a78351029e2f128d5c4f32356486e17c9206a35746ac2a99204a41b0d443c35205a3fa324462084cd0b4a32528fec4d5099e31142d28c9ca35713cc0e980a50df21f243bc8739235647f4620919505ea4a4a8fec4f303a615848e28c2123ef314c5d951c585ea47da8cacc2b188201e417a9194a3571a940a084f30b6207c41f5843d086a17b4228865b05ea45362df8c4683e331142d281f0991b13cc9384c5381ee2c5e1a891ee907b329c41e84dd047a29762f78216947329740e9838f1471297606380d325b128e66538a390d4a42c464b84dd00f6029437a87cd0dd6297462e91c5147a328c88884e1125e2e1251ec6a70d5213dc32f867f147a190451b4a5d8d4a42c451c8ca7192e137405286f90f921de41488ca7192e13748a68c3294731a948588c97089e11446469077194528ae2ff89ad8bde28c2169c2e905a520f66198a5d020d11760a082ed08ba0eda2bdc2bb000e064a0c8c191165114863e48779236511fe2f7843c88c74c8c041847f0317062c0064191832205044d68463107a14842bd80cf018e034c91482f72606041a2bdc463032226b441e8521190601ec13881d50d4a029437a86f90dfa1f343e487a10dd61e343bc87b90af6041c62892e30c9631f458b9228925f0b2c51c464b925e197c8c1864a8af7064413881d508c626b441e85211906029437c87c90ef21bd43e6878d02820bac8e7857b18a605048e786a521621a9c9908a3b1456460e03d86a508a2483431a91aa8af7050417591cf03aa06342bd8c5398fa4404635457b85d6029437a87cd0e4a1a9485881412306029437a87cd0e4a1e3437c87c90ef20bac629807b0d4a114451a857b23571444251843507ca127a2bdc635150e2c1c2bd8ab898a705048e78595264231f41db9303077a0822290c1d5071e1484175932b0a420bac1578271014a46ac37c86af0f921de4902921b22221aa4171894f05160a544728c4e8a43017403d81410a42031406880d3018613841488c5a8a43017415786a5216201ec13881410d52029437c86fb0f921edc3bc8765052246ac35783a7240a486c888907709c247f4171849d018628f44a785210606314c504844f18a9486e14a8c6aa40b28ec35290b104e21a9c35484f70cfe28f431a865f241a31528d5c29518e12c5e16584e1147349649914a3588a2471241ec463135a064441e8a351472034406380d324520bb49944a39832226b4231883d146a01ec35280c109420fc41f2827103aa029437c87c90ef2486c0c88c8325c6309c58b8c72946b01ec35280c109420fc41f2868121621a1c2ff82af04e207541cb838f05fa28e405280c701a6479496686af146a17bc8d54a398d021a1c2ff8a390d5e28d451d8635063628f251cc6f90f921de41388a39193120f64d68141107a481406780d1018e034c91493292607473c8978c02a40b118c0c8883d0d4a26b48589205260609c40ea8c83014a1be43e4873921ea07d4613530383ea31d2902c19104e20754231883d1906029437c87c90e721de437a87cd0f1a1a0435289ad21621a1c2ff81410d4e473c9029321260628d451d8635264e28ae63a912f17f6173c515532788a217bc95a8c27225e2fa2981c1d5014a0634981931aa6431a948588141125e4c7663a83b70792318a902d20519294c0e37a87cd0e4a0504981918398ea460c89785b517f54c6e0a08929984e) (ReplayFast.packedGroup 6 0x465c8dfc4dd237e420621d90810a29125e26e842b0d4a1bd437c87cd0f921e343bc850f086a10ec25183e5092e11da98ec45108fa10ac0c592711906137434086870bfe1a940c881410b6216cc1f584350eea1de43e687c90f1a1be428a850f090224a48cbc18f014924a632e8a3b0c7628ca0c5c47d032213bc279818b18ea07d40a080c108fa0644277931d031711f40c884f309ca062c63e81f50282030423e819109ca062c63e83b7079231aa0c5c47d032213cc494818b020e2c7a0c5c19109e6139435386a9125219fc23e8c830316114427584ef0996060c34386810bfe465c30f9327014a063c5198a3b0c7628da8cbcc5908ee465a494c29112514ca605293278df21f243bc931b88a24bde1f58434925311f40c8818b09d603040a092f7125231e41db83c918cd24a60c884f30d0213bc34385ff08fa320c06081410c3e28c42f78928a5ef11f40c884f31906062c27584cb018205040c780a50df21f243bc8739263608f42f7931304f24afc63c418b832213cc23e818b25ee498c0838c3ca5ef064427984e50d4e1aa40c5867f08a211f464184eb09de132c06080b503061a1c34085ff141e0b041638a15031e28cc8e3c5ef147a308a519d1bf146528569938c590cbe4392507c061186e30842f791c6831711f40c5926325ee30f20c5c47d032213cc64184eb09de139426580c1016a050434386810bfe4ca45078a0d03160b4c61e8c21225e46cc8e591d4831711f45bb818b225e07245b44a0d8d5201f425384c51419283e622847718f20b048df83b7064e28ca506ca0f142a1904506532988fa132c0608141031e06349948a2b03160b4c61e83b7079230e20c5c47d032213cc64184eb0996062c5b7532988fa06442798c8309d6132c0c58c44945700c41f584a7010a1bbc3e48779265111f60c881410d4a1a2c340839708fa031406780d1018e034c9a3933d071e4d3403a8a2b26a24d3c8f2935320f62ffc5fd8be90ac249c41b58bad180e4d5e1a893558c3e26ca9a9d351072e16443458681193a2b4c99f8c3106d60d4493889b30c3e32929a8c4e509de3252515c19108fa033c06380d3269a01d40689347267a0e3c06281410d4a28ac2d8934f269644442e18c02a69f017417580c2945706442758a2aa69b1a945c1907b16d14d2e21586a50d0e1a0493885ff269241ec5ff8c0717d2187c4d65349993a329430f88fea68f1a945f6907b18b54cf635292cd20f62fac1698b68a59b2e0c1698c46964b31341698b86945711f406980c701a2064427284f322f6327462d8b8305a6311c1c7861f052223fa41bc7190e861e0c41b48ff88561a1c3408a2b186111f623e88ff164930a6269921b21a92c9635290b1164523fe592819108fa13ac614838f09ba133c47f921b210701ec35284eb09420fc41f28029003e05042d885bf028230c4645823d006e113c03586df0f9a1b0c39a800d21d603d407b834f174a2f040a7816118d523fe03d86a5032213ac25083f1028216c424e8183191e420c9668ca5089e41ec28e8c07038223fa592c6a50322050423e84eb0b6216cc03d84a107e20f9424e84a3216230a40e980a50dea1be43e687c90dd61e343bc8b25190a00dc99e932f249631549a291e50596021a9a2c4530a1d492e03d86a509420fc400f849d0d520bac8e7924b01854cf623e807b0d4a064427584a107e242c40a085b107ca074c05286f90f921de4592933798a6155c5de4b25a65210d422785bf191511f60c88b25212611f49a045fd85f217f223ec19118522c9484986a50282132c2d8838f09b2133423e8483141e4cf499d82f9266d4cf626583970d161a049a2927122a64cf461a856106a20dac4d953458aa60e5c35286a7192a315483d8bfb07c24d0e1df89fca66f195c32d85230bea3252849c6a50282132c2d884d5099e4cda592cc2903a6064405286f70f9e1c643a18783164a424c41b93418aa63242849cb250322463c99d921b265e424c6298c910ac22efa8f0c2eb24dd424e35281910282463c2d885b31852074c05286f90f921ce437b87cf0e861bd43e6878d071e0e5c2c886a7265e08f415d848118a64cf48f091350ca21974849933f20f6148c1f08a1513e60e7c875533f95a62f028f0c2ef23c14cf664c85611789314e0e98c52a3c3463c8f0933b8aa632628c7c4ef09e63262592cc2903a6029437b87cf0f061d0c38c918f106e2c9299cc451266f16fc64e5333800a01aa41bc38f03a628a430f8489057620dc15c84a3000e08ec1638193035202045868b15009e02728c7c191231e4ccc650933589e6486a999cc2903a6029437c87c90ef21bdc3e787430e3206440a086a514524cd406082f90b6210d42289320a31f4ccc61481d3014a1bdc3e78743071e4cdc6178c59047a463c15a53379852074c05286f90f921de437b87cf0e861c6437a87cd0e960abc1cb819102821a94514932922f64cb42d882fd087a17b4328865d0cd6316c2e18c1318054cd661481d3014a1be43e487790dee1f3c3a18719032228a4994932ca66706449998c8d19414cce61481d3014a1be43e487790dee1f3c3a18719032205043528a29265245ec99685b105de4c82996c1410d4a45ec2d8843d0bda196c990c5bf194945ee27284f3194930a60e981910d4a4c8423d807b216213ac24e84a1094600ac1f88c29229a))) (q (ReplayFast.packedGroup 6 0x1bdc3e787830e861bd43e686df09e613bc275818708b2324451e8a61a666121a22cc1d3014a1be43e487790dee1f3c38c818708b20e3c530819888b3074c052931f245110e60c386a50872471c8d7845918fe309c63a81d500be42c463c92711906029437a86f70f9a1f3c36f878326c60f940059333089629c28d7c6a509a213348c5445983a6471c21c818702821a9493880a50df61edc3ce936900be11646198c350d5e289443b85a1071e16d46108be905d203a406144598d4a42c40e980a50dee1f3c3c1818708b2485c921838f144a46bc0e981870dee1f3c38c855b25f9490e37d87b70f3a1bdc3e7878303a6061c9af9228a42f112c02f81d307ca002c538d1350891116635290b10dee1f3c3c187190dea1f3436f81d3030e490c22c838f144a065c0cc81a9000201a40a88a71235f12349b04a7182821df490b8c7088b31a94858805f0df61edc3ce86f70f9e1e0c0e98187028248a496a86af0b4229c422c82e9235e0ca4243850715ad11668d4848708b2129461f521781d2485a9b4c6a50d0e1a0464b8c990bfe1abc5678a2515aa21d431a838f15ae31049b3c2e906514d9605286f50f9a1b7c0358003042d0ca603c82c10652030a8e3d1c7163d4d8e2468487187a129c1698b76a6c31abc64f535f89ee1a9435492d50d5e16842818487152646a416984c4a5ab327c624848705a6129c5c251c78872061c8e384cb03a6029495189c10df61edc3ce92d503a6132c62992bb269b156c5e152a38dee1f3c3a1871903a643549148a2925454b560e984cb254b30cc95d8c34a5471bdc3e787830e32074c26580af016a061c86a9229090e0e3c25184a5094e065c6478b870352014404b52438dea1f3436f9332a42f0f4c11549c1818202d40c386a50d0e1a0464b8c990bfe1abc5128ad5159e0e3c31a8c4113822b5a8e3c1d30996030405a84ed09e2324461580a50dea1bdc3e687cf0dd61c643a18783147a121c0028a291917310416982c116f60b1c0434a3d815e02d425184a5094e32145bd82d300a2310496a80988873133c228843924e2322c63f81d51479322e21c927108a2133c0e98a3d814a1be43e487790c85238661082d316d91df627b86a70b9e061c3528ca7180e48a42da92428c8710ac21a843b07ca0fac9ac8477194110e622884cf087231fc61381d50efa320c2f786428efb030426784ed18f219b68ea93130a1f17b4336865288fb2ddc1698c3c8873133c21584f703a610e427a80a50df21f243bc86f70f9e1c6437a87cd0f1a1b7c0e980af016a1144267818702821a9421a843b07ca0014004849f00d206640ca84a302a20e3c0d4850f245216cc0fc85ef045a2fa221cc4ed03a6114426780a503231bdc37c87cf0f921c643bc84350317074c0c3800907d606641c781f0830f05040c8847d030e031406780d1018e034c28e9347269a0bb489783b700ea300c1e484e52639061e21c81870d4a06440a0818b0b6216fc2a98c948cdf320c17d8141076e1a94353907b242d10e60c5866f24361df408384388efb11f40c581910282061c337921b1906134c1758439077644bc1a7835f26b6154c36a8bbc8cdf06440a0866f087207d43aac68b0d020bb41db83bb0792155c1b3466f831649c40c38439092f050417d83b70776195c32d83bd069e19742f685f5254a4a8c6154439830e064423e92ce830f06443528141031616c423e8187092e10e490d8107238d10e624b8187031611f40c884391906137460c87790f921be405281c903ea14763528a3c8873125c35281910282062c2d8847d0efa135421c844f2672471c03d84a105f60fc432b866f191510e60c58187092e1df426a81910d4a05042d8847d03061aa421c80b305f60bd463e8c5118f230f4888907b093a2ddc17181c117e614740d682cb11c110e60a086570cb619742f6866b18fa316c9af83b708720ef43aa477d892e061c0c886a50282062c2d8847d238e0bec1db86570cb60ef432e85ed0cd64d7c62d843d0eab1df418887690ea94d7e1f283eb26b232728e3c5bf18f946fe05286f50df21f343e486df0ef2465e9998434947b31f483d8bf2892f061c35281910282062c2d885b308fa133c2288497232e320c0838c510cbe14543c887950f921da43bc86ff087602940c78a3ca32f0be48cb449788a2133c0c386a5032205040c585b10b6611f49ae8c83237e063c0529327092d46fe340842b0d0e17fc8e391bea6bb1144267919705f60bd461e8c27047a4d7421a83e507d64d6463c535d8eea1dec3e687a10f1a1cf428a82750cba17b432841878522061a9adc183039247445f9934b86be0eea8cbc4cf0cae196c32e90818bda42020c3c18b08fa06440a09271190613748cb8c190ef21f2437c80a50392061c47f8bff17e64c0e176930291ff1a9483d912f18f9061e23e818b24e2320c26e9197032230643bc87c90df202940c3818f03921dd43e686eb03061a9423d934b267a01f40188085090223fc482907b0381306626e842b0d4a05042d88c1907ca0fac9ac8477267210ea9acc6a526a701ec250531d8ea2030a60cc4dd0d4a05042d8843d0bde30628cbc47d031649c464184dd0d4a06440a085b10b66114498e8497232e17bc613912f014a07245f451978316064435281410b6216cc23e842b24e2320c228931d092e137434086870bfe) (q (ReplayFast.packedGroup 6 0x29437b87cf0f06478461e8c8311ce492c63c51e18df21f243bc86f70f9e1e0c38c800524c6061c0a08a39249610d4560800925f528e60c38ca7189228e44738c9ea3b3478400250d78826001493181870d4a440c05286f70f9e1e0c3be8c3d1906239c63c807b21ad1df6209800505d6498c02e818703060504352877d01d2030c41888770d5e49f23bec6fb0f6e1e742c8800524c6061c352877d0d5e28942d0838f0b6a2faa881c00505d649bc209c00505d605042098397225e0eec880935b069e0d7c87450ed977a457c5fd50e9814a1be43e4870d176e49540ab8bee98c713c463148e787d6123241ec83d18911d4627985628827104c3a881d30eaa13bc63a4751963e00149318751014a1bec3db879d0826061c35292a32576239c1c78a21144a187c3208a1f0bf6325c2758c9091cf31242778c408827001420981d311cd104e3a88187014a104c37b87cf0f0643a463f8c8309d631e41f59362a1d3001405286f70f9e1c6437a87cd0dbe104c228818715860e3c647c199000201aa561d263189213ac560c6f90f921de4931932b1889104e3a880050826239e1468c608827029437b87cf0e321bd43e686df09ee10ac2c884f508a202d40c386a510ce0e3c51291d9140a065c0cc86af191e06a4078800101ea0fc40348ba9093e054402a84130261219e37d87b70f3a061c95d92288ea313cc27887550ea22c8a3aac1d303aa31fa3a8c0a50ea213b4228819118c11d46146800488bb1be43e487790dee1f3c38c93132622062c63c400582821a2c340800505da0edc1dd83c906ce1174265875124e20bb40c4827109ba136456991cf22a6158464f4751899e1d548d7445d800a0bb40a083b707921d440c386a511ce11744338c3101da473c21c80c3185e062403c886f0c3e3082433c005030e239c22e8ac103120bb40a083b707921d44352886718c631ac85880ed18ce030c03c886f0c3e30e2560c2ed02820edc1e4886b887231aa433c45d11ce00141768141076e0f243a881870d4a1a1c340842b24e206242ff85ef18d621ac07680c288bb239c00282ed02820edc89781870d4a1a9c27b87550b9e11745f48c330b6a2b1456088672206195c56186370311117689790e905da05041db839708ba320c196865691cf001489788e721da072487484e5180543b6473800505da05041db83c921da318c2718c6aa42f000c03348e7800a44bc90b88e7039243a42a98bfa91cf485c00288e703120bb40a083b7079230941768141076e0f2422e855318c5117693c84f702820bb41dd834f225e1a9c2e7924308b949e60a082ed076e0f248978beea487061c35285b5158a2b04320851ea42f00140a082ed076e0f2489790ed03922fba876c8e7000a06241768141076e0f246128141000a0bb41dd834f0bde147a473c141000a0bb41db83c909ce239c635451f8a3e0292473c005225e13cc87484f105da05041db83c911ce318a874c1d503923012473c00505da05041db83c9184a13cc00282ed02820edc1e48c6d000a11440a082ed07760d3c05286f50df21f343e4878d0ef21ce44739311001609e2473c633225e0bb42f68653255a197495a4005800a2c7a43ac6a500f24bbc437443985de43b2002c005030e050421c84cb10ea49c44738a498aa628f635284cb028216c42df8c9491cf1a9426581410b621374990487589961a9443a8271194e137426c88e726d121d626592708873074c002843910ea49c405286f90f921de451e8c19265e10e4002887503a6050493880a50df21f243bc8a3d18321a942d8859118a616fc99f4a3d8d4a050499085b090eb061c35286870d0202d406084e509de13cc275917b26a230c464e85ff0bde2b2c50f8acf0c3e0e6c31b91f714922b34396c327058110e6002818702821a9421c92710e5a30cc6188c350d5e03b4512887510ee030c1c792788e5b074c002843924e2029437d87b70f3a061c352872d085642c451e90e9071e28849628a24a1d3017c0a090e914e3328c62480ed14e143a60e981872575247e0d6891e947b074c05286f70f9e1e0c3a18719030e1a94652922921aa03b41c7823d1452121c4188197056a128c04081a9058e026c5c3472d830e050435286870d0217fc9b48b2b0bde21a45658a1f159e0e3c357863718924d9c566443983a600140c386a5016a030421c80a50dea1f343968a3d1382138c6518ca50d5e28941c78c47259a497c16282c10062306c11b82c7049928f60e980a50df61edc3ce81870d0e1a0421585ff254a074c05286f90f921ce406080b5030e1a9459585ef143e2b3c1c783a10d5e31248748278887303040e9800509da139c2788c9d192a0fac05286f90f921de4287843c800b28f40028c270872061c0a086a5242e16c493885b319064b3c35286870d0210ac22884590bde17fc3ba8acf15961f3431b878d0a29485e0c384ef09e613ac63a8c8318f217bc1f5931326c6471e3bb8c8b8f9e1e0a002c005147b132c26784d3099a49c486a4005887200142a98a3c94e301e417480c2947b49c40e980a50df21f243bc8459266e30aa321c07b093911662288642800b074c21c84ef09d6029437c87c90ef20014615931b185d00160e980a50dee1f3c3c187430dea1f3437584eb09de030405a818708b211448c78c91147a122c243861f000a322a22cc1d3014a) (ReplayFast.packedGroup 6 0xd3c8758c408c0f30ac4bd9194864b001458d418589ee00140c386a50d0e1a0435386a90856181c33f8185020e0c942ff8c8f142a308c2f7887192c22b2a0c2c4f7000a1a9c35486070cfe0614228818702821a9486b9263124e21c40e98755190616c432f8c8f0b664202438c60721ae498c0c3800509ee1a9c354867f124e061422886a5014a1bd437b87cd0f9e1e343c190e9190630f432f88e710e2144492c8c78a1d3181c86b9263014a1bdc3e787190dea1f343c686df030e001427b86a70d5219fc493818508a20504874838f149143a63528c4d0cbe2b5c28a86af0b6616c462450d789ee001435386a90c0e19fc0c2842b030e1a1c34085ff08b202940e98c83191e314222cc6f90f921de422c4c8f8cbe2852595c42b0d021a1c2ff86a518a2308c62f8c5d164f1abc2f78ace8c0f061422881870d4a2c9c17d86570cb6181c3008a6e964f061490d81410d4a104c0e987550b6216cc9ae441388a246fa197c0a50df21f2439c86f70f9e1c6437a87cd0e961b7c0c38c21187a4d9403585ed0002000c328819904e619741cc8310830b13dc00281870d4a1a9c354832f24c60614083867f124e104c0e98755190630f4275865f158731e430f8ad08827061c002832f24c6061408384f70d4e1aa433f892708a21a9405286f50dee1be43e687cf0f921b7c38c8779082629241c78c830cbe2b5c5688641087529260c38c8e924f1a949328c5f1442289427ac6371445104e27b86a70d5219fc3528c3d186e313432f8ad715a21abc3208c49262613ac6224185865e03040a084f3030a1d549a5915c830b13cc19780c1085605043408689124e0612197c451085613dc00281870d0e1a0435386a9065e19fc2ff84f503a6320c50a865f0826314250ac6a515ae2b443208acc8827308c20985ef221913d6002832f03ea001419784f5055e029421586810d0e17fc27b86a70d5219fc2288a49142a30cc6138c3509d60e3c9938477146529261578187142a309c4358c34942b029437b87cf0e321bd43e686df030e060c9b2806b0bde0004641927d0331283e628886b18bd13d63548005018202d40c184f708a20cbc50782c1058a090417382c7005610ac05286f50df21f343e486df0f1a1de45248ac309ea28549718ca09587114421586a5093e128c25a85110cbe2eea507c42b0d021a1c2ff86a70d5219fc5078c4c9493308c9418c5f04722972197c0c108a200140a084f3065e07543aa8c3318ba0edc1dd83bd069e23fc9848c4891ff030405a82c5058221be11b82c7228d0cbe1978141018206141dd834f09da029437c87c90e724ca48758c2e865f0614002832e8eeb17b4912445d8dbe1f343ba8434865f030405a845102820edc1de832f05820b1c05286f90f921ce48738413828203041dd834f016a468c611432f986e3084052936523be1bd20c8c6191409061627680af018202d42288005014a1bd422e87cd0bda1e34329865d0a2206442518c7918a2129c25290e516ee0cbc6394005830e050435282ff000a017493182eb030a132c20988ff260a292464184d90ffe03b406188770c8a21ba524c271030e292437848ff8826132c175842b09aa1ffc8e7843922a51ffe9258c9c8827132c26784d3099a43542fe924b1921061600282eb0282061420981d326b644bc47f87548827061400282eb24c6017417f8187030605043528413158644bc1db83bb077a0d3c1af8b2b260a062486b80a50df21f243868b2701da473c061807510de070430f87ff17fe06b45bf50d78282311c5f58bb301da055c07b80c3248e01d40d68b6e9657029437c87c90e1a2c9c27190ec964f300c8af8bc09587104c0c2800505d6498c02e82ff030e050456093051656440c5618b26965731f464180ed239e47640614ac38d4a2b0a593c6a5189a30f462386af01da21dc0614ac1a6a21b543a8883d145621ac3784a2b98fa138c63a486b8d4a0e3c3578a24907b1b5465284e319311d4662384e318811b5627384f11929104e0c2800505d6050420983bb22020d3c3a8886b03121b545604751882600140a082eb07760d7c0c29263030e1d440c4918d107a13942758c4714563272433c86701492b06209800502820bac1dd835f030a498c0c38bc11766473c5df8a2b814a239c433cc8b0ded1d4621586810d121d42209c185000a0bac931818702821a94209926f014a1bdc37c87cf0f921e0c3bc8a2b10ce478451c85b124962b0499c83eb11ce4cb2433c00505d60614209926f014a01740c381410d4a219c561c38f144a20c435780c301da3292209c185082602945618c7d09ca31fa561c6f70f9e1e0c0c2877d000a498c0c38ac314721394275917b11ce32723bec4f309ce328a209c185000a0bac93181870282104c05286f70f9e1e0c3be8a2b987a31f464191cf11ce31e23bec0a5030e1a94433838f144a1abc595441389ce2c9a0c2c00505d601740c381410d4a104c3be81d303a24d6c89780e90eaa2ee4061856100ea01ec4188c7516ee31e40c28a2a8efb1df4002814105d60eec1af834f220244bc874477d8826001486b877d2436440c914d2cf18fd476643a8c78a207498c0c381410d4a1bc499d924b26620e3c5108b1f8c3e4d02378c6a5192e312465390b1071e1bc464f477d814a440c3be8b1ea1af104c0029263030e050422890d723b2)))) (q (q (ReplayFast.packedGroup 6 0x14b20c8c32f030a07c40c580a50df61edc3ce8187032230d4997860683230cbc0c281f10316029437a87cd0e960c9400281870d4a249c5028079032221c405c80ad018217b45038a2314922b5431a8ad721ca1864163844900560b0a524c6a50c8218ec5908a2094471bec3db879d0dea1f343a581410d4a1a2c3408c15192e1abc56a85a10c6a16cc1888c13077a45d45fd836b06c6059c1194a0795f63262502c32f03160c940c28005030e050435286a705fa31348d48c41158211ec02f91f70de21abc43b80c301d60f849558bea924f1a9435386a9188e19fc65288710bda281c50a487180f2029437a87cd0e96147c10b834f046e45d41618469858e0c220c8c07903220c92197c18503e2062c05286f90f921ce437b87cf0e861c6437a87cd0dbe0c94002818708560cbc2348871071e309c87a8c8290e31a0434385ff030e1a945108a25106206640cb8a1f000e03d40d48641056a2ea45dd82c7059601545c386d581c20252234c68103161a1c21585ff030a07c419281870d4a11a46138c3d190601e42f78acb042e2b3c11b86370b4b0b0c16390e488d3061c0c2818b03e2029437d87b70f3a1be43e4877908d230d461085a51832181e95d8c328b4b03045b54469830e00140c2818b065e1a04343842b0bfe07c405286f90f921ce437a87cd0e960c940a085a50c0e01e431c80ad08d219748728311058e45d4161834f046e09ca234c6810d0e10ac2ff81870d4a11a42f78871142911a60c38005030a0cbc21580a50dee1f3c3c186f50f9a1b7c3528bbb20ee32841f584691409181e21586a5189a2de42f78a1f07422b3a2d2c187000a06140c5832f0d021a1c21585ff03e2029437b87cf0f060c9405a80c109ca13842d28191858a064416045a5989a28e42f79068865f1a04343842b0bfe1a9435386a9186219fc65285ef10e22b320c5c18503e2062c36a832f0b4a181c613823d226a4822303c0a50dee1f3c3a18719030a1b5419281870d4a0e3c51288310332065c00381a9056a0b1c16582c91446029437c87c90e721bd43e6874b21d644d41cf923e8b4b06140f8832f014a1be43e487390dea1f343a5818b0daa0c940c38c3118fa08f48759135069e19448ba92b6865f181c0c281f103161b5419280a50df21f2439c892723523084197844b0cd6029437b87cf0f06061436a81870cae194405691350a5a002c88541f183a6072428e87548317062c0f88325030e1a9405286f70f9e1c643a185a5184e0e3c4188199032e001c0d482b5058e0b2c1648a2396da25c460445a58df21f2439c84e7254e25ea0f8c005064a06140c386a50d161a043538c3118fa08f40e9838f14c20b2460d82a106c60f748ba89f483170c940c386a50c0e139c2d28c3d03a6029419786f70896113c3e78c3f0e321e0c33590770316195c0f880ad140b121c4b0c4a30a59181e19281851862311c63e807905ea0b1416081d3032308dc1638a60830b00140c386a50d161a040c284cb099e134c26691af21aa30a424b81912162158463c8c2f12c246aa0c8c60709a6133c26690d5235e132c0c386a518ea324403d84a1243e45341f8838f190a114c0c8460789a6133c26690d5235e132c0c386a50d161a0432b82f52352181c858856118f230bc4b0c36b177e19361c783511355181e26684cf09a64354265865705ea46a432881870d4a31d41c78a2309fe183450245fd8d4a467a0c2c0050bfa07d427b80050d4e1aa42fe867f030a061c35286070c9a498c56189610cbe287451186f1071e4cc24b0c5fd0c9a498c0c3818509ee001435386a90cfe181c56181d3014a1bdc3e787830e861c6437a87cd0dbe060c3528a488c9b181c27b80050d4e1aa42fe867f030a061c3268a5f03a607444b0875494bf17f430384f7000a1a9c354867f030a061c58a8c83184e2b0c32f8c8f00f217b48728217058e297a58ac5fd014a1bd43e6874b0c0e13dc00286a70d5219fc0c386a5162a197c56b8a2316430e6c1884b158bfa061c0c284f7000a1a9c354867f0c0e193461a8afb8ab6314c5e24ac38d4a320c63a8c3d0cbe42c45614a61814a1be43e48739030e439c139834f22e9292686a8c4d24fa28a45248a230a0a121a50ec6a50cbe1abc56b464d8d0e1a0464c85ff191d181e27b80050d4e1aa42fe867f030a061c3528c5118aa317c8588c590aa63174357860703a6029437e87a10f721bec3db879d0dee1f3c3c186f50f9a1b7c0c386af0b421934284850714c1181e56a863515ad17f60c281410c0e0bec1dd85fd24360d6463145fd800a17f424b814105f60eec1a784f309e230ac64b81d52182029457d8c408bfb315427885fd092d181e0c28607243613c45914607830a181c0e981d10eaa31d44b0c5611771181e0c283250c0e061c352896118ea309c85891c518f230f4052823d0dee44d43e7865b0ca21c643c180b3015a197487282c705960b245bb8c11009e026404a84a30352122c158819692c30c940c386a5014a1bd437b87cd0f9e1b7c38c874312c20e3c524819908a6001c15a82c9143a2c542f38b2092c3061419280a50df21f2439c8607124e3104197805f0bea112c229844907de30fa493c2f5238a196c2f691948c0f061c05a80c109e613c43aa8c2b18ea029437a86f90f9a1f243a587390c0e17b4329865d21ca0c4416391750582) (q (ReplayFast.packedGroup 6 0x7c405080d3019e4d1c0c38141018e062c9878075186e091c5958c5509c62fb4062845f0c120be62e4852e83e30014063847d0522001406388e1019e034c99e80a1164a05040c380c50d4a1a2c34081f105f24da402f8a710d5e21dc0618325863227ac27a42f98d4a1a1c340842b0bde17fc4348acf0d5e29c20f8c141030e001406880c701a602840c586a50d0e1a0427185ff138217bc5658acf0c6e19ec50a418b8d4a1a1c3408c5b18fa3294966838f10d628845128ca30c3e190464e8a1f216213ac3ff85fe8143001406980d1018a061c0a086a503e2139c21c818b261e314403a838f105e030c17c8c230142315419289ab0ab64a42050c1f109ce10e400280d10282031498780750d4a061c069818b18a20e3c41780c305f2308c8888c590142027c35383eb064a13d44d583dd25220e1c459814f00ca03c421a819922821dda192c14103e2139c21c800501a603440c58c51071e061c35280c5261e01d441780c305f2308c0678bed013e1a2c340834f06d60d8c875837502ce1ed439e41f1800a061606980d118b600261538c6a800b00140c281f50012061426582fb23f106160048005030e1a9435381f1091a09c41078325030a0e3c5108a250c8a329c83d83e1180e181e1df89f4830b00242468271030a1a945828c8318fe42c426e8a3c891b181c24682f9241d123600486d5091a2c3c914448d8daa181c24681f1000a061c352868b0d021a9c1c7886f20f60f8427a89f506d60efc2b08bfa90df21bc352818703e20e3c36a8607091a00246198c97116a26ac1a8934c916b0e3c0c386a51866028c0a0868b0d020d3c1b190eb06ea0de439e89f50f420efc38f8c05032e03ac43ac1a9045521be0c38005030a002426581f1091a181c36a838f10de0abc35286a923ca444416582e3129121be0f8838f030e1a9400484d7000a1a9c648886f09ea0f741be898090df1a2c340855b06d51ed63d0822b0e3e06a40cb46d58c0e12340f880090996050435284db0daa4b6463f46d58012136c26a8185000a061c1c786d52106424a36ac2af0d4a1aa464f911105c62e1431cc2cb1291181e0f88009099606140c386a50d161a0463e921b071e30c43038c952162327426b933f15a60d441b589aa8c0f0024265921b030a135426d8c9d2106328a246c00909960614002814118b6123417c93052602135462c448d800a31440c28c5b03e200240c386a50d161a04353848d18aa17f426b8c5d20f615841f0836b09eb45d4939448d8012061400284d509b631648418c5c83e300242658185000a061c352868b0d021a9c0f88271041e0c9419784dd09b24b9403c824706ba41ec51e83e1253e42c42b0836b18f2122e1df927286bb1a948c5432f82821a9496c8ca6864b002413881850d4a329465184dd09b228f48588c9c841f468462f41f18012064461e81f1235211ec26b91ab189107c626d91fd229a31220c8c4cb243e4714902418b98b630dc17a86388013001400481f5001206140a082fb0776062c0c884e70cb60a0400482fb000a06140a083bb064a062c0c884e70cae19741db83bd0c660e5c3378c3303aa083a0c8c34f18620d7c3da8bc083170c940c5814100120bec1dd834f076e0ef40c290eb0e7a1cd43d087cd0dfa1d2c052831103aa19743be86568317002417d8325030a48440a083bb069e0edc1de8c4700f2091c3fe82c510de30c2004c325030a00140c386a503e2062c93180a50dee1f3c38c87430f060644197860706ba31f46418c75216231e443a861f091a122c004800b0946065415b81a9058e0b2c5bb80e101350d7656081f10d4a0e3c51088310332065c1ae800701ea03dc0d482b5058e0b2c16491e509ea4be4435861f0de215846484607865e06440c281f1064a029437b87cf0f061bd43e686eb030e1a943038c7d1906239c63c807b222213844978b768c0f0cbc0c8818503e20c9400280a50df21f243bc86f70f9e1d0c38c81870d4a0e3c5108a25106206640cb8009000e03d40d482b5058e0b2c164835d09ea190421e44f597522e1c60f80530da90d763528a2514421a9c354867f09ea3292197c191030a07c40c59263014a1bec3db879d187a30e41978c4d030e4cc495d86f0865f062c9318185188e30f40c88c4d03e2001405286fb0f6e1e7437b87cf0f06061c35286a706ba45d493983e120f60cba1aed263069e0d7445a432fa57628e20c8c18503e20c940c580a50dee1f3c3a1871905f20cbc303819118f9181e17c8185030e1a941c788310332065c00380f503520ad416382cb0592483c5d28b831836486c02980af01290cbe17c9263188e06462739206831706140f88325030e1a940c580a50dea1bdc37c87cd0f9e1f2436f874b0e321d0c3c18739065e06443038c7d18ea309c64190b118f225ec24685ed07d2115c6394607830e06141578ac103e21a941c78a210332001c15a82cb23ca181c2cec59d1869181e0c281f1030e0e3c0cc800101e21a944178a25028243ac4bd8067069e29240a8814f25f90646197818503e2029437d87b70f3a1bdc3e787830dea1f3436f8325000a061c0a086a5032231f463a8a2b184e30f4858863918f202b4303845718e600dc1f4806b090e112c251852b0aa616cc2cf8c7e8c0f01e405286f70f9e1e0c2f6821708be08dc00582c3090e0b1c25190e50cba) (ReplayFast.packedGroup 6 0x1164034831b000a0c040a086a50d161a0441e80772326069c3ff836b01e203ec174831706ba2c7c8c98c451766075c437435d978a313461a81d706a2441c43b431785d21a9403b8141034e03ec0789193000a0c040c5886910de46a41ae8c2f177e2e8411e86af06a205544dc813d05621c3c4a087b7062e1cec4f6863504f121be35280770282069c07d80f12326001418084d90c3e30845c98bb302aa0d4409e870f0f6e1bec05280cf018e2fac8a18b6e90d300140c586a500ee05040d380fb01e2464c653887704e21c3c3db86fb10d2029241ec00502822f6c3da805f00f20ba4160832101851166034831b000a0504352845908f601ec250802b00520f948628be51796432c26e843d0ef61e8439e924d000a25ec5e7445986361a940a084590b6201a400283010d161a0441e91930ffe0dac17485bf0ae215b42e18185034621bc44384512672187c62348879156230c1d088b090df05040d19193000a0c045e28c4d186a301c1a8928e907b10ac8a9800517ca2f2c5ef87b50bde0fac92f843d179211f63bd82390f421cf413a445980d20c6c00281410d4a062c22c847b00f6128401483e507e243145ec8be52196113c26e84370ef21f2437c80a5018e06148888b6488b31a04034842b06361a2422c847d107921a606780c710d120f63408687085617fc002814117c22f945e58be30f6a03b435785ef00f20ba444380c288b301a42159153000a062c18d80d308b202923ffc6a50ffd1ed600291ea86370a4418d4751976625445f5445f800a0c040a08be117ca473c8fa431b800a0c6c336818b018202d4034830102821a9422f883d0f6a464c0d3802701e203ec16287510c3e21bc85891cf192921be030818509c632423dacbe109c62f6a336c0c1016a001418081410d4a13948bd84eb17c232740d3861f004e0b14623445f8d0210ac18d80c1000a0504344845f239e1ed222fc005031601a406080b506020504352868b0d02117c8c981a706d6009c07880fb058a018406780c70cda21a430f8bff22862dfa336c6810d0e10ac2ff8c490da219b222fc4cb018202d4002830117ca2f2c8fa82d3058a2d9411b80c714b90c6e148800508be0c6c0c5806910dd0c6e06080b5000a0c048c7855309d60c6c30f8c9090df034c26580c1016a0504352886f2326069c01380f101f60b1403090b118562ef45cf835102aa45b2030c4cb000a0c0403080a50df21f2438688770c3e30bc5df8247174121de5e28ba9048e30d2030c4cb00c230845d98351014a45c4576486f81a6132c06080b5000a0c043528bdb17ca42c48fa8bdf24be0b4c1608bc916ca0b1c0528035094e476c043445f80d2117c14880a1818202d43528141034e009c16280fb01e2464c00283010d161a041b5886d09d60284417c1d7178a2efc2cec61f1765028606984cb000a0c0405086d1014a1be43e4870d0b3a17bc5e28ba9048f0d4452c40a188561a0434385ff01a6132c06080b5014232846178247177e2e8411e882e90db464c8c24869980e450c5c3482f86a205548b589e88da331342f78c208cdb31346108bb30d5e0d444f4445f81a6132c002830117ca117c93191f509d6062c05286f50df21f343e4878d0ef2460a22fc00517ca114406984cb06022f2c2f7845f23ea13ac0c3445f800a0b4c3688b64830f00145f28bcb0bde034c265818b146901a600281410d4a0bbc1e28185030e2f5c63e80772252069c00d80fb08be00143648bd70d4a01dc0a081a701f62e6c0aa9223099613b42788c7918ea0fac0344187a4e20f1400286810d1213cc278866d030e1ed623e8be08cdb0014279818b09e2132c05a83c5030a029437a87cd0dbe1ed20c3c00509e613c427686810d12061c5ef847da326158a0c3c47d000a13cc0c584cb017602d41e2818505de050435281872326069c013866d0bda0282336c68b0d020a0c1468364830f0014279818b099602bc05a83c5030a0bbc0c380a10946129425385ed17b22d9432980510646026223ec00509e6062c27684cb016a0f140c281410d4a19b4617847d17bd19b600284f30316132c1e2818505de19b23ffc0772252069c00d80fb08bf117c06147c7a46e2e923dac00502821a945ed9193034e2ef407d8b9f0dab00cc246c15500cd11f68c981a7177e03c458b445f81be03a40e2406988a211740344439a26e1b7a1e2c4e7087107c600281410d4a2f5c61e807703e10c6e00281410d4a2f6c0f88c40848f00140a086a517be31140f8d1ad034d062e0eb81db1786464c5f1418788a2028405285ed0dea194c3e6865d253502868ea9312800b050400280c5019e034406980a1030e4c3c5f68c5b00ea07d417d84e722464c720c3c0a1000a033c93c40a1800a034c06880cf030e02840f8818b268e283c62e418b852207c40a08187000a034406380d30142062c06780c50d4a091c5bb8c8300ea444463c861f10da0f1c27180c3062a0c6c18c896315a2292c1e2876d0ede1f1c83343c7984e320c35286870d0217fc63a85ef15950c963e3876f0eda0f1a123c141000a0314352818703e20e3c418882f01a6028406880c70316091c061868b0d020c92123c6a5144a2884343868109c617fc50f8641126107c60c3800501a2034c05080cf0d4a07c49a38c5118be31743578ad5048e2b3c31a8ad70c222b22123c00501a2))) (q (q (ReplayFast.packedGroup 6 0xc2c1b34061800a0504352806900c22f5c62886c900ee464c0d3845f005203c407d818718f242c4250849f18ea132c27684e109d6128c6418c7f03b20e8c0524187800a01843648bd70d4a01dc0a081a701f62e6c0aa9129035201a422f922323921b843e786ed030e07640e58c7f17e614748a18b77094e02120c3c06900c200143648bd70d4a01dc0a081a701f62e6c0aa845f23921b7c3e6870901e204fa030c069000a01840c3831b060e1a94858807b000a0504340868903e2091c5ed41f18d4a42c403d81410d021a241ae81f1065d0e8e37a86f90f9a1f243c6870d07461f1c5e043a388a2197c288432f800a0cba1aec00523260cbe5e88be501a2137405286f50df21bf43e687c90f421e343bc87b9065e298c9ac432f800a2f9426e8bd101a21a9c35484e109d62f8433f8be30c96287218dc4ed2435061e0308005030e0c1e0c584eb0aae12720c3c0690d4a0184858807b08f600140a081870bfa2f6c61580d12326069c07d883c830f01a403086a5216201ec0a086810d12061c123d19303e3069c01484a109d6158a0c3c0a108f600145f28bd11796432c26e80d1030e4d641f88bd9089e4d920c3c00509c213ac0c38be081431a948588005028213b490f935900520fc48628bd917a22f6c5e58bcf006e113c068806b0dbe1f3437a8735014a25ec26785ed24122f82030c005060207c403092630f6a464c41781f100c2498c3da86a500ee05040d380fb00d2117c8c980a1048e32445df8ba10066055489380a504e2154c64f424783e2018493187b50d4a01dc0a081a701f601a422f9193048e02948a984d709b2154c6534247800a0c0493183170dea1f3436f82470c3e1b545c942478dea1f3436f86d51751018605081f100d20014183919300c2075c0c585531779018603481f101420c1c35280770282069c07d845f232622ac0f8806901420c1c03b919308be1a940a081a7004e03c407d80610d161a041b5831b048e135c26c84cd065e3292123c97d0d4a01dc0a081a701f603c422f9193014a1bd437c87cd0f921b7c3868877048e0d749608bb1091a2e421aec0a50df21f2439c86f50f9a1d2c37582c7000a0c0418690e70c6a45d410b82770902000c11c8351010e2ebc16a8b62848f2ed45ca824718450c6e35280770282069c07d80f1232621bc1ae4307800a2f943da8bd117be2f6c5e584d9060e075c0c5856117550c1e0688079000a0c0405286f90f921ce42ad8bab06a2147c1398635046e1692050c1f100d2001418080a124c61ed48c9845f105e1ed435280770282069c07d80f1232610ac8a9800506020c1c05286f90f921c3418b831b0c3e48dc5d4431ba46e2e4a18bc59d17890c1e5df8ba102aa447a11fcc59186e187c62f40a183e201a4002823f23260c1c0c5849d014219b2183c06903e208fc35280770282069c07d80f1004e1a2c340919306d6117c215915300c20c1c2d885c30ada16fc2b881a3110e114499c8ca508c630c2183c1f100d221b411f406181820b14030423f88561a0434385ff22a6001435286a70d522f945e88bcb0bde08fc0e6818b178e41ec33f8be11466197c1d18afe847f17bc0028bd101a2085c11c9235179107c60f8921b03e211648c9849d00d2116403b91930282117c35281a701f603c411f831717622e446178155027e1c2438787cd0f6e1b7c37d830701490c5e0f886a5028201a418d845900ee464c22f81a7003603ec01483170ca2462441e431783e21a940a0823f00d20c6c22c80772326117c0d380fb116a0bd407885ed116225ec11e873d226a1e843738711060e2efc1a88142860f1a2c340836b00d2001418086a50d4e1334241831709ea41ec1f0423f80d2116403b91930282117c35281a701f608fc9608bb1172230cc0aa8307229d08fe03481f10636116403b91930282117c35281a7003603ec45a82f5005222c441e823f10d208f42f6913512f6135c39e8bc3174e1e841a88155230122d632d85f51856127441ecbbd107a2e7a458cb93107a2eca22cc00516210c6e0f8921b03e20c6c8c9849d00d2117c35280770282069c07d91f905ea1164455cc2f10d32efc5d0883d86a205543c3449d800a050435281d7039a062c8bf8bac88bf050406780d123224c3a22cc3eb09aa1a9403b8141034e03ec0789193014a1bd437b86f90f9a1f3c3e486df0d8e1c3439c845908be2ec491b8b9088bf1a9403b8141034e03ec0789193047a00340198b8906a243aa22cc6a500ee05040d380fb23262e4c36a8bb2863707c40028bdf243601a40028bd102821a9434586810d4e2f2c18d85b10aae16fc2b685c317560dac5f083e1178e0d4422883bf13750c6e0028bcb23f20bd45e7823d09aa034418086a50316029410b86f50df217b43e687c90ca21d2c3c687390cba19ac186831104e62f84158839f08a214442408a24862f06145e086d5174907c627981f123261a04344916e83e30014279818b09ce061427884cb17be2f849948bda80d3001418081410d4a01a418b8bd70d92320c03b81a7244600a407d8b9b02aa07c430f8c792162128463a84cb09c213ac0c28c7d18fe11440ec90e083e30c5c0f882e918790c5e03481410d4a1aa418d831724c60bac3ff845f0f6a13dc03d849d09424acc9a74317863600140a086a508b20c5c03d90b109422f6c01481a6862f) (ReplayFast.packedGroup 6 0xe3c345868106d61a941ac80e500fe0e8c51083170c3e0d4461a43a3871e0d64072807f0aa6160c9788351186501fe1c786a5103a26ac4d98483062e187c24280f7186a08f462981430e1e1c343db87c90d9e1d1c38d800d056a064c017807f058e06a404a8b8686bb00140c3868103121a1c2ff832f23d61a2c004836b071e0d746178bbf194211dc1a889b086bb0cbc0c491eb0d161a04004836b06b90dee476839f11f90d761c782a906b3001459f8b3526ae2d72197c18923d600240028b41187a30845d980f706a2050c38787b70e760a6c605831b847209ca185c6af13bd0626177800924160622100c68b0d020dac00286a5167e2cd45a4907f0c9906263408689191a158a004c189001208048f54307835a2e1a0d1cca70d4e173c0d18ca484030aa403041a38d4a0e3c4358a1b0b6a301a030c0050d4a1a1c3408b3f16922d545ae838f0c3e288483f85610bfe26b45a84009a4e200140d184f300c203a4002830700122d6c10083d318d90c1e074800516aa4c64100c165046642542b691b08013132c03080e90312160c00487cf0dee1ddc3cc80a50402167c2d9909108f246c2159c2a506c508062c184f109960f140028b5916a20fac183859e8013160c27884cb078a1e0c0fd800918fa31d41f58487094e12945bb8c73008a423a004c4cb09e607ec3c187430e32160c07483c5071e28a400480a1032e121c16381a9094e477458641fb800a2c2a030c3c503f62f845e380d700c249c20fdd271078a062426584f309e20184159820103f6301406b877c8403327406b8bfe83f70e3c0f886a70b9e1a942c181fb14361f3c3bb816d116608045fd8c0307d60c1e2858434856731f406b8bf283f71c642c186a5071e286c0cb81fb162507c60028b3b01ae2d62034cc45189a136437c86fb0f921edc3bc879d03e201a462441f1988a313426c8bcf22c230f20c4c00516820a9461c409f989a1a1c3408c410bfe1b4483440698ac231041f586d10879018627984cb078a00140528061013e01a40c481a3966e0a945e9418989e600140c2818785522d220c2c34f000a13d483f82a518ce05062c18c6c80d3132c05286f90f921ce405a82ef00d211c45e540698996029437c87c90e7213cc345868100d20d8c8758c27185e30cc2c184f48143028415a40698996029437c87c90e721bdc3e7871909e60014034838f01420a941398b3e8143001c11e8199185e160c619409f8d4e0a9c1ef4069800a0a945a440618df61edc3ce84cb188a2f3c6238c4917d6160c2da859e800b050403080a1000a0bdc1db83bb077a0d3c1af8069013e44bc8e8818709d61ffa04fc069000a068c030406980c200140a082f707760d641db92630d4e01a404f83e3228644e4197800500c2027c083814100d201dc17b805d22520edc35383bb06b20f8c10f80c309e60d7c0508bb503b2317204fc06900c200140a082f707760d7c1a783b7077a498c89787ff060e061c279818880d30184002814105ee0eec1af92630142459499a87b4800b01840a086a5030a01ec0029193034e00a425080c109d60edc1dd82b3077a0d3c0c34005830a01ec03480a1013e018400281410d4a2f2c5e881f1179e0bcc1db83bb058a0ef41a7802b11fe12820f8c069000a2f445e5818500c207d4050809f00c2050417d84ed076e0eec32b83bd069e1974855418580c20504352818500ee069c013919d030a01a403081f103e90c1e05080050602472c30f91f083e3018490081412252464c03480a1013e0e5c352863305f60edc1dd82b3077a0d3c8e581c522c6061c279866f0b62195c24b85b30cba4d748558c30830f1a9403b8141034e03c489481a9232602840c3895103b230120c3cbad039e2f0a0c2c0690142027c030800502822f2c5e8818500f21ff417982c5058e0edc1dd823721ed06160028bdf0142027c03081410f6a2f3c17d83b707760ef41a790ab21d6197439e86570ca61e8427384f10bda1dec5f0931317b5028603081850142061c0d1c31b020d061e0c281870142068c0a08061060e02820c3c0610282033c06981f12606117a050c18500d2018405081f4830b0184002830102821a940c3926305ee0edc1dd83bd069e0d7c18581850f3607c403b9129034e117c0d480f1225e0f143a8861f03110cbe90a8752861701840c3814105ee0eec1ac83b700ba1a94353830b00ee44a40d3920101e2068c1f1821f0186132c052806102820bdc1dd8359069e1be43e4870d065e496c09e432f80c2050417b83bb06b200141bd41a380ee050489481a900c2480417b805d225e1ffc0d180af099644b40528b8d0066449a185c061030e0504183c2f707760d640028bd2830f01843458681030e07c48c9845f048f494c94683c906cd07c606880cf00c200149188bc6830f01840a086a5030e01dc0d38027233a01a403081f503e2132c352818700ee05040d380f1225206a4030919300d20bec32d83b707760acc1de834f0ea2125c26a90f9177d07c60308187243a1a9403b8141034e03c489481a9232601841db83bb05660ef41a781a3014a1bd437c87cd0f921c943868205027a2eb20c3c06900c20e5c0028bd117be2f2c0c384d709b213345f1866f17c1061e00280610282029486086f90f6a2f3c3e482fb0e72455c1dd406980c200140a0868b0d020bb41db83bb0792)) (q (ReplayFast.packedGroup 6 0x125c2388c5b19460b2c2c18948892f1aa417186a516e22e142c1894911ca0a7c23bc68b0d021a9c1b183dd09e911c635284a7128e282c165858318b911be35482e30d4a1a2c3408c3716de31246238583094e25645058a9311ca0e8414f8363139d11ae004809f00b21a9435383e1038e036c02283c708c713cc2d8845f8ae215b403943c781b6074c1ac838f047a116437b87cf0e321d0c15a82c723ba0f1c0d48197032603dc978445988b2316c6018ca301aa4a5222cc4cd014a036406b8bec878f011406d80750d52477404c91b108de13021acc6a70b9e1a9461b8beb1892311c183c3bf0b0616d452341c78d4e00241f0868b0d021aa426281c1038e155c1b583c6838f1aa417186a50d4e173c0e3838f08b2160c4818a0b143627d44a4808103fa2da20e3c6a70b9e30dc5b78beb1892311c25383bf0b6a290a04fc1d3000a2cfc5ac8b4116860364266838f047a029437b86fb0f9e1edc38c87430eca0ad416382cb05922cb459e8075009e027c90980dd1662025407a81858352064a04fc38f03a6001459d83a3077e4af41a88557166900260028009016202f405580bf038e027c5ef8b3725e647ac5f2925f05a60b0416284d917922d941638015007606140c480cd01922f8484c8bc6830b001459b84a30952129c5ec8be108d60c8c296409f86b2027c0028b55054a319a04fc47100121a2c340818506d60c1c0f1809f24be0b4c0e082a9000a1a9459f8b3516ba2cec59e8b2d06a2136401d81ad019223dc8f1848111e5027e3458681030a0dac238809e8617187c94443078d161a040c2836b08e20aa40c7c0050d4a2cfc59a8b5d20fe2d6c1a8830a830b11c40c7842b001202ac05e80b103be07b40c282b308c246c422f8015008a0b14183445f815602dc0a38072860f1a9422f838f08c61bc44358903060e301a231c58325da30145c2861f035a241222fcc4d16de2fac48f8c48856700145ae907f16b62cec4358b4105a6070448f8b2c830b00240f681df08e2063c21581c70d4e1aa423b82b308c60b4c26281c1054a0f7c0c2845e88c7118c0d18ca7180a328c26c883701ae4c1a0d1c58310d6068a159c68b0d020aca23bc6a70b9e00143528b5d20fe2d6c5ac8b3b0d5e16d45624471a5e6002222fc4f506ba063422f43c78d5213140e08471071e0d7423b835118622fa41e38b6c88ef2eb45e083c716c511c66238beb18422dbc5d984a7035a0d4447844638d4e173c3528c4717d64b7462485b513b62b141d08a1a88b32e146028ca3078f06b4253890087471a9c2e780050d4a41fc5ad8b59167616d450d435d8d4a26cc4d584811351063e0c78359800a061a0c7c681001202fc93886870bfe02f4058868b06b230bc6508477031e02fc9388ca108ee1a0434385ff0d4a077c0f68c9f0d5e4c5c567838f031a311449582d303810d6600480bf24e21a0434385ff22a6071c05e80b10d160d641b5835d03c624c404f82af24be0b4c16082c503820b1c11b83a308b230ac5d88be911c230241f580f7035a00ec064800d078e020a22cc351177a2eb45b185ef0192085a1d1c00507460aa459f43a3855200145a88b2d167617bc0d688f4813f0aa404f435da27e0d663408009017e49c434586a703be07b419482a506c60f7c0a084f4831f0dac5df8351136227944f4838f073618dc62289c50e5a279a0c5c38f26a9027e0028b41071e0d6203fc09f189100269168005030e01fc004807905d20b1400e82c1058e0b4c92f81d3031e0cbc154800503162d52197c0ed09c6030a0c5c00516ba13640c5418f83a601fc004807905d20b1400e82d30d161a048a9818f06d60d741d1832f185e2efc64e8b7f019a314a197c6a905a6131403c925f05d20b0416382c5003a074c19786810d0e17fc11b82af08b2118c23882a5184911c635484c506a22f045b18bbd094e28342f783a11531118e16982af08c6125c47084711861118e352846313b9125e2f78c9516f611c625389d30c82275a231c9e50902274222ccbc5194a2c949178c9901ee11621aec1d3031e44fa197d153000a2d540c583a30651063e340807f22a6002403c82e9058a009c00e82c1058e0b4c92f868b065e0e8c0c7835c88bf23ec476839b11dd0e8e07684e501850cbe03f800900f20ba4162832f06531a0434385ff000a1a9459f8b5d16a241fc5938b5a80ff002403c82e9058a00143408689065213cc278807f07462cda03fc009065213c4279807905d20b1400286810d1201fc5a483a3865e158a194c07905d20b1400e83290cad01fe03f83c5001201e417482c1058e0b14169925f055e48141ae832f074630bc5df8c9d16fe0d4407b80cd23dd0e8e64686810d160dac16983c500f20ba4162823705820b1c92f83a301ee117c2c1831f09e9117e6518c97183a2e1422cc3eb0076129c0668087086b00341e3d2e70ddd0e8e35484c50d4a4bc45e08b63094e282c54983a1139d0d76002818b16a90cbe013801d0d161a040c7c2a506c605b40a7418b800a2d6459e8b2d0076129c0668189a4d2021a004c6870d02002403f91eb03a607443aa8c79184e30f46418bb90ac2187c2ff8c75078e17bc0c78a3080ff01fc5eb8c8d031501fe646875480130014004818923d60cbc1ae81870d161a041b5838f00fe30bc5df8ca1047a03dc1a889b91366190496d827880ff) (ReplayFast.packedGroup 6 0x2cd42b091b316a10c1e1df81d3000a1a945ae804501b6117c17ac079018245ec16082c721bd0ad62c881d30d4a07040e380c10b6216cc15a8be9180e4a7c5b480cb014a314c37c8bad0f9215843bc91b317f50ad60e983bf01aa0bd45b681ad05690bd60e982b5035a2e1c26c8c53014a2d8c37c852112e50ad635285a4855f1a9c00483e1013e0ad417a82af186a11940a08c3285eb127460242af8d4e0f8417a84d90d4e0f8415742f581aa074c65382710b06029423b848b0df20d3c3e48739053e09cc11c8c1e856b00143528b5d167641fc5ad83bf0d5e293a157c141165107fe35383e103a600143528b4318462fb41078c5f028231740ff804501b6117c5f680790182139427782c518b6315411b80d714b907fe0e98b710192029437c87c90ef2314c8da8bb4838f01e4354913d058105060e986a50d161a042c186af08ee13d4527836b02d6233c10181ff0b42029488b879c81431a9c00483e1013e074c34386810d520bf40a080a1034601640e3807501b6030c26584e509de19fc2ff82f5071e0abc2fe86f70f9e1d0c15a823d106e30d215ac2b505760b2430f82a3183d0bd66268beb188e0efc10ec65f14b5071e004809f0d4e0f840a086a905c62c6410e80a10d4e00241f086a5038e13942d885b30b390abe9a48c94834700145ae8b411676187c1c793428143002404f86a707c20284238846b08c60f1c0d18c3282831a2c340823f184630dc932820f18be28ec4fe86af073e20dc4468c5d0f9e0dac39b856121a2315204fc005013e05040c8cb550556319a04fc09f05ea47ea0a0c6a90012027c03c82f505820b1412082e7060e037400e82af03a6064406184e709e60d6422c82ab028211da22cc2f500f20b041638005167e41fc13d88710eea43921acc0050c662d0a183c09f05ea01e416082c7055e00240e9830718b22ffc1df80d50322439a183c009013e0bd48fd86a900f20bd416082c504820b9c11b801d058e0abc0e9800503220c1c27980c301b6116c5a143078d4e0f840e986a506b2116c06d80c309ce173c22c8c3117d20c1c619445983a6116437c87c90e721bd43e6874b04ea17b4329865d093a301406a8c1288b7001459d8aeb25850d6600286a50d4e2d0c5f68c5d01b6160c06184e70b9e316c2da8a4714360e6c562420180120d6424b82010cda11ba1acc6a905c61a2c340836b000a1a945a08c37184231245d9858306a211dc49e829f11c9027e04f80bf017a47e210ecbe926162db2050c6a700120f842388358813f00240e980050d4a1aa404f8b55185e311411e838f0c9a116c05084f30b6241ec10e82e1053e319a050c00516aa01141c78c5903a6327c05087cf0dee147464e866f0d9305ec633466f81c6016484b451d81b2134405240a1800a2d5407187190e86028416391dd242606a428e8ba088b7311462c800516aa1a9435482e316fe0b2c0658949056a253c3a187cf0dee02942cd8c9f20f6327426284cf128e324427c84ab128a116c643464d988a0e3c0028b5518b21a9435383e117fe0efc31c80db008a192c279845f8b62016422f464b8d4a27d4501800516aa016464f859508be27da31ccc4518b21aa4986409f80121a9404f864b20f619343368497221e07ea24bc38f0012074c35286a905c618e424b82cb019625244a68583090630cc052823d250d18e600286a520fe18e4596466d871e1a9483d80050d522d0c62e858308ee0a7c1708c0d12920b348878b708c9b03ac352907b03a600145a08c371892016426b858308ee05ec3268045212d19360028b4102f61a9483d8c4901d62dbc06580a50dea1bdc37d87cd0f9e1edc37587190f3a193411685b30b3d193606581a9032a0a7c00088e50105192e04f84e70d4a4b642384607853e0b822cec1d30d520b8c0e0864b071e08f42ce86070c9a2da416580cb129a0ad424191c08c9b19341c7860703821aa41df80d5127e27f447e82cb11ca120424191ff009227cc62984c716c6057c83c464d800a2cec9858b2c8b3b0e3c0028b4317da2dc40d688df059a1674606464b83a61a9461b8b6f17d606b406583bf0b4b0824488890d0e56120c92844718d4e00241f081d308c611ac2d2838f0c6611c42c18c05077e03544fe8483014a1bdc3e787190e8602841648c1d053e31b2319c49d18b9169603e86a707c213dc0e98c3717d631245fb80d50916135c052834f0df21f2439c879288d71aa417181c108d60e3c2d286070b0630149858b848c0f1a944fa8949077e0b2c5b445a58d4a2fb45b88c5d035a160c481446b8d4a30dc5b78beb189206b41df85831219118e00286a516822d0c59d907f071e181a04fc0090d4a1aa404f846b18420e3c23185a509e616c4319821d05c20a7c61246339846308461886a905c613145b684a70596251a2d2c5a51865118e2358c21071e0024611809f00b21a9435383e1038e2fa406d8045077e27d42c18463186511ae004809f0d4a11ac25084f322fd17f626687d4843b011403a80e300b21aa48ee8099043a4234260459d853e313a250c1d308de12841c7823d0b4a328c266859c8b4b11bc022807501c61aa42c18477053e0b8404c908f098116760718c5d01b2029437b87cf0e321d0c15a82c723ba484c0d48ba70a3b03d40c944a1989212762c18471855611da237c6a50d520b8c262846f071e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x464c00286a516862cd44b28b2d1662075c01c820101061bb43e786f70bfa02945ac84d720f62d6a100c005058e0b2c4be8b40830f03cc0a9813c81430014050828d051e2d1a0a0c03f001902860049193000a1a2c340836b0142061c8c98183060207748a180770d4a069c013924d028207fe15481f082830f4c15281408323064427a418b83162eda0f8c005168d050627a80050d522cfc5aa8b3516820d44240861f02822d741e284c4814300140c3800923261a2c340836b055202820c8c4810281062e1a88c24828308fc4de40a183060c048c98077000a1a9459f8b5516762cd40e68351013e2d7426c861f168225f492f82d305d20b141638b3d165a009c064803b0312431424081e913be1abc5ad409f800a0bbc1e28b5903e2133405286f90f921ce404f8279046e08f41628b40813f0bbc2874009800a002404f8b3705262f4a04fc009000a0284004829703fe0e3c0c8809f0012498c00281410402062c1438b46831700145a186a50d522cf4170818a8403001499a907e828300145a18b550d4a1a9c3548b5d041e41ec33f814083ff4c94004419180120a3c0c841a383be030a0c8c005051a2d1a04fc09f22120022050cb490526318204fc6a7013e0f840049263000a02845aa8c5917fe311431c83bf071e011406d8a0313fa192c99a8ca10c6e19044ff860913f505ee06a80c916e10286004809f0d4e0f8414b9263000a2d0c23193350345027e004800502f6002400280a1013e002414781d324c600145ae8b4109b220dc3e786f7014a07c433d800524c62d041c7861f0d4e28dc494828d05020f7c10e409f80120bac04f84f324dd027e0048005013e05ee1478b48813f0024002809f01430a3c5aa409f8012027c14782b2813f002493183c5051e00145a0838f074501a603c9070801300245e9800505562cda004c00900c3318400290ac8013002400286a503a6027c050806103c641ec0348b5518b2328464e84d301b2197c05286f50f9a1d2c3c6817b0d92038c02c822b046646642d9820082f7469c62c4069963a002404f80a100c2078c352907b00d207fc03f84d903a600140c88b3f211630c402c80e302f6197c1158233233216cc039844b0a2a1e543b486ff0bf906460e98009013e0284352806120f61a9c354867f00d207fc26c807f03220aac352907b000a1a2c3408b590cbe09c406e827b06d62cd41a889b5073627b213dc1e302ce0ed2138c00516b21aa459684c5094e28441cd8a9e80ff01fc627423f86ba0e6c4eb421d871e0c2a0ffc1ff18e10806039844b0a2901a635386a520f6074c1de83dd00d2136403f81918556001413d8b59031f029432f90e2828300145a08b59071e187c4bb4069877a1a9483d81e3000a2d7462f8ca501c60a7c26680d9183e05048738b87058e0b248ee8c4d04460bd42d84061800a06440c780a1013e0024002820106b201840348b5b055631b2034c4d903a61a2c34085830d5e11dc27a836b03be059c155800500d203741158233035206ec2d98b310b4203d43d181950ed21c82034c1c712ca02b405282330df616cc3db879d0b410186004809f01420d640c78201041e01846198c4900d21282030c009013e02840c782010d161a042c1886b08ee13d4610806103be0daa107c005168241fc4358b5a8403074c002868b0d022d7461a8ca701c609c42c1847709ea05ec14f834f06d6307c0ef8239046609cc2d9873d0f421e7c2cf418f8d4e00241ee809f05560ca41ba855b031d07fe00282ab16b9050660f80cb059e439a03fc00505562d0a034d10f092d0186004809f014205040ff868b0d0201841b582ab031d018605084d900d2037403a809f00120bf402d80c300fe018488784a080ff00145a0807f09c61282034c0090142050404f81d30402125c5b780cb00d202920ffc0050d4a1aa45ae8c4d24fa329c14f858305c2307c0c5c2c9129105060028b43184630dc33684a08143027c00481d30d161a0435383e1014202c405e8141185e31646508bff077e035410e8c9f03da0dac5df896f06a226944e5838f0c8a18dc62292df22d1050605080bd01621a9c00483e1013e00140a081ed03160b040ff8b3b05562fba0ffc2c70d161a041b584f503a62c6c1df80d512de120c873418b8d161a041b586a707c207fc1078be917d6301c5d683510315083e27a81d3077e03544b78483062e029437d87b70eca083c30f8c531841083e0e98c35189a0d4495e41ff847e499494441418d4e00241f0809f000a0abc5a18bed041e317c0a08c5c81431a9c00483e1013e074c00286a501422d5462c8ca117fe0efc06a81ff043a327c15a804501b6117c2658458856b31645ff80d50d4a2dfc0e081c7035a030448a89110b6219142d9912a843b00145aa805917fe32840e986a504e21abc0528a4f14061bd40c687cd122a1c948cc81c10412081406d85b502a2425c64e41ff98b22ffc1df800516aa016465086a707c21aa417e8c450c720e3c03a804501b627f4501864b018618dc272867f13fd0286353800907c2027c05081ff055e0ad410e8bef000a475a10ec0050d4a0efc1838b3f008a036c22f8c350d0e1a0435386a909ca13bc33f8c310bfe0872183c0d5077e074c352830709b20f1c02280db08be116603c80c105820b1c87343c783a6035426c80a50df21f243bc800518a6) (q (ReplayFast.packedGroup 6 0x412c97487c90df2029426782878aa6410a09ac02b005209bc3e9813484f3147426885b50dea1f34392878d04160c0c28941c78376456c0c382c720960adc3a187cf0dee1d3428e8309038e412210ed2d7056d06660a0821d1f3e3e5c6a08ee91d320e3c0e980f7031602841438199032609e479192eb057608ec1508f6484f306a406e82930e8a1f2438682791f860a3409f42798e861f3c3b086f725ae054413c429380ea0aec15c823b058e193c7b2428781a20e3c38d871d0f921edc371874705760ae400182c7050e46dc7914287a4261234722418b81ee074c068838f050e06640c981a903163f0c14981571e460374146429383a603441c792550e121f3436f91810f421d2490b82ba851b05440c3418ba3de050c2cd871103160eaa143c71b0e3a1f243db870d0e8e495415c815702aa0b1c79192131c8908760a08075043a02841a88e7f1d4e33cc74f81d301a20e3c11e82bb0e8a1d0c3a487c90f9e1e8437187310e721bdc393874d0ec21c7c13a80a50bda132c1438581051a3b441498e89077e304c1d383090cba18fc16382c91da63a4432c804f015a02f404a85b103521b12149c1e322fd0a3606880a5099614742cd84db09be3b3c1d38ec91da6038422b83bf1d863a2401b806b089619ac17c428781a206640cb80f1000203d40d480671c320544026812f06863a44164824c843b08746828ef51de239fc068823d03ae461c87587871dbe1ce40aa87c91c4a1d1490982c7056d08761238c428323172c356418783c6170c1164141843a05042c08187014206447cf8f971a823ba46e9838f01a2074c01882cb05721d0c3a487cf0f421bdc3a687610de602949918083035206b40d78f231c8a05cc13c8fc3051a0ef4143428d861e13ec83d8fc084f30344052851d0b363f041d381c7877a1724117419186a2064473f4187838e08740a081d3030e3e7c7cb8e991ba60e3c07b82cb04f20ae2143c5c3045d061e0e981871f923a9c1c7823d01ee09ee15d8279a3da1d120c3c187048f0e3c11e823f85761d14100c7c90e7243aa0c3c1d31d3e353c8c380d11e4e1e1c0a88201047e078c2e18187046508fe7f680d103a6461c79382470b923fac2688c528403074c1de823f04023fb211fc0f703a608fc2cd8c52848f314c2cd859313c108767d78ffd1e023f6c6b98ebb1be608f406881d101ee00c416582b712d21d143a187490bda1f243e787a10d961b8c37b874d0de6003403580a5061a021c202842d03ff13fc81e904308ae41220a0c1ff0282071e7748ef51b6a3bc41658974828307fc0e981c703a605047e48ea7071e08f407b819902f7069c15d414182820ef40bd8c428403080410e423f875247b43b1421d8b86078c1074201899613bc279851f1fce17bc7f7418781d63fac2a98c53099e3f9a0a0c1d30282061c10e80d102f608048c387871e4e05440f185c3046602bc107421d9a9e0e3c4d2418783a60efc10080f7030e353c6ed8f2701a21e1c01881e302a2170c1178233035203ac0ca8feb0e361c6438b87c90f9e1f3437186f70dd601ac05284f90109083e2d8853b0b1d061e0e9838f030d080674f8dab071e43ac165891b057107fe0ff8ee906a239fa0ffc1d30322071e7cf8f971d32374c1c780f70596066415c81a796c21c720c8c1d306a23a9c6798e9f1b5603441c7823d00620b2c15d87450e861d243e487cf0f421b8c37b874d0de6019c03580a5061a0c24041808703ee112c265865d09fe128c7448ecf01d614b20c5c7a10ecd05ee0e992bd02f643aa0c3d0eb033249ac39e417b8e721f243b141418b1a4aa44df40a19f520d44758406180121a2c34080612326091a030c00900c242fc0ff407f8ed21e2a030c2a903e20a941a7806100120bb41e483b703de0014352907f06de264a030c06100120bb41e483b703de44bc94091d100fe497c16987fd058e0a940028b37167641fc59e8b2d01ee00ec0d680c90106065404fc6eb0f9a1c5a03fc00905da0f241db80b1225e4a048e882a5000a2cfc5a0861f013e2d72030c009250200141528b34801305ec6338061028200240ee9129036a450c0c1868b0d02464c0bd836506021a9c05083dd040213d42418481030e498c5db81d700fe0a244728c0f172e2dcc01f80cb031101fe050807e830f00240c1868b0d02464c0bd836506021a9c05083dd02820804352807703ba069c00991430d52062c0c89099098905060bd8c61001202840bd81f103061a2c340919306ca0c0435383dd09ea120c0a092630512083c6278bef03ae03541df915921cd0506004817b014207c4151814082f70aac0fd41418d4e0f848c9868b0d020dac0fd8183060213d424184850902083c0eb823f017a02ac0bd8bed17d22f9c1a892b9255e1cf43d086fd0da6029406592c901e605020bdc1d7232605ec910818701aa0efc05290e70dea0b1c3e6897d23ba1c940d4821c82f705ec0e38279077e2394873427996e2303461b82cd0076062211fc20f00ee1a940d380f101f608fc5f48be7171a0d4411c803f04e609c600692190e7908fe3528077034e03ec89481a903ae464c0c380d5077e029487386f5058e1f344be8725043b08140a98b8f05922e4a0c3cc23172a3034948823921ba061a107d193175a2ed45d781cd01aa0efc87382c7059225f45d9420183ba44a40da81a92286) (ReplayFast.packedGroup 6 0x341476f81c71c4a0e9e0b08efa874708f402d838f07460aec3a287430f921f3c39c86f70e4e1d343b08163071e074c0a88cdb1c6e03441df820b182602944bd83a70a0218f42cb8530832f35047748f2301a2074c1c783bf056639140b08fa8830b016c0c2823d032e341476f81c71c4a03e40a78efb03da3c3405f80ab01f201341df81cd01a20f240d484070f9e1d0c15b82c91dc60d0c0998405014a1bd43e687250e96082460985b30b6a197478585670a5d101e37b80a5080b136c2ad8f06879302ac0268075025e436404b834302d5071e1df81cd01a208f403a815923921b7c37187cd0f921bd43a087290e9e029415b820b040a304c16382c90a0206a477189711e15065e11e805b03a60e3c15d87450e861d243e487cf0f421ce437b874d0ec21c7c1d181c701f2053c0f683c901a202944bd8197077e3d7426d855b1ea9065e2f680bf017a074c1d383090622191c163865d21b219640d490610b36065a1e4c1ed03a634646c680d5014a136c2ad8d84874708f41c782bb0e861f3c37b87450f921ce437186cb03a603d40bd81ab1a32034401980a512f6003403584cb0bda0f94217844b08923d520e3c23d071e0aec3a187cf0e9a1bdc3a287c90e72074c02d8cdb1c6e03441df80a512f6304c26585ed0cba18f473a8659015a02f40e3814e830b016c6a08ee91e4603440e9838f077e0acc72280f9029e02ac0f68fc307461f3c38c874305760a4c003818487471bdc05284db0ab63eea159c15903560acc102430b82be0504185823d074605440b3815d078e1f243a282bb071e3bea1e3c6e31ace39641e2c0d123910e8e11e81df00b6053c009802901e203e41808e25076a0e8c77d43b583b60eae2ab8f0c8747341401980d1047a016c18d82b705920d761508ee286b312f42e6432987ae1ab4315837d04dd0c6e11e87450e861f243e786cb0dc61ce437b800d00d625ec052842f089617b426584491e0d0c0606e807502f606a4180430b82be05046a08ee906160c5e0b38fa886170e3c0e981df01ba016c0a780f101f23914185830f806603440ef83bd045608cc0d481930e361f24371806b0ab617247dd84511f810c2e01980f100260e3c0e980d101ba0c1c0d481930e361c643e487cf0dc61bdc3a6806b014a0c4422584cb0cba13fc17c8fc0860f037403a8301812e0254116827b0455071e0788013071e01d415d817b0e8606a43e780950e9a11a20afc15f038d0bf607880f9032606bc72741c785563fda0afc141038e057c0b2416b8c5e0b820b2c2ab1fa5057e11e816502be05ac6da8edf05960bd615b87430f9e1d34152416b847a05ac6f58f3b05d7032c16581ad05810ad607880f902f60ad40d681ab1b410ad66e381af1c6d05ae11e816b05960b2414f8dce82d705ac1c782bb0e861f3c3a687450f921cc41528dc701960b040d782b5008e38da160c38f05761d243d086f302f6000404142b58352371c0d78e3701f204bc1a18f19007609320afc2b5047a074c1c782bb0e861d243e787a10dee1c9c38f82c102f6065c07880f50556016c72c8f3b02be03541df8209029e02940f6859320610b0606d81a923ba0b1c15587430f9e1d3479d82a581aa0efc1844165847a016c07181df02ca053c07880f9054a0b046da8e2501960b2c01c82d3856e1d0c3a487cf0f421d34379830901060ef443a42c1847a0e3c0bd81a9212a0b046f581af1cb10b0614f837d05be24d416582c91b9d0a9602d816503be053c00980f1004208f415281a902f60ad61558efa82f7074c1c7817b03250a9607190952122477404b86bf0c5e181c1ee41c79f2e3ba40e9838f038e3c8c1df80d5071e0a947d442b38e561c9c3db87cf0e8e1c642bd42a5853e3d9411d82c9138e0aea0e3c05b03be05940a780270042004c078810301f239140e38dd301960b2c01c81af050f490415c41c780b605940718073038e425484891dd012e09ee35f906c838f112c07181a903261c6c38e87c90f6e1dcc3a382bb0572002c001823b058e3d9404c829f09460d1c1378415080e3ed20a0c141038e08761559014838f071c77a8f9f1f923a9c0e9838f01ee08f41a8827a82e33e5c7748e991ba6074c1c780f701960b2c15c87430e921f3c3d086f70e9a1c7c0528193035206b40d78f231c8a038c0b890a106120ef411581e31f86147426d8fc108c23eea0e3c199038e3bc474f81d306a23f4c07b92db053e0c6c7b541c7838e39fc1a8823d21d61ce43e48745056e0b240ffcee3053e3bea0e3c23d071e0aec3a287c90e7243ac15580a083330aac7d44141828206647d78ffd1e023f6c6b98ebb047a03440e881ff02a2055c0aa8f471cbe03740e341ff81ee0744068823d054a397c143821d03fe3d1a10ec0dd22b60b1c10e4287854a397c02681d101a208f40d481bb1e8e0abc958806700de0a1c7bd803708960384046903d2092114482183ef0bce1092157c0f703a21b7c3e6870924550a1e068806f08960a1c15b87430f9e1bdc393874d014a081c18684cb0b6613f432e852f20910a1e0688067006e40f40378075058e026425184bb209209e4228828720950a9607b81d1051b034496991c883ff0a344b482b70bda1d143a187c90f9e1b8c37b874d00ce01bc052830d006e10c40ff428d82ae034403a82c705923dec0278095013a0384251904904f2))) (q (ReplayFast.packedGroup 6 0x71c1df85a5039a38941d48e7f101e0e9c0af81a90412165c1d5415f81f2013c24c812f06861a741b14141847a0d3c0c58d731e0203448758737220a2bdc40686e7056e0b1c9098e5f01ea00cc1e284df00d6055475d815f028247320afc42d02bd062e1a780090316077c06e823d21d61cdc882914515ee2034373874b05760adc1c782c7059234149098ee301a238940278033078a02640358151032e0ed48e6419781ba065c18883bd04660d642e18f0b09a23c320cbc4cb0896197427f82f91e15062e11e90eb0e6e441440682bb056e0e3c1638d051cfe484c06881d7230205547124135800e0024052834f026a05c67fe8ef5048e3f220b2c88b0e89050e1b0868506d104d60b28007001202941a7823d21d61cdc40682bb056e0b2410e838f03fd001e00480a5069e3ba47d78f971f3e0e3c0e980071ba6065c16580cb05721d143a3880d250a20548b992990e9a1bcc24f83bd077e3c8c7d48173026a35040189323010606a40a18e9903be08ac0758fc1061a1414035414381ee050a09acdd301963e5c1658ee902e20a7c84a8f65035208ec16040079dd23ebc0e98f97071e3e7c00480a5069e01d40cc8d4101a2062c74c805b061e3c8c1df83a505661d84722880d009a03e415d82b9046e001c11d82c7005a49b47b281a905260274070813506863ea2187cee903163a6418b8ee903163a640ef81d3071e191418781bb1c890c3e774838f03a6062c74c81df061e191606e822b05260ef43a3929907490c3e77480f501ba062c74c81d3071e06a4187926c84f3036413c42b383920aca31fc1d5224104d600b81348bf3017c2fc463983964542319c0d32689181e26b91a4865f017c19745fd839648aa2d2c1cb230d1686002907e8b3b1f2c3bf459b8f961d5a1f6c7d107d913d63e484f48b271f24398458f8f921c122c6c7cd25c112863e684a08b171f343c045898ede1db22bdc76f0e2915863d587a88a431f0c3d9451d8ed21eea28ac7690f45143e3b487948a031e8439944fb8f6e1caa26fc7cf09bd13e63e7872e87db1dc41f6400d8dae003227ac6cb0019137e363800c89431b0c0064287819e0a1a24fc38f03a60e92203c1c9080d127607b914a893707848e942bd80f20af224cc0532165125e03d8498813b01d404e409980ea0262245c07b0935121603d849e8507017414142c580f20b1215fc079057d120e03c906e858701e416144778d4a162a238c6a50b1911be352858e88d71a942c4444980be11220a7c05b029d01ce02c8072812f01d404b409580ea025204dc0750135068603b81a0833f01dc0cf41a580ee0692030c47b00c111a600286cc88cb058493b44638096423a230c05d20c9117e0028b5a88b700145ac4459800a2d52219c00516a110560028b4c878f00145a143a3800a2d021cec005167d0c6e0028b3c8617001459d4301800a2cd217ec00516610bd60028b2c85d7001459b42b5800a2d220c2c2fb102102960528c7682f7271c15b415f8ab6410a0a0c1d50aae412a078c62b0d5902960a0815f030a029477a8d5b1f3e3f246f081d3071e08f406382bb0e921e8438f82fd1fee03c479881ad06020b0472782c7059a05847b78343056903c602d81df02ce053a052c0f1014a3ba46da8ef11dbe0b2c11e82f4814b074c0bd80a51a9e376c79380d100620efc0d6840722fa392416382cf1ed60a1c7e9834302a20ad602980f900b6053c058855b0aa2157409982450a9209bc01685d308010a1e92e8066814b074c02d838f047a0e8c15a82bb029e1d143a18749015602fc0f687c90f9e1e8437186f70e9a1bcc17580d1014a0c6c143830a863703441858031059606b40359323061a112c25184f90cba14b47ad430b9c12136c2ad8e0085d734641758cc0850f0b2c160417b9f2e35047918dd3071e03440d6803105960a1a078c0f11de23e5c6a7815d1c9205ec0d3c2391ed60a847e9417b81a2074c01980f50ab6155c7f38fed0217136c05282170dea1bdc3e687cf0dbe1b1c035842f001903c60ae81df00b603c47128ee91a0a36d4019823d01a20b2c15b87450e861d243e487cf0f421b8c39c874d0de60f14875830901060544085839d029e00a418d40f182ba077c02d81d3071e065c11e82bb0e8a1f24078814f02a2059c1e340f1871e08f415d87430f9e1bdc3a287c90e721b8c36581d3005203c40bd81a701a202944bd84cb0bda0c2c0d78033001a01ac219844b08923802185c5ed09963684018800d00d610cc22584491cd5069e66d81af1981065e6e98e45059603d40d782b9034e064a0aec1df00b60574889418582be05040c28ef51ab63e7c7e481d3071e08f415d87430e921f3c3d086f70e3e3fdc0cb8f31019e02941808e4f02c20c0472780f900b6053c0f6900d09b6156c803430181ea06ac0c9419780b6077c0b3814f002603c4180418582be05040c28ef11a9e074c1858f27077e101c724819702c23f4a0cbc0f9009a0efc02d814f01563f4c0cb8035006e3dac7f183432199101e0688159035649748e4430b861610160b38fd28617077c06e805b029e040c07c830b077a3f4c119856f071a0a841a5430b83be016c0a780f91c9200cc00980dd03a6065e06880750ab6155c7f38fed09b6029487386f5058e1f3404c86df00d611442278feb09763f8a0c2c15f02820c2c0c281970746) (q (ReplayFast.packedGroup 6 0x169215cc3430571091e232835d058e08ec02680c51f1a3b3c1a185a505720d3c04682af00ce01bc123803708961ab482985e904de00ac21243c98392031464d842d02b2055c70c855b1cd6133c209435382163b7a13cc279185a0b740bc835286bb072406a823d056e127c3a28ecf22e603dc2fe435382a210b2187c16f1c310aee085817f1dbd09e661682ab000e0e5c1ad82791a0a0aec71284651cfe055c11d835c857708f40ac8033078a08ec36f86e11dc645148dc8517009e09cc15b82bb058e02541c981a90eba04342cd80f306a509e61ad8c2d000e0b7413c8013009a013c8f483c902b2055c70c42798392035411e830f08ca09e427ac1571d9e13d42afc2a11d2113d61648035056e0dac3a2880d102a499c27f806a84f308f4150823b039203547c68e91093e0b1c04c84a3055e09e40378f8f08a2154c7c3449f856e0dac3a2880d102a499c27f806e861f072406a8075085a05640ab8e711c32016c187855b0b1a4bd473586df24ea11448cb442d85420f221adc2ab08b2001c0858d051dbe07841e5822b026a06a4712835b006639fc0aa80f3080b0f14370851702190fce8aa870087db13441f681ef20190fb626584d301860bec80743cd822e095401643178996134426784d31b1a36146c781ef00be0c5a1dac13f251606521b4c1c90e8e13ec10283bd07650c3e2658e7109a2134c7398e7503de0c5a16ec2ab16a505c6163809882172ff4085830f185a001c0b880ad01d6034411e9123205e37ac1658031056e0dac3a29285102a1bcc0358505264508fe0f083b682e708f48a28273069e0ec20b8c10b061e0344616823d000e05c416e815102e637ac1658031047d0b760f080d1047a0b4c6f581e1047a0f2c23282331b5607442e485c31c0e3824268880f220a0fca0bdc55f0bf105c6085830f185a05ec0a8817f02e105ee616823d061e001c0f082d3021605ec6f542d381a20b2c01882d282f707841e581c3045505c611e8deb1cb20b2c1e29315056d042e18780d1185a08f4003817107da042c71b8f3b08ca0b7474480ad0156074407b8405076a08f40bd83bd07710b760b88007185a08f418780d107da042c71b815108ca3a240e880f706d202fc0f78f5d080a01340688005000e0b742168099093e3d6c25e86ad0d42171c1e6812b08e615fa24fc0d1000a08f4268880f239a4a1440a82b705923c641a183cd0d5a07347a7803708a601aa216c23d058e024c15b836b101a197493384db09a23d548548f5a86d3119474480f703a20da4202c34f25b643aa1b4c4651d1201d40688369076b0b241da43cd879a1a841c6436983a208f44b482b702f60dac40683bd24ce0da405c83b085bb01340028095012e0b740b5410b81ea00cc0aa8e890ab6155c7aa8f5d03aa042a1f6c171061e3cec11d83b585423c6216ec34305720b7412386ac82e30c3c616800702e231940a880dd03c203441e58233045606ec1f6835b080a013c1da440581ba001401981550b92170c2e58ecf1da21ab40ea84d1039a3b0c8e6845307eb205403543b581ba001470c85c90b9639c435683b5094616cc00281d10b86172c73986ad09a212fc2c68e650f1a18ca1f6c3cb047a0fd40f080dd02a20f2c11581bb04661724068840501ea00cc0aa806b1936114c1f6845105923a442ad8f8687db08f44b482b706d61d1427a842f0cbe17c41f687ae880b034411e8e3f1ce20b2401a896906d601ac2f6865f0896114c2288e751cca39ac27883ef089105c60b8817f18c905c60b88c6484770344164823a82e303740f083cb045606ec0b883c887eb1b7c8a283f3a19209ca0b8c0dd02e208cc002819087930f241648c168793034411e823b056e38fc3a2881507890d6e1ad83b2876b0b7404c43ab81820ec21d4c1eb074f03e40a743a583a249821b5d179056d0da6265863d01860bec7af430f861e2d4a1b0c1d1027d0d6687588e309390c5e17d80c2861f0aac63243078bce109a17cc1c9035600cc14342c187de109a15cc04d026e04bc04a809d004e03843e9826e856703dc152c06705271b7c8aa85fc848f0f341d9423b847600d411fc2b7262a019a11bc03b04760876041923d056d0826075822c83ff0fd41f98692839b013c16e84bf013105c616e8171113e0c0c45d419783aa16320b8c04f05ba026431388d882cb0bec1dc413582e6062a052d2d300cd001e00480a5000e04d477a8fc91ffa08f41c7834f047d057e065803b059e45f209ac13518850506075852a826b001c11e8135001202941a781411b6a0b2c4a54141847a059415d82b7071e0b2c6f94135800e0024052834f02e204d40038009014a05047788fdb1a9e074c0af8f27077e101c724834f0b4a3a7c0268fdb01a23f4c2ab8fed032e09cc11c81a785423daa0cbc3bf0e7644148a284fb2532203c3a583a909a20a942cb8feb058e082407081a90129057e068815f080a03440af81df1fb6074c1a780090316392407a81a7032d071e2e185c91fda13447f541998a5e0d64296419783be062c724803301a209cc39b91050dce203c03584df085a156c7f3418b809a06ec183415f9fb6074c1a7800902863a7c3c3815102aa392402681bb060e0f2419d869d06d505060038135001202940a08c77047a0d3c87587370e76441440684fb25320aec15b838f0592341476f8ee301a2) (ReplayFast.packedGroup 6 0x211237cc6f91db11c1629784c48e0701d403b870102ba070a380c07500ee070237fc07500ee070a37ec0210162053c2bb883a8df706c40d58db68df3387c0d88dae8def06ac0d68d9c8deb165441846f39dee37940d78e52849737940d68f34849309241258692894308e425046f189b246ca376cf43035a3bfa371c22126a5076e0ed91cc8daf032c06a8cae849b08e412646d586fe1b4e090834c8da312942558df28d9f079c0cf46cd89661ab2365c0e903c6030a364ce5b08a63952024c04900e510ee267845106d210ea363c583090d1b1630f84888b8b491437741a7a4ae020a0b9c0c7006205cc2e2852b0352069a361c4df0dc119f6071817d00e519d62eb869b0d2519be05780ad0cad17c627485f08cdb38742a98e168c9f1e5c29086370c4119362b2856d0845192e06f80988c8f0ac431b8fde8c8b024c0e2463f85da0eea31ec11d068d18ce12d83448bf31ae435640fb81f6067a2f8c3f7089110a635286ac8843108400b84288bd3038404c45ad8d1e17aa2cdc5350a95163e134834a8abf10642a543658d3a0d9227ac2630699127e35d86ac893b10642f5449b8d3a05241b2446784460f7a232c6bd065a0f8a22bc6bd0d5910e6094854a885b17542e9802c882714d423542218a7611da109c2210426030a203c12b069510163ac872287e70c7c1ee43ed85e61e221ecc4d90b190f2603a80dd01850eae0288096874b190c4cf9352871f0e940e8838e874b0e9473d81d91e050e960eb81d303b63a020b9c0eb02e50e3e0ea81d31d7d0dae21b8369887201aa1aec35d19da076c67b435d83ae07646bb435b8362020a1acc045012d0d4e2d683178a7611aa187c1e50202067a17cc62f098d0b76082819e827b075c1a8813c857714ec2d3846a857303ec0ee81b5033d09c61388274856f024c0e042b38566134426d90568567417c2679058855f0fec1fc86928143028480a429f8352043a123c3d90d5908ee2718448846f08e4958870304e508761998344800300041538c6483db016c0f580c2838f07b40a741a380b6068a0d3c4a30109064e33e86750d59061606392a082e7171411841378d4615fa09ac38f03a6064a086c6270d59042e098813701fa0d12052c207010a46ec393408983fe109a037c10d0b1e1bba000c00118c901b646d82068003000462b400787e60432000c001000e30b403680d501123bc46da823d05960adc3a2881500de38942328e7f0556341401891b680df03540d8803900dd02260448c43047a2df401880a4811302241558d4e81df12ac0424089826a042c0b9810b005e054411e81c901aa07cc0a982ab1982336c16581ad046e00f415b8d2f1afa203494283430a92499c37981330112008401484a30846119c07783171b1504d609a810b02e70aac6608cf30072119466d4135847a0aac06a8cc1059606b40c282b6821708f405282ab1981029606a81ad00df0b2c10e406d985a0004003806d1de236d476f823d0596032c0f082b70e8a4a1440a86f300de3414018806700d64c8c1b581510a0a0b4c0758f0a80df0a7c24d8ee3035208da036c001000e042c6ed8f2701960aac6a7803100da029474f84651c9206bc2ab855b1fda3f9c0ea84db0b1a1bac03740a582a20f2c0f081d102aa39248cd8ddb00623fac052858d0dbe01ac225845308a23f8c7f3805507de152421184270c561312052c1e1188a132c0e384d1041e3fb2036c2ab1a9e00c406580670dc246ec0368e9f08ca39240d7806f81060b3c0d3406d8062019c36f91550749000600382ab08b200047cf8ef51f92356c0368f3102e604d48058173019e072403780670dc2145c0528ea708ca393c07a81ab021d029607b80a480df038411e802f006e400c25d8099058e0adc4b48745101a17b440a926708ae01bc218900682e705640ab8e4f08ca3a9a09ac0cf039201d409a8ea703d611947278033019e072417c8067077a1b7c11d80ad02e504d607b80a5006a0a847b7406d9dea3f2487981351d4e393c0aa803303a2091c07b8359069e0abc969806c855f0f2c0f0844b0756066613c8198851b138c295419981ba066213cc6770ce21ab2123c3cb01ba078403a900b0477034c03386df02e6163405c83ec80030aac22c800700023bc46a780d1047639242328e9f03a203dc09a8f27034e055c88e413583c204d211dcef101ea00cc11d8f2703560564202423b9de203d48798e9f03a2055414641858e8a0da48b9834f093900065ee824701c209e4616800705ba0614232800102ae08ec164855e847708f415b87450b260a848698e908003119402681c901c208ec00082c7013212ec2af823b01aa0acc1508f8080030354070823d056e0dac3a2880d0cba20548b9926700ce01bc2658001006e112c29684bb0bfa3b0a0c2c1c901aa038411e8075085a05640ab8e1900b607ac2ab855b1ce639ac26d82170bde061473a427985760d6a123cbdd04f203741a98c2d0556116400382dd048e05e415742b3806e0aca157c1510572326c1578139061d0abe0a880c51c3203dc15784d10c7d0ae605580ad080e0f141de81730dbd0abe7398293018a01bc22885531cd5091e0e480c5047a0f2423284f50792119402680c504760d7412382b9011a0a8411d8e91055e019c0378037089611447c08b8b1f0d0ae61638465015602b415c8e91257e)))) (q (q (ReplayFast.packedGroup 6 0x15242bf4601817202dc1a783b90c050ed6285850309fa11443cf86bd0cd2112c35587a5076a1ea430087a08f53160405b80a900ba016c02c8d391a8a339c2c38d4107d6121c03f92f5039634343d1c17f0465180629d858100b601643d185870c0233e43d48cf28f4702e405b805f00b601646ca85630bde1a7434c83b90c062092300c5810f02007c00787a30ad6109c30087ab03961ebc2f7885e8f5f01646c783eb10ce121a3d5c059110a17bc6b6817f1a3d1e8e2c08781016e02a402c82330f46347c68c87a987d61bc48e384868f471fdc10188428f43113422884fd0a0613dc3c080b7015201646b18d810f46161c2b584c104661f9442082031a290ed6225850b09fa1144226879f0d7a19a43d285810a061e0405b80a900ba016c02c8221076a358c69e8cef1a021e8c2b582330f510ed62c080b70152016c02c87a10a9215ac11983b519c6331c67080f50356072489943b5876a01643d48cfb1992072c0798153223d1ea605c80b700b203dc0e88c532242499c8f79141069e06541dc81f91a250ed602e805b00b2339c67e8ccf076a34323d2c0bb016e017402d8059003e16c46a28cf71b2a1e9468481d125ea49d49a986f11b191e9600d80b721851e7e226845109fa140c3c080bb016e01643cf8d631b021e8c2d880591b021e7429a87a508de1ab43c9c0bb003e1e4a3d2c58100b2017469e85871afa0fac243878523861bc485c8d828f470164226805b08a233bc225857f213605440bc8d150f06072c079813f0e16322c3d18581076a34042c38d7d07d6121a3d1c0bb016e16c23d0c01f001e1844213479f88961e5c356879d817602dc02c86a50b62117a3cdc799199632a40d68cc88f331e6465781af19f51e660d881ab19591e5e00f800f0c4e178c2124795816e02a40a882330ee501be03780848f27189c24547918efa35923bfc77f10450dae005800306d51e362298ec08f171fb43b385030c4e1f923c4c0591ac51e1e22981551d591e0e02f878308a2114c731478380be016466c844d19ad1dce02d80590ee51e062b488590c360e2442385090c2e21823bfc509104d1df6228845320391dee00f800f0bc6109a3bcc62d0d591d9e3f685090fe916268a492b0871316242b983890ecd1dce3b8877319a6016c02c877582a633aa3b9c05b0ee2016468847718ee2055c0ac8e128ee338bc0aa8e828edf33d40a98cdc871302ec05b85b107121a8c35280bb01521d8c3ab4389817602dc2d886a50ad20544054805f003e003c11986b90d5a1c6c1c48613084e1dbc8149021089e211a3b7c0591ad11db60aa8eb28ed3055c79f471b817602a438d476780b2117c2b986a3206a1d9605480bb0ec709e4297460380b6016467b83511aed16262c485770fda1fe42db87a520d61ac431d86170fe916262bb87f30c061fc2137c26f0d590f061e085890fb509be007801d0c5618bc137476181e6447a3afc15702b2386a3aec05f00b601647578d6502ae3ce23acc62d04d216b62d683448eaf016c02c8eb31ad2055c79e471d817602a438e4745a21a09d204fc0cd03aa06bc2c180ef013e1d121fac3f50f211d5602280db00e51d4684e84488e9713c42244749815e02b432d4497896a0fc424b474781d20f3c2e182308e8b03d40d781948e7f076440746498a7a0ffc349451d81fa005419a812e892312441a943b583a203dc0d5815307690c162f7861f047a085c13a89690e7e0c1428e86488e87024c31784c48427084c2e747418116070239ec5330e771a74349473986e21daa327c53b08d617c42b145858c9e161239ac1c1037e013404c4733866e046c1a545858b2a1612398c62f01260b8a397d0251ada113c816472d9a723e942278fa68e573e547d4861f1f591c6638c86f28e4f01d403c862d04d20b9238cc07500f20c7c38ac25b05bd1c4612d834c8de71bcc41d86f302c215bc30b8803107220cc05a80a70c3620b4297850900ea01e46f68fd505960b347fc829d1eed1bce388856f0e220e2c38c8161016a02cc05880791026200439386f311220eec44986570e2a2222393c85701021c9c15888888e4f01d403c8dd68e231c9c395888902ce21cc409807500ee0ac4388818d1002206c09581c28e572194393c56910b605842b9856908e602d4053852b109221442818c688e4b1414330472387d644c238ec66b0a5d183e305828288e701ec03a860f08e611b4261460f816a029c03d8075004a004430784270986131c38dc6710a5d183e05a80a700f601d4315860f0e091c6641485691041089e11383e28e2f41ac35947158742191a387c60905051c0e31286ac82c30e240b046f38c4e1bca1c5c07500ee0e2a37ec2cd0592377a37ccdcb05963db2379c07b00ea148c262438b844607020b3c07b00ee059a125c2b109023f6c74f83511f2d059e29a846e82c30df440d4125824a02cc05887030dfa0eec01080b1029e05842bb880100ea01dc3798ef702ba092a0b0c38b02c22002092c6fd0e060084058814f01660ec42bb880100ea01dc5ba8bd510ca206c0d78125173105860b381610df11bf637e80210162053c2bb870e8e2301e403b8bcc8c4718a4171439585620e5431185210ebd1c3e41483a111251c26384882b0736207a386c5d10d251bce03a80770de51be603a80770def1be437b8e31035e3702384c3990742) (q (ReplayFast.packedGroup 6 0x14225805f003e003c40c881d08a2203c40f881b8a92206a40fd0550b923d4a407c5cb0b8e203a40ec05f003e003c8288f590a92109c21185cb01e120663e5805f00b6006c00780cf103241448158ecd0a9205e40e5813302620d0c0d488111f1520663e5844b08a220642e38565000a02ec05c80a90036003c00e881d204605e409982790d5a0d0c29684bd0c5e3e146fe87df057e0a9c16782cd1f95207600287f09037109c07884229033033c02d801b001e415481a8ed50a9205e40e5830702623e440d4881180da4ac23e5c0050896017c02d801f001e1f2c2a48427084618ac35685cb0b8e170440781571d9a114476a480f9ec211447ac47cb80be016c407845120a23b042e187ca901f203c82a8ec50b86055c7a8480f8b7e172476381571ea520361b088038f0221fa3edcf8302ae1fca11bc6110a5d05961b0844b00be007c00781650fb639b43c18803046e214c2128505101908de401816500be016466c87db1cda395c3c1805b1c2e0bf41b080b7015208dc3f681571c6a0a84153822d046638f472681a9077a0f5c0af86ad097e367a11bc36102ca017c3ed8e6d1cae200c2b5815100be016466c80d30f06016c70b805d1c860bf4225801f001e0c1c21385df046e13fc406c61110f9200e0b2805f00b21f6c73687831cde0bf422585c1100615e43f8480380b2017c66c805b1c2e39bc2e18e3502ae395c3ffc6a30fed1f6e02f81651cde16fc1b0844b017602a4297861110f10e1e299854a82cb1f6c1b0844b0ffe059402c82fd0ec9059622880b70152017402d8e1b1cb6391c0b287ed02ae38e411983cb06ea39841a8882282cb1f341c382a702ca39423ffc44b0fb6113c22887fe9003181421347ff80b20bf42b287ff1cee39a42e387f08fff159402c82fd0b7e399c3bd85c10d591fc63bd86ac8fb7016459747c9854e33421b0c5b3089602ec05483610f921fc429747d5859e06223e4c2bd0cd91e761538d5c8cdb01645ab4361857a112c3c0805d00b60d843e486030faa1f6c227879d019e19b47db8ec50472055c95886df228a18e421882748f3b1e04301879d0ffe09e43f9c179016e02a43f947ff82f202ec05b80a90a5e1fce7a882a70f4608b40dd9005077a06a40af8dfa8fb705e405d80b70152017c3ed87f30a5e3d5c15387a3045a06ec80483bd0352057c70147f382f21e7405d80b70152017c3f8905b1eae08b43e781b50f26083a3f8c79d04f11f6e3ce87db04f2017c64947db8f0202ec054805f00b614bc76581570fed1f562258361057a1f5422782a10f3a02ec054805f0ec63e223eac7c908961e041b08603057a1f5415083608fab1e7405d80a90ec63e0a3e8c45704651f3e22b87a28f931f2402f8b9c8f930d8415e844b0f3a1d943e487cd854239023e4c7c90f0205941be881882cb017472380d10472016c70d80b70f4638e43af81cb0b4a4ac4906834f0dbe39848a2816504ea17bc73c47a3816e02a43d147c9854e39423dac71b0d590d8615e844b0f3a02ec05483610ec6396a1b0c2bd06c205d4225879d0f02017c2bf85490f671d943a3436188961e0402d836102a21d74227857f0a923ab40ab8f3686c31e041b087f68e8f40a4285c44f20410d8615e844b00ba15ac285844f0e8e3eac79e9021019e0c1c1b08f768e8f112c336c79d0ec90c1e00f800f060d142e3ce805f0eca40a215ec44b0f02017c02e8059003e003c28583b50cda35947d3877d057a395c2a4857f084e05442f3848d9ee60d8601a87b4857b19b402f83b500b23594815805b1d5e01747d385030a16142405b810902aa03cc24686df0dc21b9c8aa91bb0a2e459c09e9013057a37a43e487b303021d1c0db83611df11ece1da805900be19b46b2805b1d5e05543d947c980b6017c75780f300b2359401981550152003c7fa830d058e0a7c04a42bd80b2017c6b28033016e00740429323035206c41638f39057a1d1c7e882cb1fe9123602c805f1aca00cc02d848d1d5d01be0d8806e8f5f1ebc76e81af1b891ebe0d881ab1b651e9630884248cdb1e9422983b509fa140c285850908961e0402f805b0f5e054433687c90c063b043e5c1571e991f263ce8781016e02a402f805d00b6007c007822d046606d41eb83cb0f761ab43db84251d823ecc3e1d03b18a63c123ddc6ad0c56189442a466d8f5e05443d28453076a1424225879d0f0202dc054805f00b619b43e1823307ae1f240aa8ec10afe15143dd47c9876a1e943d7805b0cda1f0c05b8151015208cc1eb850908961e743c0805f0f0639bc2a6857f0f771eec3e3c5e30d5919b60ac81570cd91f0e02f805b1d0e055471a47bb8f3a1e0405b80a9003e003c11983d70a961ee635684250f6f189c44747af8f4a114c1da84fd0a16112c02f805b003e003c3d787b30ad61edc21387b88f6f1edc229805f00b61ee63c18ec102fe00cc07982a51e991ede3ce805f00ba016c0bf87b71d2e3c84721803301e60a923dbc5e70bbe017c02d82370cda3a3c01987b584724ac437084f904a108de11b805f0b1a1b7c95891c91c7908de0bf805f003600740eb81cb1e8a3c5c7ac85550a9a08dc349834f07660dfc19e47b38f021fda2afc5330abd1ebe3c087ab82f21fda3d4c5870b611e9602f83b500b22d3a1dac509076a1e0444747a18c3a0a842f68d2b0f3f08e410b460382f2) (ReplayFast.packedGroup 6 0x1144600458983b2100a286c165091a08dc286879f0b66136c22580590d46162466e84bb0a4617246548ccb0192223c3db8565060e33322c4c23702ca1234286879f0f72076426d82a70b121b6425d8ba28db3368c6cd85c90f9236622c4c4db09461ee40ec82a7018e1b642e482a10f7638b471d81570b111eee06380310f761f260ab881a8f77017471584031c511b6636c8e508f73128c02d8e1b097617246cb8e0b039e1ee41538e108f73016c02c8cc7018e00c402e8e0f08060a84706479f8a1a016417e844b0eca2e8a1eac3d50d591b66063803100ba391c20187cc8a1b059424684db046e112c02c84510f3e106428685b30b6a426c665450d80b2179c666805b198e0764251850d0db203643e4450d8a1a1ede02c805d199e08e402d8cc703b24bd428a85a3042e197405d80b900b217b431d865919bd1e7e2468451046e0164351816500b6331c0ec805d199e128c26d844b003e003c21387b70f721974286861d0bda0a843cf8ccc8f73016402d8cc703b20bf43dc87970f76332c06b86d98db2144a3ddc5650f9d1ee62b2887c8f6f08dc246805908a21a8c17e8165016e02a42d985b50a121edc665817f04661a861eb86ac891b08dc2258165016e02a402f8059003e003c219848d0d4239b435188310b6616d428485031c6a05fc11983d70f761ee2418c05f00b23364351805b1c2e076426880d300ba390c225801f001e473497a859315ee143c41884250946144c32e861d0bda0a8413a82391c7920c62f38e3d006a08e412846398c7238f23f4d2f50a2a167a3abc05f00b61a3434185628d43112c11b805f00b210cc2a4831b0d42218a246c44b091a017c02c8433101a20b2246c44b101a017c02c8433046e05942c880bb0152016c297852b095a123470b8e6b03b2135c3ab854508d615ac02f805b1c2e016466c84330f9e38d40ab87e90fda16543fc475780b2017c219848d0d46016402f8cd900b6385c05d80a90a5e15fc0a8881b0cf63932246c6030d420c6a11bc44b017602a400f800f091a20343ab8427046e20be02c81f1105b171c356482b8b8e0c6a3abc48d00b207c4225816500be016c2a48e571c26136c0ec87571c5e20a62e487648eaf016c709805919a602ec05481571036159497f8e4a891b017c02c848d0a92334c72b84511cb5123602c81f102ca112c02d848d09b620a472d8d691d66076418388271eee1d5c79e80cf0b1120a6246845100b22d12246c05903e2112c02f8e5720521234413c1750636172c34f857e891b016402f8d650eba123479c48258d22208e3428562903f02e405b86bf0771206e068858d223e1b7c87f4811817602e400f935922460022406c0bb015212e43cb852c8f97034402f805d1ec6374401a85c5859e1714991454d83960d442a647a58152112c05d852d003e003c3d2445f801e17a4218c6290d59100e11c82cf0312021c21886ef15ee09d21b0c05910220f1a0fdc0b900b2007416382bf03f632c41648cb483f70b2c1678d2282cb20340b2844b00b20d840fd85bf0b92171c6b58d1d00b2100c1538d5e8807016c02c8cf70396035402c845f017602a4201860184f214b2201c05908be0c6c6c086ad0946016402f8d89017200743fa862f097a363415f8cc509aa354c01e82cb031107ee1b0880d02ca112c02e805b00b2100c0fd845f1b2235ac6a28cf7089a133c6c0881f05421ab469986bf0b9608e43008d1d0396035c2a6d0fb04e507ee0b2880d06c2100c22580590b8617042a6844d03f605e42bc81f10fe2358a0fdc059003e003c3e581fb03e2206c6b147cb80ba016400f800f073a206c69e431b903e1ab20fdc0bb0172016400f801b001e00740fd8823104a152409986ad06864d64408831b058a002417087cb22320e8a412c059082a1ab2411c4cf0152016c02c800f103e33bc68a86a30396035c4108d4b060a1e84315862d0bca0264695803b19790c1602c830483f7016c02c81fb103e33bc68a81cb01ae1a8c375c4cf00b220846a5858d0dd6208c3d083058cce1e4c3398d831afa0c146ab4823817602a402c801f001e18ac31685e50132122c6958cbd1afa0b342538086904302e402c801d057e18b431487a0903f15243bd41fb80b207ec35648118176017402c801f26b2203e03084588f9701641e386ac8a9b0d8402c8165101a35a42b2854c8aab362c2548cc28a9b01640bc845b0b82006c00781330d5a0cfc2aa854d0d26177442e440386c2016402f8d650d4620342b2886286c320340b283610f96159420147f5817602a433884af0a59100e22784530806017c02d87f50b7e17248158ecd1eb205e40ab87e68feb017c02d801b001e1d1c82d8ecb02f2170c09981311eae0d0c0d480cf02ae072c4088f888f970014406816506c2112c02f880f0b7e17043e581790af21fc43fa448d8896033c02f805d08a23e9c183848c8f9720341b08165101e17042df80050896017c00f800f0f96206c3fac77d20411f2e0b2880d06c2203c2df85c30b82207c3e58565019e0014225805f00b6006c007813302620d0c0d486ad0ef620842288ec10fea3dfa410c0cf00b63b147c187f5839620423f2c0b90152003c00e862b0c4a18b43f287f501321f7c15f85051bf63f941668f82903f0014225805f003e003c40d8818903b3cf42288f3890333d342288f50901f))) (q (q (ReplayFast.packedGroup 6 0x4c42c881f30b4a1aac2e780b70c0612f425781c10576430a335c1f300b24bd436b80c9196d18e626d81f30b2249d421e85ed0739180e22580bb015214b4312885c8c03016c02c8cef089a33d22d2c1650b221d5c11b806306c21ab42e385a3003605e4007856502660d0c2f5885c8b4701643c18cdc86c3164402f805b227d09be351823700c601645a5816500c6010c150844d0192073c26d81f30b22112c02c82a704de0d846ae8d250b8e08e43569135073909be1f3844d0192136c0e781f30b22112c05d80b900b24bd493a843d0bda17bc1ce82e704de0b3c6988d350b2f19ac32c439d817602a435486ab0b9e09e4296862b0c390ace22580bb0152016c02c830119de32ac226803d019233d413c852d05420a9c2518ce5080633a2137c565100d010e031823702ca112c02f805d00b6016469f8d3919ce34f426d81d9089a350c2e485c71a1a016402e839d017602a435682790a5a0a8415384a3097a348469b8cb3008603543ea4063889602ec054805f00ba016c002806304de114c1598fa71d2e3ef43b285c90b8e3c840ab86ad04f214b415082a7094612f43e58f9c856700141598597105a165c22580050ec9165e159826f08a6018c002823702ca164422580b9016e017c02d90291cda3b2c0bc81d90d460a8415390090b2e15fc2a387570ac617ac34c869d0c3a115c3e783b91eae41141a885a48b2f034402d805f1d96001405c80b703223d5c2e781570b4a1afc906834f077241122a2c15700db01b4033431b893e1f3a159c26f08a6018c0b2844b00be0c6c2a282b3047a08e42cb82a11f11165e05d80b90152017c00e86710a5a0a8431782bf1ed1151602f805b1c2e39b43fa83d51cd638d426b82a10c710c6e137803708a6018c11b81650896017c02d87471d5e1fd41ea81d9204e1d7479c84d7019e453a169c56502610ace351817904de00dc229806302ca112c05d80a900be016c15082a705660b4c33887f50a5a128c31584bd0c3a17b418d8ea51e5e401c0ec80cf09ae085a18dc05f00b6034413a8737228a44148dd86df00ce0c6c747848d1b510c6e39f815709ae3d52169c6ab0b22017c02d8ecb20123d5c2e781d902ae1fb440d85970ff10ace137845300c6112c02f83d51f124024137845300b6018c02f844b07aa3b2c01b81650b2202ec00f80d105a60c6c2f682750e6e44148dd873f09ae0acc24584a3096e380c246c2cf010d0f562e4871a85a702e405b80a900be003c00e86710c4e18a4333879305a50c6e05d80b9016e02a402f801f001e007430e862b0c5a14b4245865505a70afc04c905720ba3fa41698e0284df018c11b816500be017402d901d1cc63b047d981d904de413c06984d106360f547a6848d21f609cc1a7835121e240ea246c05f00ba3ecc11c82a11efd0b4e30f82d287ab017c80e8e6302f2016c76081570db10c6e02f904f09a2034c0bc805b1d820c6c40c85b502ae1fb218dc05f00ba3ecc02d8ec1016e02a4119822d079606d43e1426f800a112c3b2823700c6017c02d8ec10b923d340ab901d0c02398a031c23700be016c227845107aa09bc03187470a8a3ab2031c31b04de171c2e4848d07aa0194031844f000a08dc0b285a3089e08dc13785c907aa055c5fa45a38946017402d8e951d0a073c35684bd1b4e0a841538e8d08063a8a137c3d502a21234228844f000a08dc225805b0c06168c13781570eca3b12137c0b701521d943f98f511f0608cc1eb834304dd180e002844b00be1eca1eac451089e059426d8237089602ec054805f0c0607641ea87470f3e14bc33d881b1fe51e7e2b886d887ab112c11b844f08a20f540bc85710b450f560b28237089e114430181d909b60f543cf881b054e40123cfc00504f1168e00287651ccd0f562258237089e114405d80a90db214bc7338237017602a422581650db214bc2c887570b460f5236cc56f0fed168e02f805b0d32158c2a385a28c07016c7568e150c031a8c3d545a382f21f9a2a2c1570a1b172479b448d88a2113c002823708960bf464443d58d461144227805b1d8a112c30e82a10bd61f6c3f2431b88a2113c11b8c8885fb02ec0548600846f112c00f800f0636108c2b5800f0896007c18d84250bc6179c11b86a300b2108c2a482fd0a8a12340b28591017602e4054805f00b615942b1852b0d321a742d1838d07aa184432c860319ba334466f850d0cbe220a301c4db00ba016c2288e1b1c8e39047288e7903b208e40688a5c8b4705942c8805f00b6112c00f800f0636108c2a285630d0a152421285e70695143602e8059199e17bc66f431b82ca164402f805b227e112c11b850d02f21524007801f084e05943518603091a0c6c41386d90f721e7c2d147b980b601640e781d919c51e7e2868549046e003c00f844b084e1a8c301831b0db21aec4158827091a181435780bb0172016432c879f0f6f17bc442479f9b26035c68f46af80ba01646a180d71a19168e35d85b30036003c099834309b602ec05c805d00b24bd428a85a30c0a19641b7881f110a1e7c2f786af1a751e7e02e805b00b2351c67c8d351a3e35e411c854c8db3123422882370a1a006c2a4800f02f204cc1a1844b02ca1a8c301882b09b6017402d86d9019e073c3f3806302ae3a6c7498239239a164c12846d9891a14342a4823708961a8c30188271056) (ReplayFast.packedGroup 6 0x2a4007822b045a025c25f907c8147016c02f8059086602ec05c801d035206dc73e81d3026a065474e8581092e0afc76482c705ae133487383bd0145151602d805f00ba3a5c02c843305423a3c11c817f016e02a400f800f07961514115834f035209cc39b91bb010636a405185e30b2f12fc2124083859e020a2a2c0b9016e0f2c1d8450f80da1a8c0bf87f689f703bc01d806d09f61a8c0bf850f0a2705543fb450f80be016c3c68eca89f7017c02c8433089608f218dc37d102d08f605d80a907aa17243e7852e841b02e4054801f001e1e5c198862f0c5a1092051c1910f4501b6036805f17f101b601d80ef0066112c02f805b019e056411e8545063601b405181cb1d5e3b2c752845309fa0f1476086e10dca1ba435184f909f6143c106851310fe15e43fb451380b6017c02e8e97003e003c18384231d1e128c11c85130606093a036c0ef0076056402f805b00da3b2c80480f30b2d01b6077803b02b2033c01984fd00d90c6e2a280ef019e00ec019805f00b6167c27e82a706363aba27ec5b309f90a1e0e582868b3f08f4077803b00b6017c76580f302b20a96067803305490a4e07982928a8b08f401d80b700be006c0d481ab0a8a067c7844545803606a405b803b01de114c0cf85448b2f0a4c1e24545835606a40ac80cf00be02a402d800f0f5e3be473e8f05012e072c25a8f07054e13347798515a2920f1218dc1cb0a8908f618d81cb00b6017c0e78ecd0b7e08f218dc31b04790d8692b83c4847b02ec054844b04790c6e077803b02b2033c019831b248a1ca218dc5b301de00ec0ac80cf040e017c01d80ef063606c402d8da901e601746e88de902b2033c019844b06c220346fb87f5054238040338dcd07d2128436f436180be0164219882c8637017c02c84330896117a077c05f00b210cc01d844b00b6359467880f301de345c0a981cb027e45cc394831b06c2361c2cb80c90a29165e2d9805900be016c67881cb02a610cc10381b10a2b117c65f43618b66016402f805b19e2072c0798153027e45cc39487130a2a10cc05b80a90036003c06b8207035206c40d58cbf1a06025c04a81a10c5e160435685c11b1213442cf431b80b2017c02d8cf1007635940778d17039603cc0a9813f22e61ca4225831b1b0e035c27e820703520d8227ec5b505790d8606b805900be016c67881cb01e6054c09f91730e5202dc00d911f09fa081c0cf81ab1a050c6e05d80a9047b08f429741658362059211ec05900be10cc13c4237847a137a0bcc03902cb032404240ef80be016402d8cf101e610cc22580ef0f460f5c0b287b51b0d05963d1805900be016c67883cb1ae2075c02e8d3f07a635641a880d923de016402f843309fa133427f8d8510fa1e4c18d40ef80be01642e4805b19e2170c6c481d91b0e13442e580f302ca088c02e8d3f0aca03bc68182a71ab2036462991ef219235c2077c05900be361c0d48433089606dc65f86ad007203343bd8d7b24d203ba0b2c17f00ba017c02c8d3f00b633c405b80a90036061c115822d1b120f4c1e585c91ab235c46c380d909a2314c0cf8d02813f010404f40a58362029201ec68d0a9500ee0b2803b007a112c1b0876480c70e1c2bf403d80c608dc02f8059007a35946b1844d1ad100f611b80630076059402f80590d4600f41ae81791b0e16d443f4179846e018c2d181790d46112c0b2859100be016c01d857f0a8e158c34c8597007a0d7402e80590cda11342da8d3d1b0617bc43d4597817602e432d454d8cd21ab21aec05f00b2345468d844d1a2d00f60b2859100b6018c02c82370b4605e405b803b015208cc1e5835d045a06ec0d483d3077a0a8401e84db03f6010c1374305889a350a137ccc3089a32f20fdcd57089a3572021c0cb03f6439a01ec05f00b2356465f815f1a5900ee031823702ca02e405b805f00b6016400e804304de153401d84331af6345c6788cd902fe17240ec8d870316134465f803d019a12ac1538d5903120b1c16582bf1a9900ee22580b700b6016426d83610b2e335c6778d1502f207642e481911afe062c2b78cbd019a1bac410803b1a9634ac18285e50f41165e02c85970b92180c1538d0e8c07165c2e486a30b8e0d8422585a58d5a0e7602c87b906c2136c2c882bb073a1fd436b85ed1a324754303459787ce11341b084db017602e405b80590b46180468d817903b206440c58cc3054e35742cb9275087a17b42f78d930cce19622cbc0cb25e915361378063046e017c02c8d651ac6344422685c91ad109be0218063046e0594225805f00b2073c13781f11aca358c26d844d07ce35a414c854d08be32e22a6c0c925e90a6602c805f1aca136c05d80b924ea10f42f685ef0b2e35b2137c04300c608dc0b2844b04de017c02c8d7b0a9a32fc01e80c90866073c0f985910b4a171c13c82990d59169602c805f197e35ec2e78d870d561afc35d84ab05421324153885510820b9c6ac83031009153602c805f00b633c421981f30b2202e405b845f0b9e361c35f84d101ae0a8469682390a9a0edc6b8445f8b8e0aec3564299817602e4054805f00b2007429684a30c5e12bc15f8d851a9a135c0c482cb059a356414c8d2c84df159413742bb8d5602ec05484bd08be14b2137c1650b2207cc03185a50d56173c02c82bb0c0612f41378ca8857705e40b2801b001e)) (q (ReplayFast.packedGroup 6 0xa9c7ad8f3307d61b0c1e2410f8472031c95886df228a12842178274810f03cc152406581aa447a021c03b021201943b9815100b207c4003844b00b6010c675845102861db2021c03b00ca0554021805900760424032877303e2001c2258789089a20a46b4404380b2019401d815502121dcc0a881f1089601740a18d69010e010c3ca85cb0d5a0834156404380ba0164032803b02aa34e422581f102a204243b981431ad2021c6938239039a007c007804303a610942f1810e80870ef402c80650076055422581f102a204243b981431ad2021c00384cf0b86088c6b5813503b232e40ed8247008635520edc5650ef5074e032803b02aa128c07981090ee6054400380b70152016411681a9021e12fc2598cb91ace033404283eb0869043e02c81f1021d050e05d80b701520f542e487d10a5d021e032803b0212112c18380870aca1e52043c00f0896007c032803b02aa179c21284a300b2050c65c80cd000e073407980b9003a0ef40e9862f09660afc6b3829d1a920fac0438d5505961d3418441d380b207c483e810f88ae017402c80650076055469c81090ee607c402d86ad07a2043a0a1c05d00b2019401d81551a7204243b9815103e2112c05b80a900b6050a0e6c05d00b2019401d81551a7204243b9815103e2112c05b80a900b600e4020803f1972358c6938143814607343568d690b9608cc1e886bd021f050c6b083510efd0196003803b00b601640328ceb01e6074c6b484cf0526076414f8d55049a08d402c8065089600ec02d8ceb01e6074c6b48007099e11346b1829303b20a64385851703b6017469c810f060e349c11c84df07d6359c25a8cb9019a447a087c05900b633ac07980b70152043c0d485650ad608b211ac05900ca112c01d805b19d603cc0e98d69000e133c2268d630526076414f8d5505321c2c28b81db03e202dc054801f001e108c21285e30bce091c693803f021e06a411a857904550a7e02c805b19d6036488f429383b6019402c800703a60a4c6b4429983b6019402c800703a635a401d805b19d603cc07782939ad6170c1da880283b7019402c81d31ad2001c267803b00b633ac0798d110396035c88d81da849b00fc14e8d2683b7016402d8ceb039647320e9c05900ca017469c800703b6358c1f381d30e26427c93a824d1a220a4c2df82991ad50a4e02c805b19d6072c003844b017602a402f852f0e3a19ec3978d5509ba0354963424d800e01646b183e700ba34e4225805f0b921c7439784dd08fd074e02c844b03a60164032803b00b633ac0798d11039604fa0edc05903e2112c05d80a903b61d8a043c05d00b234e405c801d2376137c11b82391a92349c15f82c705a2021c0658d54846300e40e58165019249a20edc7a5094600ec02c8065089607c40518cb90072016c67580f30b9234440ccc1cb02ca044688d86ee8147203405d80a9097614ac24f852c80cb019406780d1018e001c228805903e2112c0888ff91bba028c794411180ca033c0638007089e112c05d80a9022219ec296852f033212ec28641998b9236fa088c05903e2044433986790d59044602f800708a21d1c03280c71bda00ec02d8eb301e6033c40e805d1f5600cc02c81f1017202a414e8f77047201b425f82470662024c0c8823480db02a4007809903320b1c3838501049d019601d803300ce019401d800708a2016c75980f30dc2145c019811080cb0194036844b00b2074e0f8882882e740e4818861f1fad01b6036803b00b61b7c8aa800708a23cf475981cb252d01b602c803b0212016c0c0844b0dc246ec0038451006602ec054880d105e14ac25184bb02e601b42c883890fed05ce74181651b4901b601d86df22aa03cc0368f3f01df076409f406d852600ea032c6df22aa001c228844f0076016c8108ead01e601942e485fd1e6d0196003844f00ba3e9422890210dce459c36f9145089602ec05c80a900be016400e852f0e3a197433d872f1fe617bc186897b058e0afc7e74007889602ec054805f00b210cc077806d00ca001c3be90290b921d8a003c03b00b6017c0328eaf01de05540368033089605cc81480d3224a0194077803b00b6017c7578155089600cc03681732052034c00385c320560764268858c800f03bc032805f089600ec019806d00b63abc0aa81732052034c0e9902b03b2134400385151fe9001e03280ef0076016c02f8eaf02aa03cc225803300da05cc81480d303a640ac0ec84d103b602dc05483cf046206a409f80ef00ca017c01d803300b63abc0aa80f3000d076e02d805f1d5e01747d3901306a245b20e9c06500be112c077803b006601b402d8eaf02aa05cc81485910f020af443f417380b6017c7578059086602ec05b80a90b92028c295852f0e3a37a4256865d0cf640b4063902700ce3fd426c86df0dc21b9c2c691bb22ce0764188902b077a05ca0ccc0a9001e0a7c04b40a381760662032c44b09f600ec077806d054e00cc02f80590866016c0bf823d0542143c0aa80651d963a9474785451d72074c6d48135014606dc07a8e7c83a7016c02f805d02aa3a5c0bf803301520b3c0e981a9030e0934766859309a2076a0e9c2cf01061bbc2c9824c8147016c02f844b00b210cc11e8ecb02fe02a40078135036e028c73e871f222a074c8b392c709fe13341868ec9058e12d404c4135816e) (ReplayFast.packedGroup 6 0x112c020806502221ab43cb85e30c3901962b285cb08961fc2020c0430d460034002800700761fdc01fc01b089602ec054805d00b205546868d1b101a028c1538caf1a1e00e436b803f0a56128c020403f905a006e02c88110615003601d800d02a6035c0e58007099e1d82006c007099e114422580430036003401f800708a2016459c403f803e003c40887a3022200fc3e38424807f0f2c1e9881100ba01643568797097e18ac6598cb719761a8c30e80d903ae0d442f6851e801b006c00384510896010c01d800d0b96170c01f84cf00ba016435182a100ca1e5c25f85e3054e18746598cc5196232dc2f681d90472036410b406590221ab201fc5cb0896007c0078425008620443e3400d803e003c326845100b2003401f813c801b01642288caf096a34641f584bf00ba343422586a309ee03cc03287d30019019602c830b093e016402e8d0d0c3a17b415080651a15006e00380050076010c01c801b00de159406684cf08a2112c05b80a900ba016400f800f003a01f440887a3045a04441e981a90d5a1e5c3c585e3084a128c317808506521bbc8e186a30c3a17b41ba843d0efe0fac09d8d411ab6100c697407d88a2112c00f800f00fa10942f1810e80fb01642288d19094e01f427b844b098a1e5c153813f1a1d01be01d80070086001401c80bb003e4d6406480ef026a128c06684510d5a044415382a100b2343c02e8d0d00fa342c173806e827f114402c805d1a1a03343b38041808204f209ac0ef0192007c05d9359000e010c22886ad021e04461eb87a2821f003c225801f084a01f402c85e7054e342c1738d0f059e202c281880481df02ec00f84b30915032601d8007008600142b2801a80df0b3c3ef80418472123420186ef0276222a00dc0cd007201f4228844b00ba016400f800f0846128c00d8041060e01bc6868d0b019217041538d1d0b12343a064c01f01764d64366406f803e02ec9ac85cb0d99010622581368037112c3bd801f001e108c27b84c4800b001c01d8043000a0104077801b099e13dc0bf806f0d5e016402e817f1a1a072c0a8876080df15c4003803b0086001402080ef003605fc2b58577001a13f443f400d8896133c07980bb0172016468c83eb060e342c01f8239001a49d4378843d2526347a032c23904e1006e0bf815100b2019400d8d8b1a3613540e580c90ec1006e032844b02fe05440e684a3054e00e4079805d00b2006c68680c900dd006e01c807d089601640878d0f1a321b5c26a811103b207440eb8d1d19f6344c2df801b0eee1bc438e8d1e8037006c8dd808503521b3a088c10f007201f40798059003645b409a83512376344c04281a90d9e1e62087c03901e60662032c13f02fe0544079844b00b2043c0518cc1195e13541538065196d043e0bf80591a361e7402c8d8b09aa0544079806481df0104225801f001e03bc2b5842281df03bc02084b50946112c0878005008605fc003803b021202dc02c801b0222346c6878caf099e03640a181d903a2347467d8587038a06820a1c03900b20624167813c8223010425a84a30896043c0028151007603cc00380590222330c65b84cf00c904460e58151007603cc088410f895a0732020c10f02860102088c1b1022205e20a1c44b0fea007c05d9359015220b43b1413d8542342a020c007000a03bc021817f02a200ec07980b900ba016400e813d1a3235046be8d5b03960f9c02080d5026a46ec26f82370472353c69782bf058e0b541ad8cc080cb072c032413d800e010c09f8005021e03bc01d844b017602a409e81430a561c6c2634143827e05fc02c85bf0b8e15f40a181cb03b234720a1c6ad089601640a184a303a6343c1ce8d1c83a70fac26a8059046219ac31c8cc48287112c17e413f817202dc1bb8008827b112c05d80a9027a12f4356845f0cee14ba09ec44b017602a422f852a826b1c2c09f410f800e001402c80ef03f6010c0bf835d01aa072c0a8803b01e6043c09a84fd2596082a09ac06d02fe0d7406a81cb02a203cc05b8059003604d409e91730e5208140d481ab033e341a09ac05902fe0d740a88d75039603cc96581350409043e02c800501de001c0fd804302fe0d7406a81cb02a200ec05b801b021e113427e8143040e06a40d5819f1a01050e0e580f32595043e0bf835d077e01640878d74826b016400d81a903561b3c683410f877a02e405b8379076103be1538042810f364c2268d8280db017402c83051a790016021817f02a2001c01d844b000a113c0368087021e028c07782a71e5903be00280a301e602ec05483c50dbe45540778f530b7e1d8a087c08700da001c227803b0066010c0bf8151089601740878f1f1b760a840e680c71e1e128c15385c51e39043e02182a7010e01b4021817f000e00ec09a810f018e03446de410f8896073425684a302fe05440a1810e839b02ec054801f001e14ac2bc8422821f00cc0798dbd021e0a847884143806603cc1e286df0286371c15083eb094236e20a1c0f3078a1b7c8aa813d0dc246ec019801b021e02140d481af05423c4c3678ed6826b021c003844f007600cc021817f02a203cc6e1810f05423c52043c03b02a2021a036c0070076010c0bf8151010e113c228803301e6017c02e88191e4a01b46e482a1021e3c6a036c06d05423c6a036c05d1e4a00cc11c806d096a))))) (q (q (q (ReplayFast.packedGroup 6 0x3de430f8f74877f0df423243b586ee0d121d8c28b06cd0e761c083de8713149428c80c2839f0c240e7437f8d321a4c01fc5d7007d0de6206854a847b1af411e437784aa0984016436b8c4e13221b0c53d0ce90b5e38b87bc82e305c416b8ae686bb183c1564325864a19921adc5bd0af61eb21acc6310d590d4605f852a865314f4839431b860a16da186c37f0c790c262758642860f14f434943058ac21f1217ec5070a0629b2164c2c905e301440e142d78c6a2b8a16ac6ab07c50b46275848a859306fc0e180dd01310af630886c0857701d403d80a7016a1c12159c5d504ae17aa152c6370a610a7e05380b104661c020e7d0b10c86073c2b14299837e070c06e823283b3076426342938902161213ac3c10d6509c61f8848484df053c2b142518c2e0942135c04d01be0252128c6111331083634c8692826f190409b820c807718a401d424f841a1ec4127424d89c20932127c6410d6109362918642848f037404a423d865a0f7211bc69b06cd08d629185ce8463013c04e42178d321c32106c6410c41082e0278096840f0fdc274848a840b097c17041fb83fa07dc46841db8ad226620ecd35309c21322077c0ef121d075e20d843883a7001442741cf817e053a0e6c02700520b140609352834f079c1db41a18a7a00b20ccc52f01d703ac0e0419181d614ba0c4c64926a5043e18f810e82ff2ad431d8aae82f318dc3208a8082e318dc3208ae082cb18dc3208ab082bf14fc34941538d7a0c9c15083dc828702f4119413f8c6a2aca09ec39b145904ee18f82e680bb017454241378a421f643594135883a09ac2f5403b864e00ea088d13b05cd043e12f82e681df07e445c40d7a4921aca065c261079903260b3847281771bf437c40b981a610ea054c0d1215500e62668038803b07a400e40a586fa13d2051c6a5034a00a486d80bf26a6079c0044087823a1ce2042c2f10905020e7f48fe5089e3542037c5ef00dd01f611185ce80df0dac3a2406d89e6019e0f785b080cb01745418635150d017631d863714fd007e018801e80b7036c1ac40438a6a11da020c1e901f500fe2ec802c80771af433f403987d21294243401f818e069c033401d89d61ea200dc6510182194a007c23904e6094427c8736801b014404a40078bde09d2002c05b00b200141808043000e112c05b80a9003e003c00d801d0072338c0bf823d02221e8c116800d077a0f4c0d48ce905423394356815f0bc6165c655403980b60164180844b017602a400f800f08a200e4295800d1d16109408887c68073112c02d8059060202ec054876308a200e402d80590602003474584bf02221ab201cc44b00b6016418080bb01521d8c228805b016e02a47458dad02fe0a843d1822d054e3a4c1de81a902be3aa200ec01b00b6001402180070076112c01c803308a2056400e84a3007e01046d682a702ca0d84754404180b601641808764807f0074225805b00b20c0405d80a90ec6128c0ac80cf08a2016c05d80b7001a12d41538ecf1d5213541f583c50dbe162c2c68487039e16042d88ed4803b112c0ac80cf08a200cc02d80bb0152017400f800f0a56003474d84250bce0a9c7498ea904724ac437091bb09f2007412781711b5900e602c800500b62cca00ec1b10105006e00280070076112c00d801d089e00cc2df85c70b9216cc02d8059060202ec05486ad08be20347428ec71b4e033c0ac81cf0ce22584052401d8036016c02c80050602010c003882d0b9216fc02d805919ee1ee4671805d19ce0c04225880d05760aca00dc005000e112c00681db00b6001402c801b19ea010c1808007054e33a402e8ce70542339411c86ad01b2133c02c805b00ba339c2e586bb0b8233dc3dc913500b2016c02e8ce7017602e432c8a5d19f1006e2258007000a003402d80430076042405c805d003a00cc2288e9b0d46006c745875f019e1fdc2bc83071d2608e495886e109f2093c16382a71d520b2415f8ea080371a8c02d805d1d36007c00782a10b963a4c11c82a71d52034400d87970bc6109430e84a3097e17b46d682752476123200dc05b00b20c04356400d80b6180422784511d890016002803b001a010c084844b00ca00ec00d8155007d006e00680050076010c003844b00b201040a9801b0d4601bc01c85c90b8e16fc68e82a70b4a343a01cc059000e003401d8043000a01040a9806f06ba170c01c8d81089a364201cc03b000e010c002800d008201f40a9806f06ba172c03680f30aca006c05b80a900b2076426d86ad054e021c0fd869d010a09bc01c80cb24ce47bc8dd835101460c6c11540a3819602e405b80590352088c04182a1077234a2043c0a3000e0034036803b00860014020815300de0d742e1875700b21a8c02f805d010e17fc3db40a3817602e43338656810b02a400780990c5a217203ec15300de0d742e187570d46006c22580bb0172017c02e81910c4e18ac30e86990cae17fa037c1090896019635180628083003400280430076112c01f813702120e1a01fc0050db10036002804300761a8c00681530fed003601d8007008600140068041007e1ffa020c0430d46001401d85130896010c00d8041001a001400f800f00ca15944004065847a0a8402c8d31016e02a400f800f02221e8c11686ad054e0ef40d485e31aba057c21284bf19850106021801b0d46) (q (ReplayFast.packedGroup 6 0x3d223ac4750d611b761f783f90a9512d602986dc80a301441f884b508491ba63c890288827081c20946e5932e184c4ce44f389e6195a336c5d1093908d635d8234840b18b418f82048cd719ac57e8641160519ae31b863b15f118d65808b090c6a2c1a330c66d1ac1055e7a08eb702ae35b21afc1eb06be0e9a0cdc5af03350b5e16b8660880b015433540e981d208ca1c9c667055d0dce15682f785ee0a0a10ec373043906ce0c681f7073206cc20283928b731a7c35644d98c761362194c33306510c1633183050b711ade19583e289b31f0435b428782ae0a1a1cec6b90739125e3eb875b0725017e02f849687d313641f446e19afe129c6be46c7802a009c098458d80aa0222267c399074229021b4c44f06d1117626b86c68017002c267845c86d30da42c641a181fe068236cc62908511b5e21682690a211b3e7ad8f0b035a381a366c04d012d1b1623f84d10d250c9628283248d8700ac16146b59aaa3fe42298ff28d6305dc27e46af8706108a351c3ff0909127e313849e8cf711fc1a5441b8836152a1b8c59700a6167a1a4c33306e204841a4449b86660dc424d442f86660dc4217467984b61802334c62f05cd0db6199859706da20d41ee465592f225ac283895a8beb1aac1ee458b9d66396c0aa8d6888cf1afc233455181da4212296d21d076d144631685ea87230ac41c8426784ce04b41a5441d896a09c21cfc511083a0e7c1d088ae87d30fa436244dd8cd242e21fac03708a60fd213dc52d04f614ba005c45100150d5e1f683da84e717d432a416f82de053c2a8855d06ad000e2c5800304e511f623b9352887b0924162443781d2068a035c43d0bde11f2005c0d300d5001e2f784dd23862bdc21b800b000d10f62f783e709ba10f233bc5c30ac519d61a2876b00a604c209ec13d14a919ce4f18a57073228ba2a7c54f13860e844fc454f873e0e6c4d745178ab2153c34944fb89f624ec4a183a112a913ee27d89410732253a20ec511083a22fa288c5171159136e20184da87eb034c1fa85108a8b1294288861f0f1e322c2444511894a144228bc517115114ae2d883a3018513f6073854489430e7c250420d8a6608320b3c12b0dfd058608e86fe826718ac20c852a821f18b40874023816602c41dd81608033059c00c8075004a00840088023026213f409943a38d4a02d4058807b00ee0e8a311c07500f2188a336cf3502ae3aaa2f2c1551ca5135626a872287e71ebc2f2416182c20fca335c549084d0fce03a80790de60c7c1f986ab05c5199e01580290679194e12d8422807b106401e849c8ca300a42a0819f88de067c235464d85ca037c04b463984b60b82071c0e3009113862ff861c896312c407084e10a59063e14182ac81b303640c7423d86fa08f2310c0fd0059181e237804108d51486026809c890f121c0164045808a1482301c4d107e200221c8c3a1072118061b7821c8bfb124c200406f89ba01ba063c0c700d506c60d881af0356370a0d8cdb103623b6a2f2cd9f1c6a06b4711434386860f8a0cac2fb0cad04be013812e81ef03dc0ca45c784920afa051c0a305d5171605580bf0a59004e00985c4833f07a40cf45c5805210920ffc02b00520cf40ff42998532077c0df45c18d560b822dbc755055916d631482e08a23133428845a788fe00b408983468b4b04ac3b542d18d1a11dc23783ff05a1168e13185968b3f0db43b5459786da087202bc05709dd164e0ee819e8b1b135497b40f581ea07240ca43d187a21ab22c5c0d100d5162675a87691ad5161e69c85ef1ac90e96316803d0bd509363218627049a0e9217cc09305f101f635f807c826b18bc09a449d8c5612722bec5ef0de246f413b457b82c604022bcc055216a04c22a2c04700e5150e19b83468a7f165435a4531817a02fc32b4275873609d2295c07500f6131a292c5f104761302291c14b06cd121e23284868a43036c04c451f8cfa071228cd1410dc1145e1cd88a68a2b07bc1db4439883e10e20a1c0ad0285144e0ee90c289b7136c532450f8a7a1002286c01f1ac10c1e34e8306889709b422544fd838a070408b84fc8a03169c11043c78ee234443ba8cd2826f120409b4241878e090417a44ff882214dc2a5415f8d32057a27ec077005913be03d84ee89f70e7c1cd893889f3047411943d3833a0f4a238c6ad249e07021d1c20f08e10ba617482be872b19041ca435181560d42120c7fd0ea60b2c1d141e584820b0a080c1e50202053a27ac1e7218513be1f8802c89d30bcc16244d1a6b20022194c4d1090e0ca2272c2fb0cb5137e277844889b728fc1cc89ee89a30ccc39d44bb9aba401422790088967207468844ad85a211ba0cdc19b08ed02e601a80b8889741cc23f84ac8807100c22544ad822e0d1a250c39b134d125e1f7847e891b02b405583b6890f1a740af4483822e00b223fc335066e00b221cc4110871119619c846486af0d5c3494145828a06040a390c288e715742a88692828b05140c04465867600b222fc4e50a5510e6095843883c7078c14c444b94020e844e4443b8a0616f221cc73306960cd4016443582560d32219c69d0a7e0cec349442f8d3a42f2211c11d069910761cc88b688070e7c1cd89b681fb03f407f869287d702bc05f823283c7078c0df43d58d4640821e9c54308ed0f3614e8344878b12bc35643c19ece) (ReplayFast.packedGroup 6 0x5e454545f78562257a2e8c50315390646076819107c516de3be844d1ac5163e06091f286370c6c3324545868a0d1c029908689a7134c29744058bce1d9c1a2405580aa101401481308a7742940c841fb8eb215240fd42698eb209a40b5c16b0699122e18f84a104b6122c085405d80ba2a1a232c42d08ca1cf2256cfcd202a187c2fb901a824704cc20c853a822b14d425683f108dd00f6099803d093a0454091842c826b04d439382690eb20d140908544882f01e403a82e4826b09a4317834b026a1a3c526413584d21c9c1a5867b0d1e04d216ec2dd082d13fe31b872483f71c9c13481fb0b1e13fc20f847e8a8b103c23f441b88360d1a256c535095a010a29bc3b318c113c62e8820c88971c040b38411089511860948119085910e6302825f0c5a185421c4323864618a421c43a588c20ab2159c62d04be14441d282b30ba604a4377425984c6096221cc2e105ce11842db4267893a04cc3ad803c83f71ccc36b85110d1e099a077c63903f603bc528441b8d22106a205c1670815096621c816704b10de629b8378899b13342a2427389e209ca33ac3330ce9002e228800a86d300dc1b446d78e4e1b5a225c44b0ed118e64878899040624820b5c0550215037618f837d0e22096c306848b02160df4388812d063e05ac06e443982ce10e2245c04d008e1bac15640dd863e12841be825b086a04b424586eb24c6025c06e82d50c711c5634c868f0ea611fa048c62f04b61c4431983350db2042c048871385ce0c5417246d98e26074c18ac315058905ae12d816b24c6122a2a0c691067e1502245c63304b60ab43aa80730e2a02b436c40fb8c0e122c05f80fb0e7d161605985848ea711142ff469b86661a6c1b7828106ce052c1b083768bfb098402a834c8a830de420d44418e720ddc1a6441b866a1ce420d847e804f0e0c23f802684df14c4279826e84db175c22084090a8217f2013c5a7004e0ed212cc12b0cd2152c13682588c97175c28742d985b2192a36ac2610da903d677b90151ac2406479a8e530b0603d22dac6290ea616d229dc68d0eae10b2205c37d0815079e1cd81e7082f03ec1a3440b82561c041a38417081611fa241c76904c2095424143d3833614ec1e9826e8ed30d141a6812708fd120e241847f068d121e19a848684b3096429c46af84c61aba3b3c411066a1ce239dc53308d611bc39d85af05b91d9629883ba8ec703f4098476184c618023aec26504ae00b2383c62d0e0d1d6e2e985d50e71135e33784d68eaf04642a5475384160b8a38fc41f08590ca638f85d306511d3611d84c28e8f22644638081113910ce85b84328e8b092417047418a66158a39fc04309d6181a0cdc53b0335181e29a86068e771a9429a86928e7304b439c44d18a5a134239cc11b00591bbe08c802c800b0464002434984c20d2235bc53d06fd14fe11486b6892f023c212418d874214fc0c68496899f0784867822c89430df438842278d7e089a1ccc39913760e6426789f087331bbc1cc84a113991cde12482c28e5302045b346e18a660dfa255c0af017e08aa254c2a105bd129e25484a58956129c2528de68957407c2558dea8aab1b842aa84a509563302254cded205e12a4810470d8e1a070a27ac4f507c107fe0ff84248e370394039429982020a6225ec12b0989084e05880bd017e079c0f0871b042612f40e044878d8e0d2a002c005090d0c1e0028306896b001425a4253800a094a190c005064119ee002867a8daf001436b41a1800a0682109c005042500fe002803e86ff00141bf46c5800a1b12391c00522ed015e0028056885b0014216452b800a14aa2d3c0050b4d13be00284ee889700142254329800a0ca223fc00508fd10e60028438871300141c44465800a11921bbc00506ed1b2e00286ca879300141e440cb800a032a18ec00506391c7e00290728e3b001483a40c3800a030a016c005005914e600285388e37001405f85c504251c5e31785f88e2718bc04982e4876b00141da43c3878616f2386c5130389120e002812709051b863708cbc8e17113c7db470784d20b9a382c62b20f9166635f85988cd304ac3348406813f334c67f8cb91ac6359c04f8d6a88af189c22b46698d22152a0e9c0930cd100160e9800510c5074e2b3800503a51c06095854b0d220d1a002c6130c3600144254621843e1d02178c05505e1138614584e089a703041dd41af95b60ac451341ab835606bc0d68e3883572d7c0d58dc881b3134c06c458581620eda243c5390a950c1e18384868a332b7457a8af315e2161456340f581ea146438041c98392074474345e58bca3582042c0850ffa0d8a1cdc1e705b90dee05580bf0a5d07ae1bd839b1211016602c80470c4104160f5814e816f0b7408280b70ca211fa380c033019e4a7237ec2a3069919ae0a781df1e7903b6076852e8c6b19ac31a44c586de1daa006c4c5001a13020ecc0930c5e076237cc25f0a211bbe2508a0889cf092416f44d789ce14ba1bdc39b06f509762c184d70fd1094e129825d00590e6e1cd8915074223ba1cdc39b073223ea375c29124c60b7a190c315064214aa339c8951216080c48b435586aa0eca187c557061e08822a7c54f0ce51b66342868b0d2210f2082c1050349194624986508d631af436c4241a2720902329c3830ca516d619385b4818f00c406340f58356))) (q (ReplayFast.packedGroup 6 0xdf41a683450d220cdc844857f0242036406282ad07b609fc06940c586320a44279800a80c7041437940418082000c22b85330ad60df438c86ef0ab2018c08d80c5019e12d41a082ae818b111406241058c5e0aea020c00308ae010406ec0a9019f099c30e40418ad6000c1be87190dde018c08d812d08ae14cc1bf834101ba0104148827f0d32033c29d876c819f033c1af874101a707bc1dd40cf87b617d490984c880831a6438c85330ad60ab4005831904dd000e1be80410b2e0ccc34e80030aee15a4063c5450761000e02080030ec2187404dc7610b2e220434d40578c7e0e72020c05706fa010435c857700db0a7439f838080af0df402080030ad215dc243861306e60c7c31885f88083000c02b82ff06320cac036804101360a7438c837d069a0d1419a80070c3a16b4355857f0242169c22180c3042a0f7c1cb8abf0c6a1acc3ec86db0cc62aea04dc057053a14cc03680410be2015c18f832b01360c6438c80030a520df41a28685000e09cc2e3877d0c6a1b5c7bc8fd91bde0b3432a4041818e01b402b831f06560c6438c82ff00060df414e861d069a0d1438e8685066e0cd42e3857f024203642c880d309de01042838a89063629d2020c37d068a1a142bf834d01b213cc02090890a5205440b18635156e12cc36b8f791ada033c0e440d3869a1c741a2868501b20cd409085a70d1e034c28740d982c6158a069c4eb061216bc29540c780da015c001837d0a6615ac19583190e320a7430e834d068a101409686850d1e11fc28781cf092a0c3c06185af0e8101b602b800306fa01b438c8445018a0c6414e829104e60d341a28715024215fa062c5d9041a0cdc19a844080db000c036852906fa1814210877a80db015c14e837d000614a41a685490c0a1dea02bc00300ae01b404fc09f014a187204fc09f0153098c30e409f86fa0d14156833505ee42241ed406d8e32015c001852906fa01b41a68347014a09842108a7b08fe020e222850a80db1c64036805306820954037c1a106fe044c2bf406d8d320df41a282ad0d2209fc2fd908907b615fc0b1856303de12c202bc00306fa15ac03780a500da015c30e406da14a163c1ed4057869a098438c825505160d1c19b868f0d0a0d342b58715070e015c39d806d07b61d9c32b406d88fe0cdc082806c80df15ac001837d00de0cd41a082ad0106019617b80650505020e001806f06fa04b438c847f0a5218142228a7b0a92142a037c11b025a1c6486386e10c39000e30b80028067163c852839c80070cb40014031a1120d1c348868523cd002e34c803f0bfd001e2fe805e80070df400180070b2e0ccc0a48542800f1af41be83e3000615ac1ee81e10776163c17d81410cfe1894210837d00061af41f183dd044a163c0a081e107760bec33f862514f60bcc2da809b03ce19741de817502d200cc003820f013d001e103850a80071af41be83dd07c6078432e83bd0ece429411683c90282029c062857f0a6617341a785970b3e0dc4199869d0e7a09142a482b90236176421682d10d46176c1fd84310cb61ff42d883e505161554041800301a60f640ea80070016031c06c8dd480173e847cf8f93099a3e6a003cfb71f820da47de4003800e002c188874f102a2bdc001400b801640041fa9006801701bc00580311bc5001e0bc831101521d3c7f880071fd105e6805900506d24022041c179010611442298fe101524002041c083015212ea2aac555152d173635e837d0e7e0f8a2dfc09f006700cc63486b50d921e1c3ba409f813e31a2063c0c70dce459c18845438d3a0ec2242c15d0a86053a18ec6a521621a0434485bf2222158c08081c08327064c18e807c8827154c20941cf839e00a424245798a9215e218ec5ab0b520c721f9c3f30efe113c229904487e740fc6b78451207506c61f9879b089e06c45af85cd035a38820afc15f0d6e00b22e6ce33089e38d2036c6850e2a1114036874081c7038c2e644b18b2e0eea109c1ef0425106e0b3812b08350236263808d0a5d06661bd85290052124c258848f21860662283ca8914d2141c53a477f9ae211346ba46718bfa01ec1f886388a0b19c4469850511891df62538a9a8ef7142c53d43e7a466489a069cfbf1f723f147e18fc71f320f9c06984cc80cb1d9c1ed405d80ca017231cc47f0c7119c6281850911910dce35c860b06e50e061c086b907c51736850834c841319c42e682088eef0d1419a837287b33ba47738eed1dca133477541c9a562114436f902d1df2409c0e483d88eeb0344968831089173fd47f9844f1aa905e60bc848a812f18b404b476d8eda0f6a3b9c4c90c851dc6085834c8ecf02b43b3476d8b1e0dec867852e8ecf02f411647658c56103c2d6475b85da17141dd47599bb237e430f8dfe8eaf20b41c486308e0f138c0764097869a048409a870705c2025c056843c8917122c6a1470b85f61d92245cd3d089a34fa0bcc17908a611447d941798e163ef2019c03300622d7a032c06502f10dce1b983dc81ff122c04a813102160cdc07f90b7053a1a4c3a9c24107b91cfe26783dc8e4b142418d46e9809201cc096834c8a7f1afc29f45b78c6e0b5a285c6e90b6e142c6b446ef8a92106e206841a8daf40dc817861f1fa919ee34784008bb31a3c2eb85d90c731ce41a342b1942e0ac44ae462991ba2ba40fc893282f3) (q (ReplayFast.packedGroup 6 0x401280a7016a14bc020850b1099010634e828b02f60d9a000c00706e20ccc34e800306fa1694044859f022e04242cb8087069e120c34d83e5055e19240f2801b009e1ae41b6829d05160ebc1d6838106ce062c0f9821f036a0f4409c81a30aae015c31884cb09ee128c000805d1ff640b46b69025206603441b440018036122c397872d000205c41ad815b00821e1457b90eb04ee17bc7e840418e5e01046b18d4907d2359a020c17300c2034436f8197226e3be43788efa80030004020857d0f0a08047e84061830a1d642278e051c0211746d9404189120002003c00306fa001c111859908ce15c4020868b10120d142d5828500fa0c7440740418006001c1be84670b321afc1c5907d0326084c001837d000e166423382ed0ae20e2c241853f008200a429e80c3218e053c2d4844310450106001837d000e166423382ed0ae215941c584830a7e00a429e80c3029e16a4221807d0ac60e2439186830842143a003c37d0006001c345830d068e04ac2bf8345001f1a9c00781bb053a1d4a007c29d0701001e38c80070006194c003800306fa120c12d831f005610d40204007800e184c00380a500060df4003844b023a15fa003c0070c2e0df4001800f000e1af41f1821b00c215fc35e8701021a0b24304818315ea2bc44b68aef072a28b2030c37d00061af41f1821b025615fa003c00306fa001c1a381270256045c1a2800f0de6013c35c869507020f740448211043e06ec26985f90196015e32484c30c61013e30e86b70905001e00786f300060df4003821b023a108c0c083db038a051c2ab804f037e0eec23f8145015a0c5c2498098800f001c19a800f00060df402083410afe1ae41c083dd0422087c24284d314d62a8c55485090b16232a020c3730afd001e19a83370d0a003c379800306fa04ac38086710836001c16481010e8216440f490c306a60df437980030e02001c2b48a7b086a1a3c34284e1000615a41be8701083606541ed81f315ba01043d386db15e62a5c57a84ff15e1010621d85bb20c62a72007c29d001d00de2f28eaa801f0cb41be8003068a1bcc21a84230ed215fc19a82e905fe182c18c800f08561c1c00384430ab6196453581a9077a010401b8aa90a120f52020c967035e2b6c0b88fd8806f2aa428486650f7e1f142ce856108aa16f401b82871d65003e1be8003068a1a1421a8423069a15fc305869105fe003c0f9815d0ac61644020805d14e60c14536404195521c944ec8a2715b22b7c1d084d8801f0e741d4856303de015a001c37d001e1a2c1a2825b0005009e0ae867680070df400186bf001e1a2c1a2834707ce1d4c007837d0d160f32007c00f0b2e1a741be83330006009c1d88227066615942a24027801e000c1be85650ae21a7419985970a8a0a141b3400f86fa000c03182270d7e0f8c10c8485001e009c24f806104c60954130806d068e0684020820900060df411386bf07ba15bc2c78a7b0af2000c1be82270d7e0f8c1148565026203fc01490a30a1501b61be800300c6018413082630d7e0f8c114800f093e082c1138219090a009c1ee865d0ade0ef4348868506820e6c23f867714f60fbc1038209030e16fa031c32d001f003c12d800f00061afc1be86f300c6089c1f18219090a01b41a386910d0a0cdc33b856f04c60ddc222861c80db000c03186f3001e014c1be82270d7e0f8c10c84850ade098c12a81a10c3a010634c804080c70a74007c00306fa018418f800e80c31c641a286850d220d3435f83e30eee0574020c06f0ced003e001800f079e159418c86bf00821c143ad85cf0b5612c2020c003005f15bc555400f86320df41a6826b068a0cd417480030a7e1c6419b86850d221afc2d983df02ba0ae410c86770186111c19785f10886001c3a584df05061d4422084c3071e00bc02081730e561b5c1e084a512ae003c6eb8eef1fa6033412e400f801e0284166861f1bdd0106001856f156d000e1be81f1000500ce35286a90012180c3b9400d80121164120828500c1000e1be800d0aee1a542b480030b2e0ccc0634003801a185c1be800d0d2a1ae42bb8003008200cc0648491061e193c2d780570ece1b2c39f405780ae0e02019c37d001a1ae42b4857700061c5c019806d02d500ce1be800d00061c6434a86b90aee00cc0c8809b0ece133c1ee832b053a1b2c21b822d069a0d1486c806281371c6434a8381073a0c64195829d0c7e07b41a6834521b207bc031c69121fa130a020c60b001b000c22b8041001a1d8430e40418136003600684570005009e31186f2801b0104013809f0006018c006837d088a02a41a68347066e0dda054c00d004e0df4037c03100a60d0412a85f302bd00c62fd82ac804f0034020800306fa1c1c0378027069a0d1c9198337000e130c1fb8376804f000c020800d0e0e01bc013803080df004403a807b0de6130c39382c0806317c418c831f04d600c413182610582130c1bd832e806317c41be834500de001c3a6402786fa0f340068445008211fc36a857e801b000c020800d0d7a189c214837d077e08f40f0857f0062163c2d8400d80821c6400680030afe1b5401380a900df0df43b2861c801b1824020800306fa031412a826100de0d1c347847f04b6181434c829d09c2033c26b870b0cde17d400640cf8ca2181423d851880df0d0403740c58d32) (ReplayFast.packedGroup 6 0x156c1d3868b09b60fcc13c85c480331594006c003045e00340538585009200c400c8125016a02c411785b1006619842c4870910661bd441f40338fc21fbc3fd87e30fba06343f54031824a01d403b83c7073e1bdc3ee400d801a096c01886330d161a44342800701be0244294826902d6000c1d9822f0afe182c0198a6b00ae0e7c2828c7a8067156c00d85290766142c02e4031801a1c4431983350e721a2c12d86910d0a001c06f81fb0a9215a4319868b000629ec360861d20da111404f400d801a00c41a683470546098419b80410afe184c00183b3045e00cc05b8059012a48cc055866f01c2053c1e3839f008d0166020822f00c60f1c0a7837b00b1018e1d9822f073e1bdc44b40598082053c29880cd00b1017602e8399203501661d9822f0a9e011e07780a5155100ce2bf86130082000c1d98421013a00cc0688a6a806714a400183b3045e04042ad814f018a14c41cc860b0dee01743398f4a8063003401880470546042a018c00d0d8e15fc34a861300060ecc535803104c204c40d08029084e00cc135809521b202bc07084d10d8a142c03790b68067000c2bf861302621a5411780590ec6182c85b4031800601042bf8613006629ac3638695068a05ac0858691002e0134031806b00da158c11d8707006101b62a89085055a02b4307406b8c1603d2031c041076608bc29480e3019e015e1d9854f0cc100ce36380030a8a0e9c1a080bd015602a2006c003006608bc02b825504c6098431c8029001a0de404e861711ae018c1a8814f078e039c0244063800609841318255054608bc1e380290202155c063400d80ae095413086390052098c0198549001a480c04e80950136189c29384c1010642c4285400d8066000c117800d09fa09e402cc3b3056a028c18582f5035a07aa006c05704aa098431c82a30a920d0413180830a160fdc1fd800d0a2d015e00183b3006608bc1a683450e66042409685470a921a2c342833508fe184439b861700ae01243aa80e7015a02ac1b5814f05ba01b430487490506235c80b806307ee104c02c892d120e247447c88e90496246202cc06b0da20162035ca1313aa2a440d98a4480c73e8c809901b202201ac7b840598dda37c202bc3450d0a185c1a685490c220cd4347868b0a8e04b4001827900ae09ac04a82ad015a1c3a02bc3b3045e0dac03680ed0cc2235a019c0590546016412a82610c7200a429c8263000608bc019805706f20f1c04e80cb0b3613bc0cf405780b2098c02b86990141015e02c834104c6095413085390142176403140338c7200a41d9814f0ad203242ae80bf06f64364360927f068200cc02b86ac80b30d1434586910d0a1cdc347834d025a000c1d9805900921d5407380e50cde03fc24e86050c2618d4036904d1fbe02ec32a406d845e13ec201806c81ff19bc05082970e2901661a68549068a1a4434283350e66110434780030766016424e86050c2614a400d863501da03fc1cc8507202d03fe1d9822f02ae0e7c282904c81db0c3c2ad81cf0801016602c80838ad229ea02cc34d068a152402c80a1068a1a3c3458691000600c430584010a161b041e2852880b31a442a4868f00b2020c05040598a521c1c02c80ec8107152404140f5898617c428540e387660e6433088c081bf096c3048322800f01243aa80e5015a001a069c50b14d50346294822f078e033e1cf85050e8e37d2066c0bd01560cc2065c39f076608bc0d286f71131032631c8379013a14a4014814f0202071c05586e9018f156c1d9822f0ad229ec06284ef0a9e03d2062c3b3036207ac1f940c38662063a054c33106b902967958f4b0cbe3d22050c5690c39027e294850a813719441d1802c8007000c2ba800080cf019c0044099894e2a3a001c0030ada0002044c5671555019e00d829d03e901961d4858f00ce158a001c00304c60004032807d8c362aaa036c9330c521ca455040658ace0002031c1f10d25016624784008007000423c80010c3200041be83450c36165c30a833500060ab4306806508162aaa001c37d0b2e0c6400083450e32000c3b4832b0d0a186c30a868f0d2210fc236840100b201862478495039d016623d80c303361462001c0010c360df40008615069a000c0968aaa80070d3400085670215000600080028093012403980470699000634586a700020df48578347053642841a1400386fa000a007c6250bd5001e21e82de8007000400182a30b2d000e00380030002003c1518422801f1c6424180170002038c03980ad01560cac1dd83da800f0efc00090a10df9000e00180010e32431c13180a50d0a1a3c19a805902ee4284023876300e6104419582d50bd5000e00380010e32096c31984a10d0a1a3c023800f0005001e00082a3000d013e83185d115b9001e000834d068a011c342868f000e003e2bb85690ec5001e3798003868a00041a6804721420a5c154861d0e2a0f6c17d83bb015605dc039400186fa000c003859706e20004111838b0d7e166423383af075a003c354847101be0b6406183890b5201f2007c467075a0ebc2cc838b0b3e045c2cb907d0652064c16d853f018616a43ab807c8003001c001837d0b4a021c2cf85970002003c2bf40418c2e15fa000c0010c2e000c003808706fa16942bf4001800e19e400385a3000e1a74001837d0b4a0ccc1b885970112)))) (q (q (ReplayFast.packedGroup 6 0x1a2c3608358808b344c7a48f1301723d12015c02b14f500461d984db002100c6187855d0311007e05980b5003d00ae54b892515e625b452a88d703ee0c0c192400d9cba39842288cd4800f001c2b7800d04c60092006c00d000e00ac35d83450d161c0c21a8617155500ae003856f0056006c00183b3008d007e32b801e805f136c15a402b800e15bc30280258aca2aaa003c00d0006001c024401f80f20ecc44488131076224c44884db0c8d002e022851e800f001c00686170c22002c00f841b1555007e003800d0c22185c02e400b801a001c001801f0c32002c308861714f618241d9805d07e20fbc2108009086a09e4151802515ea2bbc3208af0804b411c82684511af1002e001861709b5001e003800d005600943618003076600c4005841b081e00ba005c00d0016185430d805c80ab2adc2fb8a18801700343808031000e00ac01286c30016000c1d980630c2600ba010c02102ca05fa018c00309b6184c2a7402584b61b62005c4450006003400f80070c16136c302860d14f60ecc018841b0c1a182c00b8029004a002c2bf828b084500c62eb850f0c1a005c014802503320fcc14b800a800f015421f800d003e01541f7844500060ecc1fc80630c2601842a780310012194c12d86330d0a001c30987010a52154c235805b14fa29cc53b8a6714f20a4c537405b80b62a94556863b1551018600680550062111400180630c2618c41d980090b710156001801f0766015430d860d008d015600183b300c2002400f800d00aa018c3098069084204ac34f871106b101a6030806b0c6601a2035c6910cf501a6006801f00aa018c3808613000600ac161806a80c7187412c86af0afd015630585d700aa18142108063051610d2030c0690c3600341f8870107fa000c036863304b61c44329868b0d0a001c29483fd07e2073c030819b07a60e9c19082ad0dd606ec28580e280db01a4309802b058600341f88701000601ae1d9854f005d01a61f883ff001a007c034861500b901a600184db076614a402a8635208e4134820844d0a0d018e00b8029004a002a02ec7011555015638086050d321384211857e803f0034001801f0093120c020c161053d007e006801f07de1c0402086170091010600f8445003500c603d83f70905007e00183b300820154004801f0c4e153200fc03100060ecc02a8009001a01040d486c120da1ab40788069003619bc26d806300ba106c25f84b9157601ac0a8863d023a108c19b86ff0e1a120c1368a7b05462b742848fdd1ffe37d46ba82cb003d01ae00680410836000c14f8483081215fa02ec00d00ba18f408e86910d1e1bfc200848280bb0034001829f0c96120a02ac04100aa185c006804100aa017431e868b09b90176006804100f6120c1f8870100aa18642bf4055801a000c03d8483092600a400d866f0a62017430580030766136c36080550d59017686184b7038213e438640558d160ad415183448083010430b80310083000c02080550766002426e405580ba15d4006805d08461abc02a856b0841018e177833080bb000c020800d053e120c02e863304b61a443478435080211b42bf405d80060ecc020800909ba006c30680030d820ecc0208009001a15fc12c83588083010430b80308083000c00680410c7a1a1408e86530d5e01ec24183f107fa005c27683b30aea29ec2a7805d07e617a40a081c480bb01140be816d037a00742b140558a5229ec151850a8083010430c860d00350106006807b09060fc4380857f008200c6305801a80432af409f8ab8801b0034010803100aa096c09a862d00b218cc19a86850d161a4418a809680b735e48208453209900c600685770061016632682e080af016c1d24021801a15c4010405584c21b4a017cc3b05622a9a010c0210aee0032010c02104c600c2010c00d0aea00bc01080498c222aaa010c02f001a0d340bb8345066a1a1434881210226000c1d984db00622aec024809b0c0a1d94010875101b1012629490170067418c2834031955600be2b5800c802308bc008402783f207dc529401181de2fc2006c00d0022185403e4021804216c485380c10185008605e80ab0185006646a81fd117900462b3800d801a0124038801905461dc2006c00d004e00440108003076602c4053822b05a600c2013c019001a009c134802e804f0064001800d0066009c1a6834704c609842b78057048e170c34883370b2611dc2e5868b0d5a1a142e484ab14f619dc02f805480af077c24240558766015426d805c80ab08c4318824d0131009e02b8003006612ac00c800d00aa098c38e834502161a1400b86050892009a02ac00d00660ae400c85012426172400183b314f6016426d805500bb130c85883f280b3003401982b9003214042e480030956484c2108643013100ce006856f00660d1c19b834d04aa0984016868f0d0a1a2c3488263003200340018a7b00ba156c0a780590842127c29884e080bb0f1c46b40598202156c0a78501080202ac04a80c5105a12bc0e740338066015e2b7800c8067000c1d980330c22181400d804789b618d480d40338032015400180190766003401980470d8e000c1d981010a8a155c1d380f9068208d405e80ab017e033409882bf01860ab400b86e309b612b45784033803229ec01980030766011e26d8661119900ce00183b30a8a) (q (ReplayFast.packedGroup 6 0x4409582508023004400e8029002e1ac435e8327013d007e231807301b6071200bc5330a9600741f7841106f2005c0148567002200042b480250c3a15ac08086990e8207a486281fe803b159c00885330a9615a42b2856b004a00b418f8037084a184412f85290c5a040400e801f036e00cc044804f809e019a01bc0110ace0004299854b0ad2107c4cc402d80220c7c00886450a66075c049862f00ee009439881d301420fb4016819d02a600dc0e68008806f159c049862f01421cc410f82c5039a030413d8742802315ac01281010ace004401285690ad6025c2b283b309b6318402580370c5e024c322805f02860444398404b8ad2159415e8778806f00941d985690ad6025c299854b0352159c163842500b2012c6f280370a1900462b4856b012e1594299854b0202005c1bc841107de028c0e283eb028605040ee867d0772004453d40a3836e1d541e38088814349ec173409f8a2613d204ec61d01371af42184059892e152a012c025005f15a40344025804a159401785690ef20dd415e402f804a18b42b4853304be00bc20f85650c221de42a5804d02761b02017c02f004a1cf42e9862d04be105c232814b06ca01643bc829104be175427485c0805f1a3c01786f9013900be04d833b00ea1a2c017809d8666076a04dc3390ad20ccc04d825f0666266204dc713004318b44cc401f8eaa00840394019803e0062008c4db0021026629a859b00a211ba04bc003071902260018088812b074407b40918006261a047c75521420702044c8a30c262292043c0031311021637286411345020e2e985ea80fb0fb4171406f8b0e35b2020c58126a5009631686890d021a1c34586a50c0a184412f801b00de0094004841d05ce0aa415381f0804b1a2c340802503ea14b41d98041054e48e203cc595054901c6001899a80df17ac354869280db000c3724015802a04ba02dc4a710ad015e001805a804f1814102810f063e097c013805680d70e441d080d680d3000c4cc405f838a017c0e140679c72346c0aa8e8a80c714f4287856309d616c2030c1ab1dc206ac37d8e2680bf0774074405d84a60b7a02cc69d00b1016e2b78565132100c638f803080b30cec291405592d622840fc88e8809304a4178854a806700cc57285d1151101160228072808f0a8409d404581ce42ea006c00d0e25010629680bf07660a042728107051e43bc0f8400d809a003201ac6870bd500c634684610a9500be20f841108c900ae1eb83cb00121de2013c205063e10e410d8357023d009618f81f480430394173401d8c5a0b9a008d013202e11446b0400d80b21b3405682c4800f022c0754003801a0dbc199800705021a641b180030b0a001c19980030d320dbc1408363046e0534296836102960ed2003c0070c260e1434a80110ad2000c2b780410906003419984c5043a15cc00e8017010e011c30b828b06ce0d8c0a6855b091a0edc060852f01a5007630b858d07e2019a008c0070aee009400880070d2a0e1401540118ad2001e00380490019001e00384bd0019001e001800d0cf20dbc1998011000e18440128347003a10bc24d802f04fa43641db401d801a0dbc34e802a800f00440068027025a1804145800d0d3a001c313833306de19e4001836306ce12342c2814d012a0114377852d0a3600c42634011801a19e4199836f003618d434e808500aa001c2b380dc800f00440038333003a180401a86970ec212f42b9856f0c2e0082023c289008e01ca010c28b06c60e5c5548aa3151a0bf401082d7155900d60088007003a1d8425e8aaa80570a2c02f401d80560044003805b0d2e00d400e805f0516087202dc011000e00d4024c761155500d600880070d3a00ac352833300b6009a015c011000e19e402480270a4200d40158011000e19e401385210092017434e833300be087433a854505120a14219824106c9017e00383330a8a0d9a02ac055189501762b4802b8022001c0018761005604f457a405b81f61924303404f8ebe1dba024c761001901163b5811b025a169434e833300060114206836b0c0202541458047891a0d8a022c333076900d6300802f84aa000c24d842f029209f41428289047e09040c084330d3a0ccc0018349093605242c28515060e068401683fb0ac5009e262800c804b1804006401d8006126c217827d0a2a069c110401186de00360068611000e007400383850006136c0088007070a000c1c18add14aa2a5c46b820307862aac281856714f500460068619000e000c0088383053e001c15080250a82101a00fc027003e080c4914025800e0e14012402b95e22a5c5778af5026e2b1a012c3830afd007e45e8027122500360018007070a136c1d9800d003618d4640400d8c0a0034003838501110036003800d003b0e14012400d800e0e14006861c8033006444d400d800e0aac003838500060e0c150800d0afe1b041d9801d005e41b200ec01f0a820d2c29983b3067e046c096801f09b60ad41bf400d800e0e141c1857f0a52001c14a82a1054e0e1400183830e6600ac008812b0cd2059c20386850d1e0d5453d84db001a017c209808f0e19003614c85ed0bfe1d04006866f0a62078c00e8233009e01146ba8f7d1f623ffc8248ebd208a03540e58035047203cc26a4011800e0e140018383002100ae00382a100060e141c1802b080e) (ReplayFast.packedGroup 5 0x2a7454a8079154100762948033003a40ba01bd025005640b2016cded1ff20b3c7bb401da06a160c77e4013926e00740094011889a0042015c44f0021007e2c086428027268c036898300d625fc4c180130c0a01a2009c01d1346268400d8c6f00260dd44c2400980122e0200bc4a308f6120400b8607003d00a62b58088803b268c00e89a0804f18ac20780828047159420c862b0be2110c04687d28043010c00b401f822a166a00ec6370dc9005e00189950ad2000c4c64013860609d2008c0910c26021a002c49d0832099412b80050eb900264c588eb010224da003c567004a14cc2b58011009215a400385650a96070c00f8093002e1a6400480970532078c0f8856300960fbc02c40098022001c0e18093004a002401380090022001c0df82110ace005c34c81c30116024c2b585330092152c00f85650ad2009402c801301321b740a787410626117c01d80890066162a004c5670002005c34c8011000e070c04981bf0a66152c024802521e21814028800903fd005e00880070386024c2b385330a9606fc2b48025022a09c400b801d21e20f5c01580090862187200ec0170022001c0e18093004a009c00385330ace004400b856b0092152c00f856903e2027200bc533000e152c00881c30126159c2b58049003e15942b48025012e0a640f181f10096016436e8825068e2662003c5650ace005c0958569004a001c1cb83b301360074317803313421b942db89a2800f15242b380110a66012400b812b023215a4012800701360074355831f07c206ec011802d004a14cc34c86e1067a199c124805c803b005c0088533009204ac08c8025004200a418f801c8053008c01f40218ace005c04d85490ad20094011802c803b00942998699041a0cf41218744800f15242b285670ad600442998049003a005c0958569004a025c26d90111ac22624229844f202e404c003828d09c615642a9839308fa0be200ed0a100e6036c0e040178ad200442b58567004a14cc2b28549002e025c26d8536802f1a9434386810c42023c00b80650012073c15b81d9042205740314017882a0bac35281a90856156c2a990b108d20c042d082f9012a0a34390845b00fe00e2008c569002204ac0dc8119025201dc2b58567004a14cc00e80170d3200fc014871b03e2083419e8243049200841724029804a00440dc81b5003a005c01483b3006e136c630403780ee00440948119007e1a6409581b9004a14cc106833d0486139a014c3db05aa01f200bc01700ee159c014802d85661872014c549002100762b58025012e00440dc831f095215ac0128097002206e418f81b507da0f843558046802f))) (q (q (ReplayFast.packedGroup 4 0x15ac00680530ace048c02282a103e2010c03880050516008c00d8635001f00dc03740098ad2159c0078565006614a40048119025600340098011007631ac2f082a30eba0094333851680230a84006400f8bce0032004c00d001e08c42b585690ace004c2b28529006600540008008801f097c006c611002e003c2b38569001a099c3158419007a19b424e802700e21a0c292806d0e82164400887d308f600fa008c0130ad2159c20c85650c5614940088071210a0384087802e8023025c11780191e6e3ce4008802b002a11d4688400d8aca15a40068013002e159c29480330ad6005604b822f00323cf2006c02900ae159c0a88569006614a40008017002a0024290862d001900260878008802f04ac2b48007002618140178070801f1524009815d01f2159c2b485650ad615ec2ab83a7004202ac05f80170d1e127400785110e6a007c00e851d067e0cf200bc03508e61774009812501f200d4239842d009a15ac1d385d50af6155c01080bf0ba6010439c80310ace15940ae84c706a218442b4806d0ace00cc47586cf002e00e2021c0130a661a6427880fd048a0d0419e402f80da25fc49b89a3130602140354013805e184c00940358d5200d201fc24f134500968108d69005640a2009c02f0c2200940018012807701d403d805a8073) (ReplayFast.packedGroup 3 0x142b580890a66152c2f185df083e159c2b2855f0c2200cc29480130002001c164800b0202116c00486a1009d000600285330a96178c2b485670aca157c30880330a520034155845b0d42159c002856b0ad2004c00685330a9615942af86110a5200cc2ef82ab08b60004044804f020211cc081816f01560eac03088ea801b15a4002856b011214cc2a585df0bce159c2b2855f0c2200cc294801300121d5423182a91e7a043c01680548013396c635858b1ad211cc0ac81030cd50016308856b001a001424c8009083215a42b385330bc20a8c15081f10a2e085c038801b0c6a0a2c00740058012106431581330ad2)) (q (ReplayFast.packedGroup 1 0x15a403485690ace00142b2855f0c2200cc29480130a66152c2b585e70bbe02240008015012e001c004875508c60aa40168f3d12d6080c4a940018ad2) (ReplayFast.packedGroup 0 0xa00040018613131d001600189910003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45662 : (runProg 6 (evenMask 217) (s45662,get4 s45662 0) p45662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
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
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 33] [57] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h23 h28 h30 h46 h54 h58 h61 h64 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s45662 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4116 u60 60),Z7705,(R u1 Z5 1)⟩,⟨Z776,(R (R Z5519 u60 60) u93 93),Z776,Z776⟩,⟨Z1706,(R u58 Z6329 58),Z1706,Z1706⟩,⟨(R u116 Z2693 116),Z7016,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z267,(R (R Z4688 u50 50) u60 60),Z267,Z267⟩,⟨(R u84 Z952 84),Z5699,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R u58 Z6597 58),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z7185,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4968 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,(R (R Z5868 u60 60) u127 127),Z1196,Z1196⟩,⟨Z2038,Z6771,Z2038,Z2038⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩,⟨⟨Z593,(R (R Z5332 u26 26) u93 93),Z593,Z593⟩,⟨Z1433,(R u58 Z6081 58),Z1433,Z1433⟩,⟨Z2295,Z6860,Z2295,Z2295⟩,⟨Z3661,Z7540,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4332 u42 42),(R Z7743 u28 28),(R u65 Z28 65)⟩,⟨Z799,(R (R Z5562 u93 93) u117 117),Z799,Z799⟩,⟨Z1759,Z6404,Z1759,Z1759⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7060,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4782 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5752 u60 60) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1923 u117 117),Z6672,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u108 Z3116 108),Z7233,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z480,(R Z5036 u50 50),Z480,Z480⟩,⟨(R u84 Z1220 84),(R u58 Z5922 58),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2069,Z6793,Z2069,Z2069⟩,⟨Z3449,Z7416,Z3449,Z3449⟩⟩,⟨⟨Z647,(R (R Z5415 u26 26) u60 60),Z647,Z647⟩,⟨Z1566,Z6148,Z1566,Z1566⟩,⟨Z2425,Z6895,Z2425,Z2425⟩,⟨Z3756,Z7587,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4426,Z7775,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R Z5597 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z6468,Z1794,Z1794⟩,⟨Z2836,Z7090,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),(R Z4839 u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5819 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1971 u110 110),Z6725,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3315 u127 127),Z7265,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R Z5221 u127 127),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1322,Z5984,Z1322,Z1322⟩,⟨(R u121 Z2126 121),Z6812,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3517,(R Z7452 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5436,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6216,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2486 108),Z6937,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3829,Z7618,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R Z4578 u42 42),Z7841,Z141⟩,⟨(R u84 Z904 84),(R (R Z5649 u117 117) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1851,(R Z6536 u28 28),Z1851,Z1851⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7140,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4925,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1124 u94 94),Z5844,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z6748,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3352,Z7302,Z3352,Z3352⟩⟩,⟨⟨Z575,Z5287,Z575,Z575⟩,⟨Z1388,Z6032,Z1388,Z1388⟩,⟨(R u107 Z2233 107),(R Z6839 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3608,Z7480,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),(R Z5493 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u94 94),Z6276,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 Z2590 116),Z6986,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3992,Z7660,Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4224,Z7713,(R u1 Z16 1)⟩,⟨Z782,(R (R Z5531 u93 93) u127 127),Z782,Z782⟩,⟨Z1739,Z6352,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7024,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z271 u5 5),(R (R Z4716 u60 60) u117 117),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u84 Z999 84),(R Z5705 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1894 u5 5),(R u58 Z6609 58),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u121 Z2959 121),Z7196,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R (R Z4978 u93 93) u127 127),Z440,Z440⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5872 u60 60) u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2047,Z6776,Z2047,Z2047⟩,⟨Z3422,Z7378,Z3422,Z3422⟩⟩,⟨⟨Z605,(R (R Z5361 u26 26) u60 60),Z605,Z605⟩,⟨(R u84 Z1438 84),Z6104,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2342 u110 110),Z6866,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3668,Z7547,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4364 u60 60),(R Z7749 u28 28),(R u65 Z32 65)⟩,⟨Z804,(R (R Z5568 u93 93) u117 117),Z804,Z804⟩,⟨Z1764,Z6420,Z1764,Z1764⟩,⟨(R u126 Z2813 126),Z7068,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4800,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5776 u42 42) u50 50),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,Z6713,Z1931,Z1931⟩,⟨(R u126 Z3197 126),Z7243,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,Z5048,Z484,Z484⟩,⟨Z1224,(R u58 Z5942 58),Z1224,Z1224⟩,⟨Z2077,Z6797,Z2077,Z2077⟩,⟨Z3471,(R Z7434 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z652,(R Z5420 u93 93),Z652,Z652⟩,⟨(R Z1578 u23 23),Z6168,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u107 Z2432 107),Z6910,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3762,(R Z7591 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4476 u42 42),Z7782,(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5627,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z6484,Z1814,Z1814⟩,⟨(R Z2848 u23 23),Z7112,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u7 Z336 7),Z4856,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R (R Z5827 u50 50) u127 127),Z1077,Z1077⟩,⟨(R Z1976 u110 110),Z6732,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3320,Z7272,Z3320,Z3320⟩⟩,⟨⟨(R u107 Z529 107),(R Z5227 u93 93),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1338 u122 122),Z5996,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 Z2177 108),(R Z6819 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3524,Z7456,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z5441 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z6240,Z1637,Z1637⟩,⟨(R u108 Z2498 108),Z6941,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3854,Z7637,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4630,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z908,(R Z5661 u60 60),Z908,Z908⟩,⟨(R u116 Z1856 116),(R u58 (R Z6549 u28 28) 58),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2909 116),Z7149,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4935 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R (R Z5852 u60 60) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3359,Z7326,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z579 108),Z5293,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1392,Z6044,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6843 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3613,Z7505,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R Z5502 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z6300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z6994 u28 28),Z2605,Z2605⟩,⟨Z4018,Z7668,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4244,(R Z7733 u28 28),(R u65 Z20 65)⟩,⟨Z787,(R Z5539 u93 93),Z787,Z787⟩,⟨Z1746,Z6368,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7042,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z292,(R Z4724 u60 60),Z292,Z292⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5730 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1899,Z6632,Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z7209,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4987 u117 117),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R (R Z1207 u20 20) u23 23),(R u58 Z5890 58),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2053,(R Z6783 u28 28),Z2053,Z2053⟩,⟨Z3428,Z7400,Z3428,Z3428⟩⟩,⟨⟨Z618,(R (R (R Z5380 u26 26) u42 42) u60 60),Z618,Z618⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6120,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3691,Z7558,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4392 u93 93),(R Z7756 u28 28),(R u1 Z36 1)⟩,⟨Z808,(R (R Z5577 u93 93) u117 117),Z808,Z808⟩,⟨Z1771,Z6432,Z1771,Z1771⟩,⟨(R Z2821 u117 117),Z7073,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4814 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1032,(R Z5780 u42 42),Z1032,Z1032⟩,⟨Z1954,Z6717,Z1954,Z1954⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z7251 u28 28),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z488,(R Z5055 u127 127),Z488,Z488⟩,⟨Z1232,Z5960,Z1232,Z1232⟩,⟨Z2082,Z6801,Z2082,Z2082⟩,⟨Z3491,Z7438,Z3491,Z3491⟩⟩,⟨⟨Z663,(R Z5426 u93 93),Z663,Z663⟩,⟨(R Z1600 u93 93),Z6184,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2451 u127 127),Z6924,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3803,Z7600,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4516 u42 42),Z7800,(R u65 Z68 65)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z5632 u50 50),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1825,Z6500,Z1825,Z1825⟩,⟨(R (R Z2872 u117 117) u127 127),Z7123,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4883 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R Z5832 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6737,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3324,Z7280,Z3324,Z3324⟩⟩,⟨⟨Z546,(R Z5243 u117 117),Z546,Z546⟩,⟨Z1358,Z6004,Z1358,Z1358⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6824,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3548,Z7463,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),Z5459,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,Z6252,Z1642,Z1642⟩,⟨(R u121 Z2535 121),Z6964,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3875,(R Z7645 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4640,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z917,(R Z5686 u127 127),Z917,Z917⟩,⟨(R u116 Z1860 116),(R Z6568 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2916 116),Z7158,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z387,Z4955,Z387,Z387⟩,⟨(R u71 Z1167 71),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3376,Z7337,Z3376,Z3376⟩⟩,⟨⟨Z583,Z5304,Z583,Z583⟩,⟨Z1423,Z6060,Z1423,Z1423⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6849,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3623,(R Z7522 u28 28),Z3623,Z3623⟩⟩,⟨⟨Z754,(R Z5509 u93 93),Z754,Z754⟩,⟨(R u65 Z1692 65),(R u58 Z6313 58),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7001,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨(R Z4026 u50 50),Z7681,(R Z4026 u50 50),(R Z4026 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4306 u26 26) u60 60),(R Z7738 u28 28),(R u65 Z24 65)⟩,⟨Z794,(R (R (R Z5549 u42 42) u60 60) u93 93),Z794,Z794⟩,⟨Z1755,Z6380,Z1755,Z1755⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7047,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z296,(R Z4745 u50 50),Z296,Z296⟩,⟨(R u84 Z1007 84),(R Z5746 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z6652,Z1919,Z1919⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7221,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z473,(R Z5010 u60 60),Z473,Z473⟩,⟨(R u84 Z1213 84),(R u58 Z5906 58),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,Z6787,Z2058,Z2058⟩,⟨Z3443,Z7405,Z3443,Z3443⟩⟩,⟨⟨(R Z625 u5 5),(R (R (R Z5406 u26 26) u50 50) u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1554,(R u58 Z6133 58),Z1554,Z1554⟩,⟨Z2411,Z6886,Z2411,Z2411⟩,⟨Z3752,Z7575,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u93 93),(R Z7767 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5582 u60 60) u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z6456 u28 28),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2828,Z7077,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z328 71),(R Z4832 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R (R Z5785 u42 42) u117 117) u127 127),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1962,(R Z6721 u28 28),Z1962,Z1962⟩,⟨(R u126 Z3303 126),Z7258,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z5208 u93 93),Z493,Z493⟩,⟨(R u121 Z1276 121),(R u58 Z5969 58),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R Z6808 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3501,(R Z7446 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R Z5430 u93 93) u127 127),Z683,Z683⟩,⟨(R Z1604 u127 127),Z6200,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6932,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3824,Z7609,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4562 u42 42),Z7820,(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R Z5643 u117 117),Z899,Z899⟩,⟨(R u108 Z1846 108),Z6512,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2876 u127 127),(R Z7131 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4898 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,(R Z5838 u50 50),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3328,Z7298,Z3328,Z3328⟩⟩,⟨⟨Z557,Z5260,Z557,Z557⟩,⟨Z1372,Z6012,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6832,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3589,Z7471,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R Z5466 u42 42),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,Z6264,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6974,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3884,(R Z7651 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4650 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z5695 u50 50),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6580,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2922 116),Z7166,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4964 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5864 u60 60) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,Z6763,Z2031,Z2031⟩,⟨Z3385,(R Z7355 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u108 Z588 108),(R Z5310 u60 60),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1428 84),Z6072,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2281 108),Z6855,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3645,(R Z7530 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z771,(R (R Z5515 u50 50) u93 93),Z771,Z771⟩,⟨(R u65 Z1700 65),(R u58 Z6321 58),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),Z7010,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R Z4046 u127 127),(R Z7692 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4200 u93 93),Z7706,(R u1 Z6 1)⟩,⟨Z777,(R (R Z5520 u93 93) u127 127),Z777,Z777⟩,⟨Z1712,Z6332,Z1712,Z1712⟩,⟨(R u116 Z2694 116),Z7017,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z268 u5 5),Z4698,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z969,(R Z5701 u127 127),Z969,Z969⟩,⟨Z1885,Z6600,Z1885,Z1885⟩,⟨(R u121 Z2955 121),(R Z7192 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4971 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,(R (R Z5869 u60 60) u117 117),Z1197,Z1197⟩,⟨Z2041,Z6772,Z2041,Z2041⟩,⟨Z3413,Z7367,Z3413,Z3413⟩⟩,⟨⟨Z599,(R (R (R Z5338 u26 26) u60 60) u93 93),Z599,Z599⟩,⟨(R u84 Z1434 84),Z6084,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2310,Z6862,Z2310,Z2310⟩,⟨Z3663,Z7541,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4342,(R Z7745 u28 28),(R u65 Z29 65)⟩,⟨Z800,(R Z5563 u93 93),Z800,Z800⟩,⟨Z1760,Z6408,Z1760,Z1760⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z7061,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4793 u26 26) u50 50),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5768 u42 42) u50 50),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1924,Z6680,Z1924,Z1924⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7240,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z481,(R Z5040 u60 60),Z481,Z481⟩,⟨(R u84 Z1221 84),(R u58 Z5926 58),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2070,Z6794,Z2070,Z2070⟩,⟨Z3451,Z7417,Z3451,Z3451⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5417 u26 26) u60 60) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1569,(R u58 Z6149 58),Z1569,Z1569⟩,⟨(R Z2426 u43 43),Z6896,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3757,(R Z7588 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4462 u60 60),Z7776,(R u1 Z45 1)⟩,⟨(R u65 Z845 65),Z5601,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1802 107),(R u58 Z6469 58),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2837,Z7100,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z333 71),(R Z4848 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5820,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1972 u110 110),Z6726,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z5222 u93 93),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1328,Z5988,Z1328,Z1328⟩,⟨(R u121 Z2128 121),Z6813,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3519,Z7453,Z3519,Z3519⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5437 u50 50),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z6938,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3830,Z7620,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4582 u42 42) u60 60),Z156,Z156⟩,⟨(R u84 Z905 84),(R Z5651 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6544 u28 28),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7145,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4929,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u94 94),(R Z5846 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z6749,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3353,Z7314,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z576 108),(R Z5288 u117 117),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1389,Z6036,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z6840 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3609,Z7494,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5498 u50 50) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u94 94),Z6284,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 Z2598 116),Z6991,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨(R Z3996 u93 93),Z7661,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4226,Z7718,(R u1 Z17 1)⟩,⟨Z783,(R Z5534 u93 93),Z783,Z783⟩,⟨Z1740,Z6356,Z1740,Z1740⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7038,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z287,(R (R Z4718 u117 117) u127 127),Z287,Z287⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5706 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1895 u5 5),Z6612,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u121 Z2960 121),Z7197,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z441,Z4979,Z441,Z441⟩,⟨(R (R Z1204 u20 20) u23 23),(R u58 Z5874 58),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2048,Z6779,Z2048,Z2048⟩,⟨Z3424,Z7383,Z3424,Z3424⟩⟩,⟨⟨Z606,(R (R Z5371 u26 26) u60 60),Z606,Z606⟩,⟨Z1439,Z6108,Z1439,Z1439⟩,⟨(R Z2344 u110 110),Z6869,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3670,Z7549,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4368 u127 127),(R Z7751 u28 28),(R u65 Z33 65)⟩,⟨Z805,(R (R Z5571 u93 93) u127 127),Z805,Z805⟩,⟨Z1765,Z6424,Z1765,Z1765⟩,⟨(R u126 Z2815 126),Z7069,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4801,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1937,Z6714,Z1937,Z1937⟩,⟨(R u126 Z3201 126),(R Z7248 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z485,(R Z5050 u127 127),Z485,Z485⟩,⟨(R u84 Z1225 84),(R u58 Z5950 58),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2078,Z6798,Z2078,Z2078⟩,⟨Z3472,Z7435,Z3472,Z3472⟩⟩,⟨⟨Z653,(R Z5423 u93 93),Z653,Z653⟩,⟨(R Z1579 u23 23),Z6172,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u107 Z2434 107),Z6911,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3763,(R Z7592 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4490 u50 50),Z7784,(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5628 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R u58 Z6489 58),Z1818,Z1818⟩,⟨(R Z2849 u23 23),(R Z7118 u28 28),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4862 u42 42) u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z5828 u117 117),Z1079,Z1079⟩,⟨Z1977,Z6733,Z1977,Z1977⟩,⟨Z3321,Z7273,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z535 107),(R Z5230 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1339 u94 94) u122 122),(R u58 Z5997 58),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6821,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3545,Z7460,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R Z5442 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z6244,Z1638,Z1638⟩,⟨(R u108 Z2499 108),Z6950,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3861,Z7640,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4632,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z909,(R (R Z5666 u42 42) u50 50),Z909,Z909⟩,⟨Z1857,(R Z6552 u28 28),Z1857,Z1857⟩,⟨(R u116 Z2910 116),Z7152,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4950 u26 26) u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R (R Z5853 u50 50) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z6754 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3372,Z7327,Z3372,Z3372⟩⟩,⟨⟨Z580,(R Z5296 u60 60),Z580,Z580⟩,⟨Z1393,Z6048,Z1393,Z1393⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3618,Z7506,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5505 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z6304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2611 u122 122),(R Z6995 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z4020,Z7673,Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4248 u60 60),(R Z7734 u28 28),(R u65 Z21 65)⟩,⟨Z788,(R (R Z5540 u60 60) u93 93),Z788,Z788⟩,⟨Z1749,Z6372,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7043 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z293,(R (R Z4732 u60 60) u127 127),Z293,Z293⟩,⟨(R u84 Z1004 84),(R Z5731 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,(R u58 Z6633 58),Z1902,Z1902⟩,⟨(R (R u121 Z2964 121) u122 122),Z7210,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z469,(R Z4989 u60 60),Z469,Z469⟩,⟨(R Z1208 u20 20),(R u58 Z5894 58),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2054,Z6784,Z2054,Z2054⟩,⟨Z3430,Z7402,Z3430,Z3430⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5393 u26 26) u117 117),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6124,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2403,Z6877,Z2403,Z2403⟩,⟨Z3694,Z7567,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4396 u93 93),(R Z7758 u28 28),(R u1 Z37 1)⟩,⟨Z809,(R Z5578 u93 93),Z809,Z809⟩,⟨Z1777,Z6440,Z1777,Z1777⟩,⟨Z2825,Z7074,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R Z4818 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1041,(R (R Z5782 u42 42) u127 127),Z1041,Z1041⟩,⟨Z1956,Z6718,Z1956,Z1956⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z7252 u28 28),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z490,(R (R Z5056 u60 60) u127 127),Z490,Z490⟩,⟨(R u121 Z1265 121),(R u58 Z5961 58),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6803,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3495,Z7439,Z3495,Z3495⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5427 u93 93) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6188,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,⟨Z3806,Z7605,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4526,Z7803,(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z5636 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,Z6504,Z1831,Z1831⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7128 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4886,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1105,(R (R Z5833 u60 60) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z6738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3325,Z7282,Z3325,Z3325⟩⟩,⟨⟨Z547,(R Z5245 u60 60),Z547,Z547⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u58 Z6005 58),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6826,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3550,Z7465,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R Z5460 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R Z6256 u28 28),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3880,(R Z7646 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z189,(R Z4644 u60 60),Z189,Z189⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5687 u50 50),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6572,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2917 116),Z7160,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4958,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5860 u50 50) u60 60),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z6758,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3378,Z7346,Z3378,Z3378⟩⟩,⟨⟨Z584,(R Z5306 u127 127),Z584,Z584⟩,⟨Z1424,(R Z6064 u28 28),Z1424,Z1424⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6850,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3635,(R Z7524 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z758,(R Z5510 u93 93),Z758,Z758⟩,⟨(R u65 Z1694 65),Z6316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),Z7003,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4030,(R Z7689 u28 28),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4308 u26 26) u60 60),(R Z7740 u28 28),(R u65 Z25 65)⟩,⟨Z796,(R Z5559 u93 93),Z796,Z796⟩,⟨Z1756,Z6384,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7048,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z297,(R Z4749 u60 60),Z297,Z297⟩,⟨(R u84 Z1008 84),(R (R Z5748 u60 60) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u117 117),(R u58 Z6653 58),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3059 121),Z7222,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z476,Z5031,Z476,Z476⟩,⟨(R u84 Z1215 84),(R u58 Z5910 58),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,Z6788,Z2059,Z2059⟩,⟨Z3445,Z7406,Z3445,Z3445⟩⟩,⟨⟨Z629,(R (R Z5410 u26 26) u60 60),Z629,Z629⟩,⟨Z1557,Z6136,Z1557,Z1557⟩,⟨Z2415,Z6890,Z2415,Z2415⟩,⟨Z3753,Z7580,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4416 u60 60) u93 93),Z7769,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1790 u3 3) u43 43),(R u58 Z6457 58),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2830,Z7084,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z329 71),(R Z4834 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5786 u42 42) u60 60),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1963,Z6722,Z1963,Z1963⟩,⟨(R u126 Z3304 126),Z7259,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z499,Z5209,Z499,Z499⟩,⟨(R u121 Z1277 121),Z5972,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6809,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3503,(R Z7447 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z689,Z5431,Z689,Z689⟩,⟨(R (R Z1605 u93 93) u127 127),Z6204,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6933,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3825,Z7612,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4564 u42 42),Z7824,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),Z5644,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1848,Z6516,Z1848,Z1848⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7132 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4902 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1115,(R (R Z5839 u50 50) u117 117),Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z6742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3335,Z7299,Z3335,Z3335⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5266 u60 60),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1373,Z6020,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6833,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3591,Z7474,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z5481,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1653 u94 94),Z6268,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2556 u117 117),Z6976,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3886,Z7654,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4654,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5696 u50 50) u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R u58 Z6581 58),Z1871,Z1871⟩,⟨(R u116 Z2923 116),Z7179,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4965 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R (R Z5865 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2033,Z6764,Z2033,Z2033⟩,⟨Z3386,(R Z7356 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z589,(R Z5311 u127 127),Z589,Z589⟩,⟨(R u84 Z1429 84),Z6076,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2282 108),Z6856,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3649,Z7533,Z3649,Z3649⟩⟩,⟨⟨Z773,(R Z5516 u93 93),Z773,Z773⟩,⟨(R u65 Z1701 65),Z6324,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),Z7011,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4048 u127 127),(R Z7696 u28 28),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4210,Z7707,(R u1 Z7 1)⟩,⟨Z779,(R Z5524 u93 93),Z779,Z779⟩,⟨Z1713,Z6340,Z1713,Z1713⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7019,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R Z269 u5 5),(R Z4702 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z997 84),(R Z5702 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1888,Z6604,Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z7194,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4975 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,(R (R Z5870 u117 117) u127 127),Z1198,Z1198⟩,⟨Z2042,Z6773,Z2042,Z2042⟩,⟨Z3415,Z7370,Z3415,Z3415⟩⟩,⟨⟨Z602,(R (R Z5350 u26 26) u60 60),Z602,Z602⟩,⟨(R u84 Z1435 84),Z6092,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6863,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3665,Z7543,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,(R Z7747 u28 28),(R u65 Z30 65)⟩,⟨Z801,(R (R Z5565 u93 93) u127 127),Z801,Z801⟩,⟨Z1761,(R Z6412 u28 28),Z1761,Z1761⟩,⟨(R u126 Z2809 126),Z7062,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R Z4797 u26 26) u60 60),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R u84 Z1013 84),(R (R Z5774 u42 42) u50 50),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z6688,Z1925,Z1925⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7241,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z482,(R (R Z5045 u50 50) u60 60),Z482,Z482⟩,⟨Z1222,(R u58 Z5930 58),Z1222,Z1222⟩,⟨Z2071,Z6795,Z2071,Z2071⟩,⟨Z3469,Z7418,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),(R Z5418 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1574 u23 23),Z6152,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2427 u43 43),(R Z6907 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3758,(R Z7589 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4468 u127 127),Z7777,(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z5606 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z6472,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2839,Z7101,Z2839,Z2839⟩⟩,⟨⟨Z334,Z4852,Z334,Z334⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5822 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1974 u110 110),Z6728,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z523 107),(R Z5223 u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1336 u94 94) u122 122),(R u58 (R Z5989 u28 28) 58),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u108 Z2164 108),Z6815,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3521,Z7454,Z3521,Z3521⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5438,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6232,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2489,Z6939,Z2489,Z2489⟩,⟨Z3831,Z7624,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4584 u42 42) u60 60),Z159,Z159⟩,⟨(R u84 Z906 84),(R (R Z5652 u60 60) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1854 116),(R u58 (R Z6545 u28 28) 58),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7146,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4932,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),(R Z5850 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),Z6750,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3355,Z7320,Z3355,Z3355⟩⟩,⟨⟨Z577,(R Z5291 u127 127),Z577,Z577⟩,⟨Z1390,Z6040,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3610,Z7495,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z5499 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z6292,Z1659,Z1659⟩,⟨(R u116 Z2599 116),(R Z6992 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4006,Z7662,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4236,Z7720,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z784,(R Z5537 u93 93),Z784,Z784⟩,⟨Z1743,Z6360,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7039,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z288,(R (R Z4720 u117 117) u127 127),Z288,Z288⟩,⟨(R u84 Z1001 84),(R (R Z5711 u42 42) u50 50),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1897 u5 5),Z6620,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z2961 121),Z7207,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4983,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1205 u20 20) u23 23),(R u58 Z5878 58),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2049,Z6780,Z2049,Z2049⟩,⟨Z3425,Z7385,Z3425,Z3425⟩⟩,⟨⟨Z609,(R (R Z5374 u26 26) u42 42),Z609,Z609⟩,⟨Z1443,Z6112,Z1443,Z1443⟩,⟨(R Z2345 u110 110),Z6871,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3689,Z7552,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4376 u93 93),(R Z7753 u28 28),(R u65 Z34 65)⟩,⟨Z806,(R (R (R Z5575 u50 50) u60 60) u93 93),Z806,Z806⟩,⟨Z1766,(R u58 Z6425 58),Z1766,Z1766⟩,⟨(R u126 Z2816 126),Z7071,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4812 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1017 84),(R (R (R Z5778 u42 42) u50 50) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1951,Z6715,Z1951,Z1951⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z7249 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨Z486,(R (R Z5052 u60 60) u117 117),Z486,Z486⟩,⟨(R u84 Z1226 84),Z5956,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2079,Z6799,Z2079,Z2079⟩,⟨Z3488,Z7436,Z3488,Z3488⟩⟩,⟨⟨Z654,(R Z5424 u93 93),Z654,Z654⟩,⟨Z1584,Z6176,Z1584,Z1584⟩,⟨(R u107 Z2438 107),Z6912,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3764,(R Z7596 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4492 u50 50),Z7790,(R u65 Z66 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z5629,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1819,Z6492,Z1819,Z1819⟩,⟨(R Z2850 u23 23),Z7121,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4866 u42 42) u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z5829,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6734,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,Z7275,Z3322,Z3322⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5231 u93 93) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6000,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6822,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3546,Z7461,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),(R Z5453 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R u58 Z6245 58),Z1639,Z1639⟩,⟨Z2500,Z6952,Z2500,Z2500⟩,⟨Z3866,(R Z7643 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4634 u117 117),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z910,(R Z5669 u42 42),Z910,Z910⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6560 u28 28),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2911 116),Z7153,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4952 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5854 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z6755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3373,Z7331,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z5301 u50 50) u60 60),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1421,Z6052,Z1421,Z1421⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6847 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3619,Z7513,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R Z5507 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1680 u41 41) u49 49),Z6308,(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩,⟨Z4022,Z7675,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4252 u127 127),(R Z7735 u28 28),(R u65 Z22 65)⟩,⟨Z790,(R (R Z5541 u93 93) u127 127),Z790,Z790⟩,⟨Z1750,Z6376,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7045,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z294,Z4739,Z294,Z294⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5736 u60 60),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1908,Z6636,Z1908,Z1908⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7219,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z470,(R Z4990 u127 127),Z470,Z470⟩,⟨(R u84 Z1209 84),(R u58 Z5898 58),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2055,Z6785,Z2055,Z2055⟩,⟨Z3439,Z7403,Z3439,Z3439⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5395 u26 26) u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6128,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2404,Z6882,Z2404,Z2404⟩,⟨Z3696,(R Z7568 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4406 u93 93) u117 117),(R Z7760 u28 28),(R u1 Z38 1)⟩,⟨Z810,(R (R Z5580 u93 93) u127 127),Z810,Z810⟩,⟨(R (R Z1787 u3 3) u43 43),Z6448,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2826,Z7075,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4822 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5783 u42 42) u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z7254 u28 28),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z491,(R (R Z5194 u26 26) u93 93),Z491,Z491⟩,⟨(R u121 Z1270 121),Z5964,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6805,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3498,(R Z7444 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z679,(R Z5428 u93 93),Z679,Z679⟩,⟨(R (R Z1602 u93 93) u127 127),Z6192,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2463,Z6926,Z2463,Z2463⟩,⟨Z3821,Z7606,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4542,Z7809,(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R (R Z5641 u50 50) u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6508,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2874 u117 117),(R Z7129 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4887 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R (R Z5834 u117 117) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3326,Z7284,Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z5246 u127 127),Z548,Z548⟩,⟨Z1368,Z6008,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3551,Z7468,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z720 7),(R Z5462 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R u58 Z6257 58),Z1650,Z1650⟩,⟨(R u121 Z2542 121),Z6970,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3881,(R Z7647 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4646 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5691 u60 60),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u108 Z1862 108),Z6576,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2920,Z7162,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z392 1),Z4961,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5862 u50 50) u60 60) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2024,Z6759,Z2024,Z2024⟩,⟨Z3382,Z7347,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z585 108),(R Z5307 u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1425 84),(R u58 Z6065 58),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6851,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3642,(R Z7525 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z762,(R Z5513 u93 93),Z762,Z762⟩,⟨(R u65 Z1695 65),(R u58 Z6317 58),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),Z7004,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4038,(R Z7690 u28 28),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4316 u93 93),(R Z7741 u28 28),(R u65 Z26 65)⟩,⟨Z797,(R (R Z5560 u50 50) u93 93),Z797,Z797⟩,⟨Z1757,Z6392,Z1757,Z1757⟩,⟨(R u116 Z2713 116),Z7050,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z298,(R Z4778 u50 50),Z298,Z298⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5750 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1921 u117 117),Z6656,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7231,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z478,(R Z5034 u60 60),Z478,Z478⟩,⟨Z1217,(R u58 (R Z5914 u28 28) 58),Z1217,Z1217⟩,⟨Z2067,Z6790,Z2067,Z2067⟩,⟨Z3446,Z7412,Z3446,Z3446⟩⟩,⟨⟨Z632,(R (R (R Z5413 u26 26) u60 60) u117 117),Z632,Z632⟩,⟨Z1559,(R u58 Z6141 58),Z1559,Z1559⟩,⟨Z2417,Z6892,Z2417,Z2417⟩,⟨Z3754,Z7581,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u93 93) u127 127),Z7770,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R (R Z5585 u93 93) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6460,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2831,Z7088,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),(R Z4836 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1070 u93 93),(R (R Z5787 u42 42) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1966,Z6723,Z1966,Z1966⟩,⟨(R u126 Z3305 126),Z7260,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z514 u3 3),Z5214,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1282 u93 93),Z5976,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6810,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3505,(R Z7448 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z699 u94 94),Z5432,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,Z6208,Z1606,Z1606⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6935,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3826,Z7613,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4566 u42 42) u50 50),Z7826,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R Z5647 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z1849 108),Z6524,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2878,Z7138,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4903 u60 60) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1121,(R (R Z5841 u50 50) u60 60),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3337,Z7300,Z3337,Z3337⟩⟩,⟨⟨Z573,(R (R Z5271 u42 42) u50 50),Z573,Z573⟩,⟨Z1375,Z6028,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6834,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3593,Z7476,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),Z5483,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u94 94),(R u58 Z6269 58),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2587 116),(R Z6982 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3976,Z7655,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z247,Z4662,Z247,Z247⟩,⟨(R u84 Z948 84),(R (R Z5697 u50 50) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1873,Z6584,Z1873,Z1873⟩,⟨Z2924,Z7181,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z421 65),(R Z4966 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,(R Z5866 u60 60),Z1177,Z1177⟩,⟨Z2035,Z6766,Z2035,Z2035⟩,⟨Z3388,(R Z7357 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z5323 u26 26) u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1431 84),(R u58 Z6077 58),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2287 108),Z6857,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3651,Z7534,Z3651,Z3651⟩⟩,⟨⟨Z774,(R (R Z5517 u93 93) u117 117),Z774,Z774⟩,⟨(R u65 Z1703 65),(R u58 Z6325 58),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z7013,Z2658,Z2658⟩,⟨Z4056,Z7699,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4214 u42 42),Z7712,(R u1 Z15 1)⟩,⟨Z780,(R Z5527 u93 93),Z780,Z780⟩,⟨(R Z1735 u50 50),Z6348,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u116 Z2698 116),Z7022,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z270 u5 5),(R Z4706 u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z998 84),(R (R Z5704 u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1893 u5 5),Z6608,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u121 Z2958 121),Z7195,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,(R (R Z4977 u60 60) u93 93),Z436,Z436⟩,⟨Z1202,(R (R (R Z5871 u60 60) u117 117) u127 127),Z1202,Z1202⟩,⟨Z2044,Z6774,Z2044,Z2044⟩,⟨Z3418,Z7377,Z3418,Z3418⟩⟩,⟨⟨Z603,(R (R Z5357 u26 26) u50 50),Z603,Z603⟩,⟨(R u84 Z1437 84),Z6100,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2336,Z6864,Z2336,Z2336⟩,⟨Z3666,Z7546,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R Z7748 u28 28),(R u65 Z31 65)⟩,⟨Z803,(R (R Z5566 u50 50) u93 93),Z803,Z803⟩,⟨Z1762,Z6416,Z1762,Z1762⟩,⟨(R u126 Z2812 126),Z7063,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4799 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,Z6708,Z1928,Z1928⟩,⟨(R u126 Z3195 126),Z7242,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z483,(R Z5047 u117 117),Z483,Z483⟩,⟨Z1223,(R u58 Z5934 58),Z1223,Z1223⟩,⟨Z2072,(R Z6796 u28 28),Z2072,Z2072⟩,⟨Z3470,Z7428,Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),(R Z5419 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1577 u23 23),Z6160,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u107 Z2428 107),Z6909,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3761,(R Z7590 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4474 u42 42),Z7781,(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z5625,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z6476,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2842,Z7102,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R Z4853 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R (R Z5826 u50 50) u60 60),Z1076,Z1076⟩,⟨(R Z1975 u110 110),Z6731,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3319,Z7269,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z526 107),(R Z5224 u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5992 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u108 Z2166 108),Z6817,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3522,Z7455,Z3522,Z3522⟩⟩,⟨⟨Z705,(R Z5439 u117 117),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6236,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),Z6940,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3832,Z7631,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4624,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z907,(R Z5657 u50 50),Z907,Z907⟩,⟨(R u108 Z1855 108),(R Z6548 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2905 116),Z7147,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4934,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1128 u94 94),(R Z5851 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),Z6751,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3357,Z7324,Z3357,Z3357⟩⟩,⟨⟨Z578,(R Z5292 u50 50),Z578,Z578⟩,⟨Z1391,(R u58 Z6041 58),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6842 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3611,(R Z7502 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),Z5500,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z6296,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),(R Z6993 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4010 u42 42),Z7667,(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4240 u117 117),Z7722,(R u65 Z19 65)⟩,⟨Z785,(R (R Z5538 u93 93) u117 117),Z785,Z785⟩,⟨Z1744,(R Z6364 u28 28),Z1744,Z1744⟩,⟨(R u116 Z2703 116),Z7040,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z290,(R Z4722 u60 60),Z290,Z290⟩,⟨(R u84 Z1002 84),(R (R Z5715 u42 42) u60 60),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1898,Z6628,Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z7208,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4985 u50 50),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1206 u23 23),(R u58 Z5886 58),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2052,Z6782,Z2052,Z2052⟩,⟨Z3427,Z7398,Z3427,Z3427⟩⟩,⟨⟨Z615,(R (R (R Z5376 u26 26) u42 42) u50 50),Z615,Z615⟩,⟨Z1461,Z6116,Z1461,Z1461⟩,⟨(R Z2346 u110 110),Z6873,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3690,Z7554,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z35,(R Z4390 u93 93),(R Z7754 u28 28),Z35⟩,⟨Z807,(R (R (R Z5576 u50 50) u93 93) u127 127),Z807,Z807⟩,⟨Z1768,Z6428,Z1768,Z1768⟩,⟨(R u126 Z2818 126),(R Z7072 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4813 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,(R (R Z5779 u42 42) u117 117),Z1023,Z1023⟩,⟨Z1953,Z6716,Z1953,Z1953⟩,⟨Z3231,(R Z7250 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z487,(R (R Z5053 u117 117) u127 127),Z487,Z487⟩,⟨Z1228,(R u58 Z5957 58),Z1228,Z1228⟩,⟨Z2081,Z6800,Z2081,Z2081⟩,⟨Z3489,Z7437,Z3489,Z3489⟩⟩,⟨⟨Z657,(R (R Z5425 u50 50) u93 93),Z657,Z657⟩,⟨Z1585,Z6180,Z1585,Z1585⟩,⟨(R u107 Z2440 107),Z6923,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3786,Z7599,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4506 u60 60),Z7798,(R u65 Z67 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5631 u127 127),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1822,(R Z6496 u28 28),Z1822,Z1822⟩,⟨(R Z2851 u23 23),Z7122,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4882 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R Z5831 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,Z7278,Z3323,Z3323⟩⟩,⟨⟨Z540,(R (R Z5234 u93 93) u127 127),Z540,Z540⟩,⟨Z1341,(R u58 Z6001 58),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6823,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3547,Z7462,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),Z5456,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,Z6248,Z1640,Z1640⟩,⟨(R Z2504 u110 110),Z6953,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3868,(R Z7644 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4636 u117 117),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z915,(R Z5681 u50 50),Z915,Z915⟩,⟨(R u108 Z1859 108),(R u58 (R Z6565 u28 28) 58),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2914,Z7155,Z2914,Z2914⟩⟩,⟨⟨Z386,Z4953,Z386,Z386⟩,⟨(R u71 Z1165 71),(R (R Z5855 u50 50) u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3375,(R Z7333 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z582 108),(R Z5303 u117 117),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1422 84),Z6056,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6848,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3620,Z7516,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5508 u60 60) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R Z6312 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z7000 u28 28),Z2632,Z2632⟩,⟨Z4024,Z7677,Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u26 26) u42 42),(R Z7736 u28 28),(R u65 Z23 65)⟩,⟨Z791,(R (R (R Z5545 u42 42) u50 50) u93 93),Z791,Z791⟩,⟨Z1753,(R u58 Z6377 58),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7046,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z295,(R Z4741 u42 42),Z295,Z295⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5741 u50 50) u60 60),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1918 u117 117),Z6644,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z3048 121),Z7220,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z472,Z4995,Z472,Z472⟩,⟨Z1212,(R u58 Z5902 58),Z1212,Z1212⟩,⟨Z2057,Z6786,Z2057,Z2057⟩,⟨Z3441,Z7404,Z3441,Z3441⟩⟩,⟨⟨(R Z623 u5 5),(R (R (R Z5404 u26 26) u50 50) u117 117),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1553,(R Z6132 u28 28),Z1553,Z1553⟩,⟨Z2409,Z6884,Z2409,Z2409⟩,⟨Z3738,Z7572,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4408 u93 93) u117 117),(R Z7762 u28 28),(R u1 Z39 1)⟩,⟨Z811,(R (R Z5581 u93 93) u117 117),Z811,Z811⟩,⟨(R Z1788 u3 3),Z6452,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2827,Z7076,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4825 u93 93) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R (R Z5784 u42 42) u60 60) u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1960,Z6720,Z1960,Z1960⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7256 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z492,(R (R Z5206 u26 26) u60 60),Z492,Z492⟩,⟨(R u121 Z1271 121),Z5968,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6807,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3500,(R Z7445 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z680,(R (R Z5429 u60 60) u93 93),Z680,Z680⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6196 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6927,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3823,Z7607,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4548 u60 60),Z7818,(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R (R Z5642 u50 50) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1845,(R u58 Z6509 58),Z1845,Z1845⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7130 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4892 u50 50) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1112,(R Z5836 u127 127),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3327,Z7293,Z3327,Z3327⟩⟩,⟨⟨Z551,(R Z5258 u42 42),Z551,Z551⟩,⟨Z1370,(R u58 Z6009 58),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6831,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3575,Z7469,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z5463 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,Z6260,Z1651,Z1651⟩,⟨(R u121 Z2547 121),(R Z6972 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3882,(R Z7649 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4648 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5694 u50 50) u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1863 116),(R u58 Z6577 58),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2921 116),Z7164,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4962 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5863 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6761,Z2030,Z2030⟩,⟨Z3384,(R Z7353 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z5309 u117 117) u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1426,Z6068,Z1426,Z1426⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6853,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3644,(R Z7526 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z770,(R Z5514 u93 93),Z770,Z770⟩,⟨(R u65 Z1698 65),Z6320,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),Z7009,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4042 u60 60),(R Z7691 u28 28),(R Z4042 u60 60),(R Z4042 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4320,(R Z7742 u28 28),(R u65 Z27 65)⟩,⟨Z798,(R Z5561 u93 93),Z798,Z798⟩,⟨Z1758,Z6400,Z1758,Z1758⟩,⟨Z2735,Z7059,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R Z4780 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1010 84),(R Z5751 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1922 u117 117),Z6664,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7232,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z479,(R Z5035 u127 127),Z479,Z479⟩,⟨(R u84 Z1219 84),(R u58 Z5918 58),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2068,Z6792,Z2068,Z2068⟩,⟨Z3447,Z7415,Z3447,Z3447⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5414 u26 26) u117 117) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1560,Z6144,Z1560,Z1560⟩,⟨(R Z2423 u43 43),Z6894,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3755,Z7582,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4420 u93 93) u127 127),Z7771,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5586 u60 60) u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1793 107),Z6464,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2833,Z7089,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z331 71),(R Z4837 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z5788 u42 42) u60 60) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1969,Z6724,Z1969,Z1969⟩,⟨(R u126 Z3306 126),Z7262,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z5218 u117 117),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1317,Z5980,Z1317,Z1317⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6811,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3506,(R Z7450 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5435,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1614,Z6212,Z1614,Z1614⟩,⟨(R u108 Z2485 108),(R Z6936 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3828,Z7615,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4570 u42 42),Z7834,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5648 u60 60) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1850 116),Z6532,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2888,Z7139,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R Z4923 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),(R (R Z5842 u50 50) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),Z6747,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩,⟨⟨Z574,(R (R Z5275 u42 42) u60 60),Z574,Z574⟩,⟨Z1384,(R u58 Z6029 58),Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z6836,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3594,Z7478,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z736 71),(R Z5487 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u94 94),Z6272,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 Z2589 116),Z6983,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3982,Z7659,Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z259,(R Z4666 u60 60),Z259,Z259⟩,⟨(R u84 Z950 84),(R Z5698 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1876,Z6592,Z1876,Z1876⟩,⟨Z2928,Z7182,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z422 65),(R Z4967 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z5867 u127 127),Z1182,Z1182⟩,⟨Z2036,(R Z6769 u28 28),Z2036,Z2036⟩,⟨Z3390,Z7362,Z3390,Z3390⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z5325 u26 26) u60 60),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1432,Z6080,Z1432,Z1432⟩,⟨(R u108 Z2294 108),Z6858,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3654,Z7539,Z3654,Z3654⟩⟩,⟨⟨Z775,(R Z5518 u93 93),Z775,Z775⟩,⟨(R u65 Z1704 65),Z6328,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z7015,Z2665,Z2665⟩,⟨Z4092,Z7700,Z4092,Z4092⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45662 ok45662)
