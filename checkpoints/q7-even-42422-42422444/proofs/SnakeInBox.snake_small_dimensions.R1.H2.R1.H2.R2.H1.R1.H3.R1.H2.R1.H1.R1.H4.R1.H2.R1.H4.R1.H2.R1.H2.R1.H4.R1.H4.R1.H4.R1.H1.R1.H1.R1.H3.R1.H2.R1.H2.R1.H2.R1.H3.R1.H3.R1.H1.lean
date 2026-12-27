import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s41642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 936849887898239002) (lf 90117)) (node (lf 15369281669) (lf 1144016568994218042) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933327044768) (lf 1026922981701926964) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457250336) (lf 1103492970789290026) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 3375457) (lf 891813892429758502) (lf 614411)) (node (lf 103915728511117) (lf 1117010364392734806) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712325) (lf 125358017265718) (lf 1712325) (lf 1712325)) (node (lf 1908841) (lf 8191102041038283653128) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 117656804573212) (lf 8781650089261079969866) (lf 10403094675)) (node (lf 99517816152213) (lf 1008906378532012060) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 1035940077366984768) (lf 15101206733) (lf 15101206733)) (node (lf 2007221) (lf 7453367388276404027404) (lf 2007221) (lf 2007221))) (node (node (lf 10477894764999764770828) (lf 963869282075574283) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 846779546229620890) (lf 981884785868357686) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711950549) (lf 8486484176279750525014) (lf 16711950549) (lf 16711950549)) (node (lf 17248821441) (lf 6125039690877872898070) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204359) (lf 3391803) (lf 7305658338692754096160) (lf 1204359)) (node (lf 12282355879) (lf 1008911878976176192) (lf 12282355879) (lf 12282355879)) (node (lf 8338874188302428700867) (lf 1117004869854494772) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 5460866824533992112136) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 918813498284261508) (lf 3424627) (lf 909828291207708714) (lf 918813498284261508)) (node (lf 4228243495) (lf 125359359058016) (lf 4228243495) (lf 4228243495)) (node (lf 13893214411) (lf 8265123229802647207990) (lf 13893214411) (lf 13893214411)) (node (lf 15973761194) (lf 7453376393276635529224) (lf 15973761194) (lf 15973761194))) (node (node (lf 3556941829) (lf 136347495137291) (lf 3556941829) (lf 3556941829)) (node (lf 11437512784544503578662) (lf 981890277923356700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 8486511185782886891584) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 8559964871516177481748) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362346527) (lf 837769590141796363) (lf 4362346527) (lf 4362346527)) (node (lf 34638576148527) (lf 1116998272247857216) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 1117018066544164954) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 999900283084193824) (lf 2483134469)) (node (lf 11879620745) (lf 15302492171) (lf 11879620745) (lf 11879620745)) (node (lf 125908377247941) (lf 8486484157588052852788) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003056068993060733092) (lf 6124994647185017716744) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1433739) (lf 3441023) (lf 8191264192615101841456) (lf 1433739)) (node (lf 106114751783085) (lf 139653278580747) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 8043645209526441345082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712428351662) (lf 7010429357724455305228) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5838725143) (lf 13691617419) (lf 5838725143) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 125358687567900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 1008923977966157910) (lf 14295802005) (lf 14295802005)) (node (lf 2105589) (lf 8560009907512451268628) (lf 2105589) (lf 2105589))) (node (node (lf 15033958561) (lf 125356540485686) (lf 15033958561) (lf 15033958561)) (node (lf 140200551866543) (lf 125358688272470) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 134702523547656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 7305766419586253045782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3424597) (lf 8191291205416773091360) (lf 188423)) (node (lf 10994520702000933650442) (lf 1117009263874179083) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503777987) (lf 1026922981836144694) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777063) (lf 6125039683181291503624) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219409) (lf 98959536390155) (lf 999910180299456586) (lf 5436219409)) (node (lf 12148170899) (lf 837768490630152220) (lf 12148170899) (lf 12148170899)) (node (lf 14027448523) (lf 9150548933142830039098) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 136350985707640) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780468) (lf 819754099771097140) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16577650887) (lf 1026938377012428884) (lf 16577650887) (lf 16577650887)) (node (lf 141304358887647) (lf 1044936278552674324) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013887651) (lf 954865381221548043) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421857) (lf 6863008549512073887796) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202833862875) (lf 1103496267847827476) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 6125039693076896153626) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 7453376403172240179226) (lf 286727)) (node (lf 8412526040113556504708) (lf 112163071459339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 7822284277342989189172) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 134703463465030) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1663115) (lf 3514795) (lf 1071957877524906022) (lf 1663115)) (node (lf 792728653582860428) (lf 1144031961552699403) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1613961) (lf 7896161326730020814902) (lf 1613961) (lf 1613961)) (node (lf 15638257893) (lf 855785093397463048) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013723795) (lf 119855827861532) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 864793387331960860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322190992) (lf 8043735284817523802176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 8781559983183671934988) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305586188) (lf 1008905281637974068) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107373) (lf 1144014372453990454) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3211583) (lf 7453250305681208459296) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1035933474257109003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931139) (lf 8265096207105371308084) (lf 13758931139) (lf 13758931139)) (node (lf 1876195) (lf 5682263782215928414216) (lf 1876195) (lf 1876195))) (node (node (lf 253969) (lf 3408249) (lf 7453376411968333201450) (lf 253969)) (node (lf 11879702695) (lf 1117015861950873696) (lf 11879702695) (lf 11879702695)) (node (lf 13893198019) (lf 1026943872557383734) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 8560199052099731406856) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 139647305891868) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091763) (lf 1144019866924613660) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 1117018064799334464) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7453178241490100633620) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362346525) (lf 864791193341919286) (lf 4362346525) (lf 4362346525)) (node (lf 96111964126363120197550110) (lf 123158993928288) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253801626) (lf 9372063002007264231514) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 828759098526138390) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 7453340377673756033056) (lf 9463472261)) (node (lf 15637717129) (lf 136353133035531) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 9150593965840568942644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273482311) (lf 7010438362724686807048) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695919) (lf 98965106622475) (lf 8560289146082511536176) (lf 1695919)) (node (lf 106114751766673) (lf 1144040758250029158) (lf 106114751766673) (lf 106114751766673)) (node (lf 990906280989720716) (lf 9371810782835944980538) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449944145) (lf 7674512144379207122956) (lf 7449944145) (lf 7449944145))) (node (node (lf 100065692762246) (lf 117659288002646) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 125358956036124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1035947774753685594) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007229) (lf 7453232284685629177876) (lf 2007229) (lf 2007229))) (node (node (lf 2885984291) (lf 1035927976698888203) (lf 2885984291) (lf 2885984291)) (node (lf 1144019871287689390) (lf 1008926174841929818) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690001951) (lf 1103463281961631756) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 7453367393773962166294) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3408215) (lf 7453250307880231714852) (lf 1237127)) (node (lf 11745468587) (lf 981902375571374166) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 918839889314185270) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 7305631303900850290696) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 100064886702108) (lf 1044957171689521246) (lf 14026940557)) (node (lf 12550824099) (lf 963869282075574300) (lf 12550824099) (lf 12550824099)) (node (lf 13893198023) (lf 1026943872825819194) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7305631306099873546252) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897477251082) (lf 819754091852234763) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 954862088592457780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 118211661586583) (lf 8486484175180238897236) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310257855) (lf 7674755343157132083220) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1315079680977813508) (lf 981886979388424203) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 106115691323553) (lf 7896026217641687826484) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612375) (lf 1103492969447112726) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178785) (lf 7453205266386399789082) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 8191264180520473935898) (lf 286739)) (node (lf 10846928735012479320070) (lf 963875882433953856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6644359235) (lf 8486367063997741006900) (lf 6644359235) (lf 6644359235)) (node (lf 123710025113761) (lf 1103509465208782916) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887580933094851559428) (lf 3244399) (lf 8191246172719034187814) (lf 9887580933094851559428)) (node (lf 1433647) (lf 125358956036107) (lf 1433647) (lf 1433647)) (node (lf 15638077577) (lf 9150539923744552026166) (lf 15638077577) (lf 15638077577)) (node (lf 16712016101) (lf 936849886690279432) (lf 16712016101) (lf 16712016101))) (node (node (lf 7748434236364146507923) (lf 123154362794012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 981886979388424220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933443) (lf 9371900858127027437632) (lf 5704933443) (lf 5704933443)) (node (lf 8523800631) (lf 6272568606372032331796) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612447) (lf 1035926879402246196) (lf 6375612447) (lf 6375612447)) (node (lf 864795044787683500) (lf 981886984891613242) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1558297154224275482) (lf 1144039664040001622) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293443) (lf 8560009908611962896406) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3350935) (lf 7453277327278972731424) (lf 1597603)) (node (lf 15637733541) (lf 1144019866924613643) (lf 15637733541) (lf 15637733541)) (node (lf 125907840311491) (lf 9371900851529957670964) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3506553) (lf 8781559999676346351658) (lf 385055)) (node (lf 12819226795) (lf 1144037459983581280) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082885) (lf 1117018064128245814) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538181550126) (lf 5534689831825006821388) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558232961156) (lf 100067101958198) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505339063) (lf 139651667968028) (lf 135802505339063) (lf 135802505339063)) (node (lf 186922681647172) (lf 9372062987713613070400) (lf 186922681647172) (lf 186922681647172)) (node (lf 206716307161192) (lf 6493974571253223391252) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4362346513) (lf 954863182198259723) (lf 4362346513) (lf 4362346513)) (node (lf 106115691405495) (lf 963886880033259604) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 9150621011627589025888) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 855785094336987158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 7305793446681575456800) (lf 11074117765)) (node (lf 15637880969) (lf 963886874261880843) (lf 15637880969) (lf 15637880969)) (node (lf 56630687948871) (lf 1144039661758300212) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127239) (lf 8191029983444245594120) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 2214731789) (lf 117656804573195) (lf 1044939579503476798) (lf 2214731789)) (node (lf 3691421747) (lf 1144050654123114616) (lf 3691421747) (lf 3691421747)) (node (lf 6376005711) (lf 1117004870257147962) (lf 6376005711) (lf 6376005711)) (node (lf 860209) (lf 5682272791614206427148) (lf 860209) (lf 860209))) (node (node (lf 2214780949) (lf 119858311290970) (lf 2214780949) (lf 2214780949)) (node (lf 136901614297269) (lf 125359358738460) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104422856248672326) (lf 1144037464345657440) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975096895) (lf 828759098391920660) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3422871587) (lf 1116992772475125814) (lf 3422871587) (lf 3422871587)) (node (lf 35738356162593) (lf 1144034163663290458) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 1103472078591655956) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 8560181045397803286550) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1140924421) (lf 3391835) (lf 7453340379872779288612) (lf 1140924421)) (node (lf 12550758563) (lf 1008923970718318603) (lf 12550758563) (lf 12550758563)) (node (lf 15637995717) (lf 8265006136212335362102) (lf 15637995717) (lf 15637995717)) (node (lf 131407143297191) (lf 8560009900915381501960) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 105562176487452) (lf 7674755366246876266558) (lf 11879587985)) (node (lf 29140480991253) (lf 1035926877187244060) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040714439) (lf 1117018064396681274) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7453223273088327909388) (lf 2023603) (lf 2023603))) (node (node (lf 119857170497674) (lf 837768496066019380) (lf 119857170497674) (lf 119857170497674)) (node (lf 105016045559963) (lf 125356406571060) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798001593970114710) (lf 9371954912317672259668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153061708849987774) (lf 5903651740395191353366) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15369281699) (lf 125356808290315) (lf 15369281699) (lf 15369281699)) (node (lf 106115557105825) (lf 8486322028001467220020) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144037465621479638) (lf 1103509462792863776) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211559) (lf 7453232287984164061210) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 7010501426313609642016) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 981890277923356683) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161600707) (lf 963882482523619380) (lf 14161600707) (lf 14161600707)) (node (lf 17248821457) (lf 1103509465611436106) (lf 17248821457) (lf 17248821457))) (node (node (lf 112709673787525) (lf 3457393) (lf 8781559997477323096102) (lf 112709673787525)) (node (lf 7449485359) (lf 1117012562409111563) (lf 7449485359) (lf 7449485359)) (node (lf 1486230763019452426) (lf 1026938374999162934) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040878251) (lf 7674701293364533772296) (lf 16040878251) (lf 16040878251))) (node (node (lf 5704425491) (lf 15301959708) (lf 5704425491) (lf 5704425491)) (node (lf 34638307581975) (lf 1144016568389681180) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 8265123235300205346880) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 7305586274501646270484) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228112407) (lf 1116991672963498036) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 963875884916981824) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350219) (lf 8486511200076538052698) (lf 122610379350219) (lf 122610379350219)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 882806692772347936) (lf 1409359877)) (node (lf 12416508041) (lf 117661435084811) (lf 12416508041) (lf 12416508041)) (node (lf 13758931077) (lf 9150548929844295155764) (lf 13758931077) (lf 13758931077)) (node (lf 128108474425509) (lf 7674512142180183867400) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187979) (lf 3416479) (lf 7453340386469849055280) (lf 1187979)) (node (lf 16040583343) (lf 136354743771256) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849485) (lf 9372062982216054931510) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718415) (lf 6124985642184786214924) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 102266125246522) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1117009263874179100) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681532436) (lf 125358554316884) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712130745) (lf 7305631310497920057364) (lf 16712130745) (lf 16712130745))) (node (node (lf 87046201075363972919820304) (lf 981884780365135883) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117047) (lf 1117009267364134996) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832804045) (lf 1144050660095803512) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 936849887629803542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 7674755349754201849888) (lf 13221798021)) (node (lf 1044936279761125512) (lf 125358553333771) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736550504854511622) (lf 7822257256844736544822) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798918) (lf 6272586614173472079880) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473609) (lf 11543830556) (lf 999907981276201030) (lf 3288473609)) (node (lf 3691405331) (lf 119858310889500) (lf 3691405331) (lf 3691405331)) (node (lf 7449731147) (lf 9150539925943575281722) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 6493947545257412608012) (lf 974931) (lf 974931))) (node (node (lf 153933775552532) (lf 15302230155) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953526453) (lf 136354743648284) (lf 12953526453) (lf 12953526453)) (node (lf 14430134471) (lf 1117019165116268646) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884563509310) (lf 891813891221798932) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11476967587) (lf 864793392096739386) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 136354744074360) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424395685918) (lf 134702523645972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277083) (lf 8560199059796312801302) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138699) (lf 3244383) (lf 7010528451209908797478) (lf 1138699)) (node (lf 97318390292621) (lf 125358688002134) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382921) (lf 9371810780636921724982) (lf 14027382921) (lf 14027382921)) (node (lf 8781695141208057757862) (lf 828753600028393480) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1204243) (lf 13690437643) (lf 8560289158177139441734) (lf 1204243)) (node (lf 169328347742228) (lf 864791188308672540) (lf 169328347742228) (lf 169328347742228)) (node (lf 1513262256791076880) (lf 9372062984415078187066) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1108019663920054450) (lf 7453277316283856453644) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236557) (lf 954862086109429812) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 864791195556511798) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843415) (lf 9150621005030519259220) (lf 1843415) (lf 1843415)) (node (lf 17249067233) (lf 7305604289999667413014) (lf 17249067233) (lf 17249067233))) (node (node (lf 11611185285) (lf 1035930178205564986) (lf 11611185285) (lf 11611185285)) (node (lf 7121298999747529801888) (lf 918836590645035060) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 1103490771497566246) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 828759098794573850) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 999900282681540634) (lf 155653)) (node (lf 99517413499013) (lf 1144016568389681163) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 9150422829054728552500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1585320401457250336) (lf 134702523875376) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1155211) (lf 3408225) (lf 909828290939273254) (lf 1155211)) (node (lf 103915460010125) (lf 1117010363385823243) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077637) (lf 1035940076695896118) (lf 15638077637) (lf 15638077637)) (node (lf 8121032807) (lf 8781397851398063046664) (lf 8121032807) (lf 8121032807))) (node (node (lf 12013707411) (lf 117653515763723) (lf 8560289163674697580624) (lf 12013707411)) (node (lf 103916265447573) (lf 125356539822108) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432081) (lf 1117004870659801152) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 7674755338759085572108) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305635348) (lf 963869285632622644) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 1008906383632629814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2040021) (lf 9150566962934502342742) (lf 2040021) (lf 2040021)) (node (lf 1157564758855778496) (lf 6493974572352735019030) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1335431) (lf 3440955) (lf 7453232291282698944544) (lf 1335431)) (node (lf 15503581351) (lf 125357211574336) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1144026467618766900) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 6124949611188743929864) (lf 1859683) (lf 1859683))) (node (node (lf 918828891648401546) (lf 3506547) (lf 999900283755282474) (lf 918828891648401546)) (node (lf 7449468967) (lf 125359358738443) (lf 7449468967) (lf 7449468967)) (node (lf 120410282221763) (lf 1026940574022451254) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973564586) (lf 8191246156226359771144) (lf 15973564586) (lf 15973564586))) (node (node (lf 5704425477) (lf 136348770959388) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503578646) (lf 1008911876090232860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602707) (lf 9150593972437638709312) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 5903651739295679725588) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509830175) (lf 837769595577647158) (lf 6509830175) (lf 6509830175)) (node (lf 69823216705591) (lf 1144019870012129344) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 1144039664308437082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 8191102048734865047574) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1044936279357980704) (lf 4630618117)) (node (lf 15637815461) (lf 15302492299) (lf 15637815461) (lf 15637815461)) (node (lf 117111747289221) (lf 9150566944242804670516) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 6272568599774962565128) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695883) (lf 3506559) (lf 8560199074089963962416) (lf 1695883)) (node (lf 12953460911) (lf 1117019160485757030) (lf 12953460911) (lf 12953460911)) (node (lf 936861435992506508) (lf 1026926280639512634) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909417) (lf 7231790286609372577804) (lf 909417) (lf 909417))) (node (node (lf 5838921751) (lf 116559776374868) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1117010363385823260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 125358688534614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105565) (lf 8781370836397368541204) (lf 2105565) (lf 2105565))) (node (node (lf 123158188531856) (lf 125356539822091) (lf 123158188531856) (lf 123158188531856)) (node (lf 140200551833775) (lf 1035945573582946390) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 1103489669972656136) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7453340372176197894166) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3490133) (lf 8560289137286418513952) (lf 319495)) (node (lf 1342097980609806346) (lf 1117009265149542484) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14430101703) (lf 8486340043499488362550) (lf 14430101703) (lf 14430101703)) (node (lf 135805324288199) (lf 6493974564656153624584) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9731940489) (lf 98965375057948) (lf 1044946176573243466) (lf 9731940489)) (node (lf 12550856883) (lf 864790088797028380) (lf 12550856883) (lf 12550856883)) (node (lf 14027448519) (lf 9371909862027747311674) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 8559982881516640485388) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50031738724379) (lf 139649520558206) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 837768498280611892) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 9150548947436481200212) (lf 14430036119) (lf 14430036119)) (node (lf 141304358887615) (lf 7453340371076686266388) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15235113123) (lf 963872583899070522) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389105) (lf 7084369478396991160372) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862871) (lf 1103503964429336596) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440925) (lf 6272613645666841002010) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 8191246166121964421146) (lf 155659)) (node (lf 1368103) (lf 954868683179196480) (lf 1368103) (lf 1368103)) (node (lf 6644342851) (lf 8043645206227906461748) (lf 6644342851) (lf 6644342851)) (node (lf 15101321425) (lf 134704134553680) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155085) (lf 3539297) (lf 7305766428382346068006) (lf 1155085)) (node (lf 846773498580123788) (lf 1008926172358901850) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15637979273) (lf 8043735279319965663286) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 882806691161735176) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161207443) (lf 119852807454731) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 112162668757020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 8265096213702441074752) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 5682272796012252938260) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 125356406267956) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 864793394579767354) (lf 12953559221) (lf 12953559221)) (node (lf 52232909905947) (lf 9371954913417183887446) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 7453205264187376533526) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3244351) (lf 828759099197227040) (lf 1597579)) (node (lf 11879637157) (lf 1116998269764829248) (lf 11879637157) (lf 11879637157)) (node (lf 14295802051) (lf 1026937275353301044) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635))) (node (node (lf 385041) (lf 3424633) (lf 7674755355251759988778) (lf 385041)) (node (lf 12819243183) (lf 1117015860944044043) (lf 12819243183) (lf 12819243183)) (node (lf 14698537163) (lf 9150593966940080570422) (lf 14698537163) (lf 14698537163)) (node (lf 8523735143) (lf 8781559980984648679432) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 98967590330420) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957911) (lf 116561923440668) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 1144039662563606592) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 6051252713483388846100) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509830173) (lf 112162400952374) (lf 6509830173) (lf 6509830173)) (node (lf 96114251527134608856825886) (lf 15302492332) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 990912328639266970) (lf 1035953273654001760) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 7674701306558673305632) (lf 10000343173)) (node (lf 12416589961) (lf 139651668041854) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 7305586267904576503816) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 927837190414745734) (lf 100064618266635) (lf 891817192172601406) (lf 927837190414745734)) (node (lf 12953460881) (lf 1144040757645852683) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 954875283671515194) (lf 1695823) (lf 1695823)) (node (lf 7449944113) (lf 8191020978444014092300) (lf 7449944113) (lf 7449944113))) (node (node (lf 117657878806662) (lf 117659287601163) (lf 117657878806662) (lf 117657878806662)) (node (lf 9076653868811560468630) (lf 1035947767908483100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 1117012568046501978) (lf 65427317907527) (lf 65427317907527)) (node (lf 1810621) (lf 8191102047635353419796) (lf 1810621) (lf 1810621))) (node (node (lf 3422855203) (lf 1035927979182309430) (lf 3422855203) (lf 3422855203)) (node (lf 1144019871287656622) (lf 125358956707930) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701903) (lf 1103509461450686476) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 7453376400973216923670) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3424599) (lf 7453277329477995986980) (lf 1368199)) (node (lf 11611234467) (lf 981902372551442443) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 7822284278442500816950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 7453205256490795139080) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715081) (lf 102263641554972) (lf 1071978769453793374) (lf 10805715081)) (node (lf 12550824083) (lf 981883680853491740) (lf 12550824083) (lf 12550824083)) (node (lf 14966972619) (lf 9150593969139103825978) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 7453205258689818394636) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 819754097556504628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 963869287847215156) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122609976533143) (lf 9150566961834990714964) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203773386943) (lf 8191264177221939052564) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 160531180961796) (lf 981886982677020730) (lf 160531180961796) (lf 160531180961796)) (node (lf 141300197744817) (lf 8043600170231632674868) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202699612367) (lf 1103509462121775126) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178789) (lf 8191075029336124031002) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 8560199061995336056858) (lf 548899)) (node (lf 10847144907794593103878) (lf 963875879145439243) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13356277955) (lf 9150449850652492824628) (lf 13356277955) (lf 13356277955)) (node (lf 15101305041) (lf 1103509465343000646) (lf 15101305041) (lf 15101305041))) (node (node (lf 1206973497100812292) (lf 3260783) (lf 7674755353052736733222) (lf 1206973497100812292)) (node (lf 3288719403) (lf 1035947770123173978) (lf 3288719403) (lf 3288719403)) (node (lf 1908873) (lf 9371900852629469298742) (lf 1908873) (lf 1908873)) (node (lf 1908965) (lf 999900281473581064) (lf 1908965) (lf 1908965))) (node (node (lf 1220629) (lf 123151744991243) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1008908577555300380) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 8043744292016778559552) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 6493929535256949604372) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 1035926877187244043) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 125356809224250) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 9150621006130030886998) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 8781370837496880168982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7674638256163890004000) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 1144019867797536832) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182403) (lf 8043744285419708792884) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7010429355525432049672) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3539321) (lf 909828291610361904) (lf 647199)) (node (lf 16040452267) (lf 126459139121254) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301387) (lf 1144039661892517942) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 5682263784414951669772) (lf 17114718439) (lf 17114718439))) (node (node (lf 116560313360530) (lf 100067101294603) (lf 116560313360530) (lf 116560313360530)) (node (lf 101717107859607) (lf 981901273039798300) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647124) (lf 963886882180743252) (lf 186922681647124) (lf 186922681647124)) (node (lf 206716307161192) (lf 828750302298767380) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6509830161) (lf 963870384875814966) (lf 6509830161) (lf 6509830161)) (node (lf 106115691405487) (lf 981901278542774356) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853197) (lf 9372063005305799114848) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 882806692101259286) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 8191237162221244547104) (lf 13221601413)) (node (lf 828759099600830600) (lf 963886877818667092) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027664488512300269574) (lf 9150620987438333214772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273252903) (lf 8559964864919107715080) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 123154362793995) (lf 936856486981271620) (lf 3288473613)) (node (lf 3959857203) (lf 98967589650460) (lf 3959857203) (lf 3959857203)) (node (lf 7449747535) (lf 8043735281518988918842) (lf 7449747535) (lf 7449747535)) (node (lf 663601) (lf 7453160222693544607756) (lf 663601) (lf 663601))) (node (node (lf 1543675913) (lf 123156845821963) (lf 1543675913) (lf 1543675913)) (node (lf 12953526455) (lf 1117015860944044060) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672278) (lf 126459139686502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826438225983) (lf 7453277320681902964756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6644097059) (lf 1144014369970962486) (lf 6644097059) (lf 6644097059)) (node (lf 175926223028272) (lf 125359359361120) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364418639) (lf 1103473178103300116) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522841) (lf 8781541974282720559126) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188959098322862084) (lf 3440987) (lf 7453376408669798318116) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 1008923973604081750) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13356277897) (lf 1026926280371077174) (lf 13356277897) (lf 13356277897)) (node (lf 135805189808295) (lf 8781370829800298774536) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 105557411463179) (lf 8191264200311683235902) (lf 14027071633)) (node (lf 169328347856932) (lf 1116991671687872540) (lf 169328347856932) (lf 169328347856932)) (node (lf 16040845519) (lf 1144039662160953402) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 7010510422517748121612) (lf 1859795) (lf 1859795))) (node (node (lf 119859250946186) (lf 864790093561856052) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399648923) (lf 1116991675178090548) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101255893) (lf 1035953272848695380) (lf 15101255893) (lf 15101255893)) (node (lf 1153061708313116862) (lf 6125012669280108625942) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 99517413499043) (lf 125356808953914) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 9150404814656219037748) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621479630) (lf 134702523777060) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227943) (lf 8191102050933888303130) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7453223284083444187168) (lf 1204357)) (node (lf 11745419427) (lf 1008911876090232839) (lf 11745419427) (lf 11745419427)) (node (lf 15235342531) (lf 981896881033134132) (lf 15235342531) (lf 15235342531)) (node (lf 15101206689) (lf 1103509466014089296) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552868493) (lf 3482023) (lf 8560289140584953397286) (lf 112711552868493)) (node (lf 3154468903) (lf 1144034161180262490) (lf 3154468903) (lf 3154468903)) (node (lf 1486237360290619402) (lf 8486466144289054965814) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040681643) (lf 8191210127429340741640) (lf 16040681643) (lf 16040681643))) (node (node (lf 46731190509587) (lf 126452897726492) (lf 46731190509587) (lf 46731190509587)) (node (lf 65425170161687) (lf 112163071459356) (lf 65425170161687) (lf 65425170161687)) (node (lf 14430150867) (lf 1026940574693539904) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 7453160227091591118868) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375596055) (lf 1144013270459334708) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 981890283426496576) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350171) (lf 9150593986731289870426) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 7010510428015306260502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 891813892027105312) (lf 2483101701)) (node (lf 15637880999) (lf 119860458373131) (lf 15637880999) (lf 15637880999)) (node (lf 15369674949) (lf 9371909858729212428340) (lf 15369674949) (lf 15369674949)) (node (lf 125909316706469) (lf 8191020976244990836744) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 3359103) (lf 7453376415266868084784) (lf 1187975)) (node (lf 1450033) (lf 136354743648267) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 918839889582620730) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 6272559594774731063308) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691175955) (lf 105564660097088) (lf 3691175955) (lf 3691175955)) (node (lf 105015642742935) (lf 1144030862041055260) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916693) (lf 1035944476218802260) (lf 14295916693) (lf 14295916693)) (node (lf 17249018041) (lf 7453205263087864905748) (lf 17249018041) (lf 17249018041))) (node (node (lf 123708011454609) (lf 981884783653765174) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117039) (lf 1144030865128407124) (lf 140200686117039) (lf 140200686117039)) (node (lf 1008927827197329612) (lf 9372063008604333998182) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260687) (lf 999900282413105174) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 8191264183819008819232) (lf 7231862348606289805445)) (node (lf 1044936280432230536) (lf 1035944471588290644) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821735768159698950) (lf 7896044233139708969014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 7305604282303086018568) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957257) (lf 11542953995) (lf 1044943977549987910) (lf 5435957257)) (node (lf 12282405043) (lf 15302230044) (lf 12282405043) (lf 12282405043)) (node (lf 6375989319) (lf 9371900854828492554298) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 828747003226963980) (lf 974899) (lf 974899))) (node (node (lf 153933104447496) (lf 126455380754443) (lf 153933104447496) (lf 153933104447496)) (node (lf 136902151184565) (lf 139653278580764) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967038151) (lf 1144040762880540774) (lf 14967038151) (lf 14967038151)) (node (lf 141304358953199) (lf 909828289731313684) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013838499) (lf 864793387331960843) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 139653278957694) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658223678075989245982) (lf 1103486372243030036) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 8781559988681230073878) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3277151) (lf 7453250308979743342630) (lf 106507)) (node (lf 103915460059301) (lf 1035945571099918422) (lf 103915460059301) (lf 103915460059301)) (node (lf 1908935) (lf 954875283403079734) (lf 1908935) (lf 1908935)) (node (lf 9076843046387410583718) (lf 7010510420318724866056) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812111379) (lf 116557292929052) (lf 8781650087062056714310) (lf 1812111379)) (node (lf 101716973740181) (lf 954863182198259740) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448525) (lf 954875284074168384) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 909828289194442764) (lf 2040053) (lf 2040053))) (node (node (lf 15944730714125) (lf 954862082686615563) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221098) (lf 112162401255478) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711950551) (lf 9372062998708729348180) (lf 16711950551) (lf 16711950551)) (node (lf 17249067201) (lf 7453178242589612261398) (lf 17249067201) (lf 17249067201))) (node (node (lf 15369347237) (lf 1116994971229945914) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 7822257255745224917044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332689952801) (lf 1103492970520854566) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 7453277323980437848090) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 1044936278955327514) (lf 286725)) (node (lf 125906229502117) (lf 1144016569262653498) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 9371783757939645825076) (lf 1597507) (lf 1597507)) (node (lf 193520556703776) (lf 1103509463866605616) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1269899) (lf 3440993) (lf 999900283486847014) (lf 1269899)) (node (lf 6936768500368374268044) (lf 1117010364661170262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027366537) (lf 1117004869988712502) (lf 14027366537) (lf 14027366537)) (node (lf 136904835916005) (lf 7453250292487068925960) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161191059) (lf 117657073008668) (lf 8781695136252470034526) (lf 14161191059)) (node (lf 101716973625493) (lf 1116992771199516700) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1144026468424073280) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523817079) (lf 8191264172823892541452) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279039888305635340) (lf 981883683873701940) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559227) (lf 125356540788790) (lf 12953559227) (lf 12953559227)) (node (lf 2040033) (lf 9371927891819419615318) (lf 2040033) (lf 2040033)) (node (lf 3162371) (lf 828750302432985110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3506491) (lf 8191102054232423186464) (lf 1597575)) (node (lf 15503646887) (lf 125357210992651) (lf 15503646887) (lf 15503646887)) (node (lf 1459212463387459588) (lf 7896161325630509187124) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 6913024035) (lf 7453115184498247565320) (lf 6913024035) (lf 6913024035))) (node (node (lf 918828891447050372) (lf 3252619) (lf 1044936280029069354) (lf 918828891447050372)) (node (lf 7449600047) (lf 1035951068658057312) (lf 7449600047) (lf 7449600047)) (node (lf 13758980291) (lf 9150566945342316298294) (lf 13758980291) (lf 13758980291)) (node (lf 15168258218) (lf 7674755336560062316552) (lf 15168258218) (lf 15168258218))) (node (node (lf 5704687637) (lf 139647037456412) (lf 5704687637) (lf 5704687637)) (node (lf 11437512780695877238806) (lf 125357210992668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134467) (lf 9371954901322555981888) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 828747003763834900) (lf 17114783927) (lf 17114783927))) (node (node (lf 53330676293663) (lf 864791193073483830) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216672815) (lf 116561924161620) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867210) (lf 9150621008329054142554) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227913) (lf 8560036930209727168534) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 1071957877122252832) (lf 2483200005)) (node (lf 12416491657) (lf 126457528238091) (lf 12416491657) (lf 12416491657)) (node (lf 125907840311429) (lf 9371927873127721943092) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099005867796758692) (lf 6493929528659879837704) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1433735) (lf 3539327) (lf 8781560002974881234992) (lf 1433735)) (node (lf 12953460909) (lf 1117019159478976523) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989769868) (lf 8486367067296275890234) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 909393) (lf 7305577262904345001996) (lf 909393) (lf 909393))) (node (node (lf 84023517546408279781031942) (lf 116559775957003) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1144031961552699420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 1008926176989413466) (lf 1761367) (lf 1761367)) (node (lf 2105533) (lf 828752501322055700) (lf 2105533) (lf 2105533))) (node (node (lf 123158188531856) (lf 125356540518454) (lf 123158188531856) (lf 123158188531856)) (node (lf 864796144299327662) (lf 1117010366875762774) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690001999) (lf 1103492968507588616) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 8191210135125922136086) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3539285) (lf 7010510435711887654948) (lf 581639)) (node (lf 1342104577880973322) (lf 1144030862645379156) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 15503843527) (lf 9150422830154240180278) (lf 15503843527) (lf 15503843527)) (node (lf 128108608413863) (lf 828750301493461000) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 100064618266652) (lf 999913478834339920) (lf 10805715085)) (node (lf 12282388643) (lf 112162266054684) (lf 12282388643) (lf 12282388643)) (node (lf 14966989007) (lf 1026940574290886714) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 8781343810401557757964) (lf 2023669) (lf 2023669))) (node (node (lf 85231410240267290920763402) (lf 139649520484363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 864790096044884020) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650839) (lf 9371909876321398472788) (lf 16577650839) (lf 16577650839)) (node (lf 140204310388959) (lf 7453376399873705295892) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8338730055520019054755) (lf 963872580610506763) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389089) (lf 918834391621746740) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862863) (lf 1103509461987557396) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490077) (lf 828750302701420570) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 8781541976481743814682) (lf 286731)) (node (lf 56628540137507) (lf 954868679756480523) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033746499) (lf 8265006135112823734324) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 134705745166440) (lf 17248821471) (lf 17248821471))) (node (node (lf 15944059559941) (lf 3359079) (lf 7453340380972290916390) (lf 15944059559941)) (node (lf 846771849111306380) (lf 1008926169741606923) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1908945) (lf 8265096208204882935862) (lf 1908945) (lf 1908945)) (node (lf 16712016103) (lf 891813890416492552) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013756563) (lf 119856096296988) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 954865381221548060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 1026937276158607424) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 5903633724897170210836) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214846487) (lf 125356405587979) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 112162669690938) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 1035953272982913110) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 7674566193072293806102) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3277119) (lf 7010555469509138186272) (lf 1335443)) (node (lf 12416508069) (lf 1116998270033264704) (lf 12416508069) (lf 12416508069)) (node (lf 15369543875) (lf 8486457135990288580660) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 6124985639985762959368) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 3449251) (lf 8191264189316566958122) (lf 647185)) (node (lf 16040468655) (lf 1144037459715145824) (lf 16040468655) (lf 16040468655)) (node (lf 14698504387) (lf 9371954895824997842998) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 8781650052977196253192) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136283269) (lf 98967589650443) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 15302492188) (lf 105015777091751) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 9150620994035402981440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372063017957162926262) (lf 6125039689778361270292) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 53328528777233) (lf 112162400288779) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251527134608588390430) (lf 126457528811622) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999919527894007962) (lf 1117018066946818144) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 7453277321781414592534) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 8191210140623480274976) (lf 13221568645)) (node (lf 15637881009) (lf 139651667968011) (lf 15637881009) (lf 15637881009)) (node (lf 56630151012419) (lf 1035953270701211700) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616135) (lf 7453160220494521352200) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187857) (lf 102263641554955) (lf 909831590682116158) (lf 1187857)) (node (lf 864788446912544912) (lf 1144050653854679160) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465227) (lf 1008918479200059450) (lf 5436465227) (lf 5436465227)) (node (lf 7449747505) (lf 8559955859918876213260) (lf 7449747505) (lf 7449747505))) (node (node (lf 963870385950048390) (lf 117659288035414) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1117012562409111580) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232641372183) (lf 125359359623264) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753864720572) (lf 828755799856988180) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 6644080675) (lf 1116992772206690358) (lf 6644080675) (lf 6644080675)) (node (lf 1144019321196298414) (lf 1035947772606201946) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 52232909938767) (lf 1103464382010146836) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408153) (lf 7674737329858134196246) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1630343) (lf 3490135) (lf 909828290805055524) (lf 1630343)) (node (lf 12550774955) (lf 981902375839809622) (lf 12550774955) (lf 12550774955)) (node (lf 14027382981) (lf 7896071254737473241142) (lf 14027382981) (lf 14027382981)) (node (lf 135805726941383) (lf 7674566185375712411656) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456905) (lf 102258473926667) (lf 1071984267011932264) (lf 11879456905)) (node (lf 6863008549520194945170) (lf 1008905279020367900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040714443) (lf 9371954898024021098554) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 8191075021639542636556) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 837768495797583924) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 981883686356729908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068439) (lf 9371927890719907987540) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061708850118878) (lf 8560199058696801173524) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 11611185315) (lf 1008908580172857402) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744801) (lf 8264961099116549947444) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202699579599) (lf 1103492969715548186) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227941) (lf 7453223280784909303834) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 8781587012478017601562) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 963875882702389312) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624713411) (lf 9371810779537410097204) (lf 13624713411) (lf 13624713411)) (node (lf 15101304993) (lf 1103512763877933126) (lf 15101304993) (lf 15101304993))) (node (node (lf 1206980094371930122) (lf 3285391) (lf 8191264187117543702566) (lf 1206980094371930122)) (node (lf 3288719399) (lf 1035947767908483083) (lf 3288719399) (lf 3288719399)) (node (lf 1044949476048404616) (lf 8043744286519220420662) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 2040041) (lf 1044936277747367944) (lf 2040041) (lf 2040041))) (node (node (lf 1946329107) (lf 15301926940) (lf 1946329107) (lf 1946329107)) (node (lf 34638307680295) (lf 125356808290332) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839151171) (lf 1026938375670251584) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 828744804740546580) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112411) (lf 1116991672695062580) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 1116994973712973882) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 9372062999808240975958) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7453223278585886048278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3408193) (lf 8191147090228696973344) (lf 1089541)) (node (lf 11879637129) (lf 116561923440651) (lf 11879637129) (lf 11879637129)) (node (lf 14295867589) (lf 8265105214304626065460) (lf 14295867589) (lf 14295867589)) (node (lf 1859779) (lf 7305577260705321746440) (lf 1859779) (lf 1859779))) (node (node (lf 647215) (lf 3187075) (lf 999900284157935664) (lf 647215)) (node (lf 12819226791) (lf 126459138850827) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 9150620988537844842550) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 5903624713299868942348) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087049461892) (lf 100067101990966) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 1008922871206674460) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 981901280690258004) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924214) (lf 7010483405318030360596) (lf 25233924214) (lf 25233924214))) (node (node (lf 6510092321) (lf 963870381587218443) (lf 6510092321) (lf 6510092321)) (node (lf 140200686117051) (lf 1008922876307046484) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 1117019166726881382) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 891813891356016662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 7453376406470775062560) (lf 11074183301)) (node (lf 1044936280432230564) (lf 981901273039798283) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736546106338197510) (lf 9372062981116543303732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 8781325793804024987656) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957261) (lf 136348502523915) (lf 909835988728627270) (lf 5435957261)) (node (lf 3557187603) (lf 13691617308) (lf 3557187603) (lf 3557187603)) (node (lf 5302214727) (lf 8265096210403906191418) (lf 5302214727) (lf 5302214727)) (node (lf 7047094321) (lf 6125012663782550487052) (lf 7047094321) (lf 7047094321))) (node (node (lf 2214780937) (lf 123156846174304) (lf 2214780937) (lf 2214780937)) (node (lf 136902151184567) (lf 1144037459110920220) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104419007622332438) (lf 136354744336504) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884563640414) (lf 855785094202769428) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6644129827) (lf 1144014369366392843) (lf 6644129827) (lf 6644129827)) (node (lf 175926223028256) (lf 1117015864433901664) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364418591) (lf 1103475377126588436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 7674755344256643710998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122437) (lf 3490139) (lf 7674755351953225105444) (lf 1122437)) (node (lf 97318390292645) (lf 125358687969366) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712327) (lf 8486367065097252634678) (lf 1712327) (lf 1712327)) (node (lf 9076870068535266394310) (lf 7453223270889304653832) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027202705) (lf 105562444922908) (lf 8560199081786545356862) (lf 14027202705)) (node (lf 169328347856916) (lf 1144013269854748700) (lf 169328347856916) (lf 169328347856916)) (node (lf 8781650092566125297862) (lf 9150620990736868098106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 7453232280287582666764) (lf 1859763) (lf 1859763))) (node (node (lf 981886983751221386) (lf 864790088797028363) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 1144013272942362676) (lf 105015911276699) (lf 105015911276699)) (node (lf 1761493) (lf 1117018066141511764) (lf 1761493) (lf 1761493)) (node (lf 1148553160883421374) (lf 6272586621870053474326) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 125905692565667) (lf 1035930177937129530) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695649) (lf 9371765743541136310324) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144037465621446862) (lf 1103489671851704356) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260711) (lf 828755800259641370) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 8191093047033168429088) (lf 1335429)) (node (lf 12282290339) (lf 1008911878707740736) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 1008918478797406260) (lf 14161633475) (lf 14161633475)) (node (lf 17248821409) (lf 1103509466953613406) (lf 17248821409) (lf 17248821409))) (node (node (lf 112711552835717) (lf 3359091) (lf 8781650069469870669862) (lf 112711552835717)) (node (lf 4228243499) (lf 1144034160575987723) (lf 4228243499) (lf 4228243499)) (node (lf 12175256455500754599946) (lf 9150548930943806783542) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 8560145008904202862600) (lf 15235375275) (lf 15235375275))) (node (node (lf 3557007381) (lf 126450682527755) (lf 3557007381) (lf 3557007381)) (node (lf 65424633159703) (lf 954868679756480540) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 9150566950839874437184) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 7674521155976508391444) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858207) (lf 1144013269854748683) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211743) (lf 1008911881190768704) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066955) (lf 9371954915616207143002) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 7231871356900223533078) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 909828290536620064) (lf 4630585349)) (node (lf 15637733513) (lf 123158993305611) (lf 15637733513) (lf 15637733513)) (node (lf 14295801989) (lf 8265123228703135580212) (lf 14295801989) (lf 14295801989)) (node (lf 1099005867797004484) (lf 8559955857719852957704) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1433745) (lf 3383707) (lf 7674737344151785357360) (lf 1433745)) (node (lf 1369129474381430800) (lf 136354743804024) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510062301325) (lf 7822284280641524072506) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452495) (lf 6493920523659648335884) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5838659603) (lf 105564659515403) (lf 5838659603) (lf 5838659603)) (node (lf 135802505322663) (lf 981902372551442460) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804037) (lf 1117009269511618644) (lf 14832804037) (lf 14832804037)) (node (lf 16712016057) (lf 7674566191972782178324) (lf 16712016057) (lf 16712016057))) (node (node (lf 12886220944) (lf 1008906381149601846) (lf 12886220944) (lf 12886220944)) (node (lf 105015911309487) (lf 981902378054402134) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 1103463281693196296) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1044936278686892054) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3375445) (lf 8560199065293870940192) (lf 1105927)) (node (lf 1044936280432214152) (lf 1035944469373550603) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893165251) (lf 8043618185729653817398) (lf 13893165251) (lf 13893165251)) (node (lf 128108608643271) (lf 7453178234893030866952) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3288604689) (lf 11543863324) (lf 1071965575314260038) (lf 3288604689)) (node (lf 12550840499) (lf 136350985551900) (lf 12550840499) (lf 12550840499)) (node (lf 7449731143) (lf 8043744288718243676218) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091))) (node (node (lf 153933775552520) (lf 136350985674872) (lf 153933775552520) (lf 153933775552520)) (node (lf 16711622837) (lf 1117019159478976540) (lf 16711622837) (lf 16711622837)) (node (lf 16577716439) (lf 1144050658485190776) (lf 16577716439) (lf 16577716439)) (node (lf 141304358953183) (lf 936849887495585812) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 15235063971) (lf 864793392365174842) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 1117019162968784998) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195735) (lf 1103489670777962516) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326235) (lf 8560289131788860375062) (lf 3326235) (lf 3326235)))) (node (node (node (lf 221195) (lf 3318163) (lf 7453277330577507614758) (lf 221195)) (node (lf 95119232770189) (lf 1035945568885194763) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630345) (lf 963882482657837110) (lf 1630345) (lf 1630345)) (node (lf 9076870068535266164902) (lf 7453232278088559411208) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812127763) (lf 116553869918219) (lf 8560226109981379395658) (lf 1812127763)) (node (lf 103915996995749) (lf 963870381587218460) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085573325) (lf 1008918479602712640) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 1044936278015803404) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 954862086377865268) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221082) (lf 954863188104085558) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2040023) (lf 8265123247394833252438) (lf 2040023) (lf 2040023)) (node (lf 17249018081) (lf 8781343815899115896854) (lf 17249018081) (lf 17249018081))) (node (node (lf 12148056197) (lf 1116994970222805003) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 8043618184630142189620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 193520556818512) (lf 1103509463195516966) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195179) (lf 855785094605422618) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 7453340374375221149722) (lf 548869)) (node (lf 125905692565637) (lf 112163072041024) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 918839889179967540) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 134703329247300) (lf 15101321437) (lf 15101321437))) (node (node (lf 1400971) (lf 3490145) (lf 1044936279760633894) (lf 1400971)) (node (lf 846773498580123812) (lf 1144031962157006934) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1908933) (lf 1144026467752984630) (lf 1908933) (lf 1908933)) (node (lf 15638257893) (lf 7453277314084833198088) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403111059) (lf 119852807454727) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1144014369366392860) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206673) (lf 7896161332227578953792) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 8560199054298754662412) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 981883680853491723) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 1116992774689718326) (lf 12685107381) (lf 12685107381)) (node (lf 136354475983060) (lf 1026943874704867414) (lf 136354475983060) (lf 136354475983060)) (node (lf 3187075) (lf 7010483406417541988374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8560036935707285307424) (lf 1204363)) (node (lf 127005875298467) (lf 1035933476472012864) (lf 127005875298467) (lf 127005875298467)) (node (lf 178125514752004) (lf 8043735278220454035508) (lf 178125514752004) (lf 178125514752004)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779))) (node (node (lf 139275) (lf 3375481) (lf 7453340383171314171946) (lf 139275)) (node (lf 11879702699) (lf 1035951066443415563) (lf 11879702699) (lf 11879702699)) (node (lf 14698520779) (lf 9371927874227233570870) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 8191264170624869285896) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46731190509573) (lf 139646432673803) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503480342) (lf 1116998268757737500) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430134419) (lf 1035953271506518080) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7305604288900155785236) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830097) (lf 864791188308672523) (lf 2214830097) (lf 2214830097)) (node (lf 69823216672799) (lf 117661435789398) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253867162) (lf 9371981937213971415130) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260681) (lf 7453250300183650320406) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 7305766425083811184672) (lf 4630814725)) (node (lf 15637880997) (lf 136353133158520) (lf 15637880997) (lf 15637880997)) (node (lf 125908377182341) (lf 1026943872423166004) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 9059926027) (lf 8191291214212866113584) (lf 1695879)) (node (lf 11879686289) (lf 1117019160754192486) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 9150449853951027707962) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 909361) (lf 7453151215494289850380) (lf 909361) (lf 909361))) (node (node (lf 118209782145171) (lf 116559776407636) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1008926169741606940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 125358956970074) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 828753600833699860) (lf 2007261) (lf 2007261))) (node (node (lf 2617548835) (lf 1035927978913873974) (lf 2617548835) (lf 2617548835)) (node (lf 1144019871287689398) (lf 1144031964640034902) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 69825498701911) (lf 1103509461182251016) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 8560145016600784257046) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122439) (lf 3359063) (lf 7453232293481722200100) (lf 1122439)) (node (lf 10994520702000933650442) (lf 1144030862041055243) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503909063) (lf 9371783759039157452854) (lf 15503909063) (lf 15503909063)) (node (lf 131407143526599) (lf 7010483398720960593928) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 100059182235659) (lf 1044949475108126800) (lf 11879456909)) (node (lf 12282388627) (lf 954862082686615580) (lf 12282388627) (lf 12282388627)) (node (lf 16040730831) (lf 9150566947541339553850) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 828750301761896460) (lf 2007267) (lf 2007267))) (node (node (lf 85232590831888008332066826) (lf 819754097288069172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 112162267037748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976631495) (lf 1026940576035717204) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310388927) (lf 8191246162823429537812) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351717) (lf 981886982408585274) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 7822239241346715402292) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610245099727) (lf 1103512760522489876) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 7305631313796454940698) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548875) (lf 3391797) (lf 7674755346455666966554) (lf 548875)) (node (lf 56628540203047) (lf 954868683447631936) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570617411) (lf 1026926280236859444) (lf 5570617411) (lf 5570617411)) (node (lf 15101321377) (lf 1103509464806129726) (lf 15101321377) (lf 15101321377))) (node (node (lf 9887580933094851559428) (lf 3457383) (lf 7453376409769309945894) (lf 9887580933094851559428)) (node (lf 846773498580074636) (lf 1008926172627337306) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712265) (lf 1026937275487518774) (lf 1712265) (lf 1712265)) (node (lf 1908967) (lf 909828288926007304) (lf 1908967) (lf 1908967))) (node (node (lf 14161240211) (lf 123151744991239) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 963872580610506780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 9150539929242110165056) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 6124994653782087483412) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228128799) (lf 125356406300724) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 954865387127341114) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275530) (lf 1117018066275729494) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 8191075027137100775446) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3309887) (lf 7305703374689027883040) (lf 1597587)) (node (lf 11208532105) (lf 1144019867529101376) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289283) (lf 9150539922645040398388) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 6493920521460625080328) (lf 1892579) (lf 1892579))) (node (node (lf 385035) (lf 3473785) (lf 8560199070791429079082) (lf 385035)) (node (lf 11745452199) (lf 1144037459110920203) (lf 11745452199) (lf 11745452199)) (node (lf 8043708269824413548682) (lf 1035953270835429430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291535) (lf 8781695088973470040072) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 98966046916740) (lf 98967590363188) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091735) (lf 136353133035548) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 9371981922920320254016) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 6272613642368306118676) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293661) (lf 954863185621057590) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251522628260181950494) (lf 136353133461624) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305051) (lf 1144039664711090272) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 7674638250666331865110) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 8560145022098342395936) (lf 10000375941)) (node (lf 15637815433) (lf 963886877550231636) (lf 15637815433) (lf 15637815433)) (node (lf 56630687883331) (lf 1117018063994028084) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616103) (lf 7674521149379438624776) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1140957193) (lf 116557292929035) (lf 999903583229689918) (lf 1140957193)) (node (lf 1466419) (lf 1144050653250650123) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 125358017298490) (lf 5436465223) (lf 5436465223)) (node (lf 860241) (lf 8781316788803793485836) (lf 860241) (lf 860241))) (node (node (lf 117659959222406) (lf 119858310889483) (lf 117659959222406) (lf 117659959222406)) (node (lf 12416639157) (lf 1144034160575987740) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1117015866581385312) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 7453250299084138692628) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 1116992771199516683) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 1117012565899018330) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 1103469879568367636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424537) (lf 8191246163922941165590) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3359067) (lf 999900283352629284) (lf 1122313)) (node (lf 12550791339) (lf 1008923973335646294) (lf 12550791339) (lf 12550791339)) (node (lf 1630405) (lf 8043645207327418089526) (lf 1630405) (lf 1630405)) (node (lf 135805726941351) (lf 8191075019440519381000) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14026940553) (lf 102263909990428) (lf 7453376422963449479230) (lf 14026940553)) (node (lf 1482805) (lf 125356405587996) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 1035953271103864890) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 6272631652368769122316) (lf 2023635) (lf 2023635))) (node (node (lf 102264984453258) (lf 837768490630152203) (lf 102264984453258) (lf 102264984453258)) (node (lf 11584834533905444192282) (lf 1008905284121002036) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135804116066455) (lf 1026943874570649684) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708850118846) (lf 8781559987581718446100) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12148056227) (lf 1008908580441292858) (lf 12148056227) (lf 12148056227)) (node (lf 106115557171361) (lf 1026920782678638644) (lf 106115557171361) (lf 106115557171361)) (node (lf 1008928926708973774) (lf 1103492970118201376) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162407) (lf 7010510430214329516058) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 8781650062872800903194) (lf 1106053)) (node (lf 10847144912193109417990) (lf 981890280943468608) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624729795) (lf 954875283268862004) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1103496271471706186) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 95117487743109) (lf 3309935) (lf 8560199068592405823526) (lf 95117487743109)) (node (lf 4228259887) (lf 1117012563415990362) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 16040878283) (lf 7453340364479616499720) (lf 16040878283) (lf 16040878283))) (node (node (lf 3556941843) (lf 15301050379) (lf 3556941843) (lf 3556941843)) (node (lf 30239992635415) (lf 1116994970222805020) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 9371909865326282195008) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 7010438369321756573716) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596059) (lf 1116991671687872523) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 1144016571477246010) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765570287405265141786) (lf 1026943874973302874) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3449251) (lf 8560027923010472411158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3440961) (lf 855785095008075808) (lf 872488965)) (node (lf 15637815463) (lf 117661435486294) (lf 15637815463) (lf 15637815463)) (node (lf 15369609413) (lf 1026938374864945204) (lf 15369609413) (lf 15369609413)) (node (lf 1859747) (lf 7453151213295266594824) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 1044936280431722544) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 126459139154022) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 9371981917422762115126) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023))) (node (node (lf 116560313360516) (lf 102266124582923) (lf 116560313360516) (lf 116560313360516)) (node (lf 135802102669463) (lf 125358553333788) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531270608053633044) (lf 1008922878454530132) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 25233924200) (lf 7231844334202947633172) (lf 25233924200) (lf 25233924200))) (node (node (lf 53330676293649) (lf 981884783385329718) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691372719) (lf 125358554054740) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 1144040764491153510) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 909828289865531414) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 8191246169420499304480) (lf 13221666949)) (node (lf 1044931881714614408) (lf 1008922873824018516) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027736550504384708614) (lf 7084387493895012302902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029808136231) (lf 6125012661583527231496) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 139647037456395) (lf 936857586492899398) (lf 2214731785)) (node (lf 3959873587) (lf 116559775957020) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 1026937275755954234) (lf 6375989323) (lf 6375989323)) (node (lf 1657385142991847472) (lf 6272586616372495335436) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2214764553) (lf 15302230027) (lf 2214764553) (lf 2214764553)) (node (lf 16711622839) (lf 126459138850844) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248573974) (lf 139653279219838) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1720444884563640382) (lf 882806691967041556) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11208532131) (lf 1144014370239397942) (lf 11208532131) (lf 11208532131)) (node (lf 1441187619047604256) (lf 126459139424358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424664121374) (lf 1103478675661520916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244315) (lf 8191264178321450680342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187977) (lf 3539291) (lf 8560199067492894195748) (lf 1187977)) (node (lf 103915728511147) (lf 125358687567883) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077639) (lf 9150449851752004452406) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266394278) (lf 6272640657369000624136) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7674638256168252833928) (lf 13691314204) (lf 7674755370644922777670) (lf 7674638256168252833928)) (node (lf 1387137825643986964) (lf 837769590141796380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1712209) (lf 9371981919621785370682) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7453250294686092181516) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 112162266054667) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 837769597792239670) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711868629) (lf 1144039663905783892) (lf 16711868629) (lf 16711868629)) (node (lf 17249067257) (lf 828747003898052630) (lf 17249067257) (lf 17249067257))) (node (node (lf 12148121765) (lf 1035930175722176523) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 7084387492795500675124) (lf 141300197630113) (lf 141300197630113)) (node (lf 1144036915530088654) (lf 1103509463061299236) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3309863) (lf 7453250302382673575962) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 828753601639006240) (lf 1597573)) (node (lf 15503515811) (lf 1008911876090232843) (lf 15503515811) (lf 15503515811)) (node (lf 15235375299) (lf 125358017249332) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 1103512766159634536) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 774698310208405636) (lf 3391859) (lf 7453277332776530870314) (lf 774698310208405636)) (node (lf 7449468971) (lf 1144034161448697946) (lf 7449468971) (lf 7449468971)) (node (lf 120410416455883) (lf 9371909859828724056118) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973761226) (lf 7453367386077380771848) (lf 15973761226) (lf 15973761226))) (node (node (lf 5704491029) (lf 136348502523932) (lf 5704491029) (lf 5704491029)) (node (lf 11437260579116744491030) (lf 963875879145439260) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14295916739) (lf 1026943873228472384) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8191029990041315360788) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 837769595309211702) (lf 1318945) (lf 1318945)) (node (lf 69823350956087) (lf 125357211877440) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066907) (lf 1035953273251348570) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 936849888300892192) (lf 1409392645)) (node (lf 12416589989) (lf 15302492295) (lf 12416589989) (lf 12416589989)) (node (lf 15369543813) (lf 1026940573888233524) (lf 15369543813) (lf 15369543813)) (node (lf 1099005867797004452) (lf 5903633718300100444168) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1695889) (lf 3408255) (lf 7674755358550294872112) (lf 1695889)) (node (lf 11879702701) (lf 139653278654590) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 7896071256936496496698) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773452463) (lf 828743704692031500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691241495) (lf 13691617291) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322647) (lf 1008923970718318620) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803989) (lf 1144030867275890772) (lf 14832803989) (lf 14832803989)) (node (lf 9445854497302812360888) (lf 8191075026037589147668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15033704592) (lf 1008906378532012043) (lf 15033704592) (lf 15033704592)) (node (lf 140200551866551) (lf 1008923975818674262) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 1103472077786349576) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 1071957876451164182) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3391829) (lf 8781559994178788212768) (lf 73735)) (node (lf 1400875) (lf 1117009264881107028) (lf 1400875) (lf 1400875)) (node (lf 14430036163) (lf 8264979114614571089974) (lf 14430036163) (lf 14430036163)) (node (lf 131407277777095) (lf 8781343808202534502408) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088337) (lf 98965106622492) (lf 936859785516154954) (lf 5436088337)) (node (lf 12148170915) (lf 819754091852234780) (lf 12148170915) (lf 12148170915)) (node (lf 7449862223) (lf 1026938375267598394) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7305604284502109274124) (lf 811059) (lf 811059))) (node (node (lf 153933775536136) (lf 136350985551883) (lf 153933775536136) (lf 153933775536136)) (node (lf 16711688377) (lf 1144040757645852700) (lf 16711688377) (lf 16711688377)) (node (lf 14967038103) (lf 8043744303011894837332) (lf 14967038103) (lf 14967038103)) (node (lf 141304358953151) (lf 999900282278887444) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11476983971) (lf 112162668757003) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 1144050656337707128) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195727) (lf 1103490770289606676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 8781695096670051434518) (lf 3375389) (lf 3375389)))) (node (node (node (lf 352267) (lf 3342687) (lf 855785095410728998) (lf 352267)) (node (lf 97318390243469) (lf 1035945571368353878) (lf 97318390243469) (lf 97318390243469)) (node (lf 15637995657) (lf 1008918478931623990) (lf 15637995657) (lf 15637995657)) (node (lf 9076870067985174806694) (lf 7674593206973476683784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 116557561364508) (lf 8781587038866296668234) (lf 10134659219)) (node (lf 103915996995733) (lf 981884780365135900) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101206735) (lf 125358017347648) (lf 15101206735) (lf 15101206735)) (node (lf 2007253) (lf 7453340366678639755276) (lf 2007253) (lf 2007253))) (node (node (lf 10477894764999764770828) (lf 963869285364187188) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 855787295844155546) (lf 963870387358842934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843413) (lf 1026940576169934934) (lf 1843413) (lf 1843413)) (node (lf 17249018049) (lf 6051252714582900473878) (lf 17249018049) (lf 17249018049))) (node (node (lf 15369412773) (lf 1116994971498381370) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595480224) (lf 8264979113515059462196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 193520556818464) (lf 1103512761730449446) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244331) (lf 909828290133966874) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p41642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4af657b839f16114aee0e38210a5730b0c06552a780da4a9a95bc31923cd4ad603f9200a567211c3d052b18faa2122957c40d093947fe8ff80b6a55b0a6c8f352ab9092215645b8854a553021c15380caa54f158c0a552a581ce032a951c05f016e1ed445a87a100e600148f4529d81e206fa425c3f303791ee605b87b50f7222d445287a110964a7422952a186760f3294fc06b0552032a94dc19500fa4a6a94ec00700e54a6e07e92998632480294bc03701254a5606c84d50f194a4e266805f081a1152948c0d909b6194c3c647bf8f7e02da947c753075d4a3605b928b8f6a22d43d080728f1b017c3c652898f6a02da8f4d1e904254a1694280b6913f22e444f86e2a27b015489e528786ca0ea28ffd1ff042d4a163dd882d912a20b28f8c015016e47c43c4528390fa200a940c0690abe052a421c8a5108549fe07f923c90a320c4428527d905e49ee43e87daa3fb47f405b52798f6e02da8f9c365016e47cc0b252778fd20f6a93ad22d0f6149ce28985bf0b2149c615583c884c301fc130526f87360f4a936c541092949ae45f882191722082934c8951001499e0479265900621f43d952278106039c13f92268fd322ac41b479190fa1e420dcc7e90371498e28791da8f371e6c4315261a2ca17fa92fc7050e65467e45f8871917221c240fd19f103d22ae45688aaa4bb1ef405b525b90da2224461485f9172217a92cc15105e9453e16982f48ff71fec8a782bca4af073c911d22323cd46be1e991af103d49561158342a4a7472c17952518e1e171c3ac524f85a60bca926c815107a22cc889524b85e6492640a883d11661cd2923c2d707460da2922c0e523c122ee45e88bb239d490e27380caa48313cc2f9523f81c61e5291ec069065e052291dc3e5227548e61319237816e47c43fe5235916a1fea919c1cf0cae0862918c0b723fe479a917c8a50fe548b645287a4a403018405b9201028948ae45e881ea453472c39951cda39a1cca3d7c8b70f5d489e028809ea44b01fc03181cf242a488e13192218fe2487e45b87fca3ff47fc3f9521d80c648528fec7b5116a1eb23cac0830092027a3c9c851016e1e543df47878fde1fdc3c387930f42213c8fe521b8f7202da3c6c0b70f6a1ee43c3878d0f42212c8fed1fd00e54866452884aa42f1fdc43e884ea42b073c1095213881a153422d521181e6483e30d81c4a41b183c2f9520b811e0af43d79209916e201a903c089240b13840655203914a1f12900c7c523ff22943dc480b8f26202a8fec00708a9478604191e08f8322d43e051fb912a1f628f6d1ed0fdd47e615a8346a3ef22d43f747d5916e1f52423c8b5108d47d605b91f38faa47c645b87b6a3c70fa41e447e9816e478c3f44173810a05ca8f7c0ff02911f1e3e388950fe947b645a87a0a3d71e4c3fb51e98fee02dc3c987bca3cf073c10851e5857a02dc40291e3916a1ed28f0c04f013d226605e83cc8f331e6444c51dfa2361cc288fc1ff22a905d60428174903b1c1488f479d8f3a20728eec2f52323464440f51db8a66218c39a879b8f3622c28ecc705239e1e7e3cf88baa3af06ac2ff51d586d21b842c851d382c6060a8e8c86305a61e6c40982f4a39f1c143ac517fa2fe207a8e6c2f5239722a4407c8b9101d47264548734a3871c048e1479791561e5c41b83d28f3f1e7c4538734a38f0aec1e951c58a1a14ca8e1c2db0615470606485f4a37f044c17a51bd91761e7c40682f4a37746642ff51b98dc20bd28dbc7050e6946d60c18adaa36706bc2ff51b1836a17fa8d7c79f106546b62ff850d110a46ae4308532a3531e6c44385fea34f221c3cd883907a946962878590a3471c443ac51a1836a0f528cfc79f10660f528cec3d50646466e4198817917a205a8ccc85f1172220a8cbc1af07a946562898590902320441ea8797106d464e45d9191917a20328c7c2d105e946362d9874ca317050c19148a191421b8a8c4c7e310c322b4430486f90de22f43ef5187821e043437c47d18f361f428c2c875111220928c1c8bd10dd4606437917f917a229a8bec16315b545ee3cb881b064545e642e8867917a219a8bbc7e322eb22b440851738e2e45c60a18552a2df0ac4139516d8b72110425f516b8b66129c25f51698e62459e2fe9165915622b4442463d8dfa18f28b1c7770e7d4586388839f0641457e286853084f7076413d8272a2af13bc8ab515d876a0df22b3c56b0ace04428adc5b5037d45661808103025d187e20b861ea2af156c2f751558e020d641c58308a2a703fc09751519aaa1a0c6a9514f916a20128a6c3890701452e3bd9149871a1d328a3c0bf037d45164269143912a1f1a32ec65d0cc61be28a0c38705ba0c2289fc0c3018e00ca0eec1db03ba1be289ec305025d44ee07581bca27313cc065452d820a14b289bc5b7098944d607581bea2670c1409b513181fe04c2897c5b7099144b605d81c297432e841c48cc6a25703c41665129855a1b0230fc08909d212ba30bc61f0c2e1d32893c70103fe1912892c1bd037e1e04304874c8963022420a84b109c212ba0efc1df04e5448e2db874ca24319c488544ff89fe141c065511f8e6644763ab911b914e446645e88baa22f1c2439a5115821e05c2889c70b0e69444628f85210065443e36d82f2a21b0b5c1ca8366a217077c1578228a21316fc883c5130b1d) (q (ReplayFast.packedGroup 6 0x1f418c87f7241b41a412290a08fef034c03181c7008208443fb887d0f66024a8abc29700fe073c8ab8f7b1da60d9413387ff114a1fb47db81cf048a3e548f3c04103d5455e18c81cf00fe018c14b9222a24b0a5c83d8ff11f423bd403f819506ca03f406982650ffa200c45b887d100e1f6c0b28179204642c607587ef8f8a0af23dad09308f2423a202c297080a018c3da8ff71f4e01f40ca83190fde40a406e90a104a20914247847d215e41a485590a9038e133c96647efa1421fbc070848f21551fbe12890b1215e1fbc45a88050092038c04180a1057a0f3c36a81c10a0242aa858c063048a4aec83447b5852e1ed47bd8319212f073c62ec07f00c6488a3dac1cf00fe018c14b836504ce1ffc3fe88a5116e1fcc40387b501c24adc0e78063052e3edc7ea82511fb211e410986531f951ed6031829723ce4b5c18c8c5d01c61e5402480830142091412882871fb20e340e086d50a023f52202cff1080a03842479092880b41ec1b284048f17419c2e0c2452105101602480e301060a5c05087bd0ffa22dc40382bd079e0f44841902304a2070484b85010daa424a0f4c40503d2423485c9007214e3a5c7e18063052a01f40e780d90326055482480e5080243cc13187fd116e1edc40392c9057a170487845cd80fa49f20f4c40503d241f483d8e7d1fe23e8403f8365032a03f43da816b0b9a01fc14b80e50f7a1e2c20090948f171ff445b88290f6e1e2a3dec07f04c91ed61b2807f052e49a22e6c15520450fd61fa9201028a17443e492e1075d0fd62e785cd250a0eba0f4c40500c60a841fa92d706323dec7d68e4d1f4e01f40ca80d906ca073c13387ff0ffa200c45288b710fa1e943f687b7100e20a43ed80b7099607a42c487b51fae1ef462ecf8b0fd70f4415e47bd832a03943de87c5879e06f23dec2a107561d3c90647b581b202dc96484db1faa3f2c2368fc9007a01ca0f4c07d02d603e400180fb1e36013c09782ef060a07a47ca43f58542018c1fa8ff700fe495a1fac2a100c601f49108083213e3e9c7428e0102aa036481480e52142054c7a7804f014210041fa87bd0382185430d861d0e9a12fc1818541026d100630781be87eb0fd40e084010ef211363b886ed0d49101696f8405089a41f483d8e7d1fe23bd414b807f06ca0364132880310fa1ecc94b478b81b2017c14b80b72592174484983ab0b830f3c908444d86324b9c7bd4405a5be4b6496f912500fa0654202907d20f639f47d0829706ca017c07e82650ffe1ff445288b70f8a20a40a29287075e05542e783cf20464bcc84a4405832a01f403182a10b823a1c84f8fad1df20d940e780fd019e00dc13387ff0ffa229445b878b0f8a1fcc3db8015028a086405b8405089a151432384cb217611ae036846a8b830a84031807d24420a840ca807d0b123e9c7428ef702aa036481490a10f7a170430790b1038a455c2f780f32152151485584cf253517060ca82a102a63d3c8508155205200dc031807d215a17040e0861d0c361dc4855871925920d843da82ef060a22d483487eb038e07a22e0c0d9032a0a840aa902900c601f42e0861b21564a2c96447bd81fa0a84031819500fa16241e783ef0f7a42b430790b118ba17bc3a78545075a0514417d20310551ef607e82a100c6065403e92e3075a20ac41788a510fa1f143de81450b9a02da971c2a10ba2173c94d45c185424b8c94d85d10b8232b2971c5cf0b7e32b296fd08d2172401c8538e971dfe018c14a807d039e036401b92e504c54496975912525b33fc47708ff700c60a8403d9256a24b4bac96f807d032a4ba40ca807d0542449484f8fad06ca073c07e927d82d649ee3ec8266a24b0a84031819524f60f3c93e80d925b64bb477b8155006e40a40a983ef07ea31743a783ad25c620aa858c063099613bc27991ff2152195c8584c5d8c1e38041509125228e03cc2fa90ab0a8a156c94d84cf21511d4615085f30be2132c2a2929a87eb0fbc1bf8f4f07ea42b496c8c5d06b20d7c5f58ca5229e205441e88b30ea2329c3b887030e691d463a88734a5b316b42d4852b0a46147430a813306b6161a93ec19500fa3a147268365250e03f493e816aa4f74b6493d92f725b64bb40aa92f4a5ef3a141b28c5716f20e241bf527b87a24bb407e927b25eb40a4979c60f03814bc62f985f525df148c2d5527b8542018c0ca807d06ca49ea976c2a100c601f47d3922186ca479c9108264a5b3100496c8b810d4a0a2c37687450ee14bae9758ff106323dea975c07d032a4b9c974d07d20f63e8414b836501fa05ac934c2650fb349a43ec52e780fa018c15083191f5a39347d38ed301b20d940e7803704ce4b963ff92e3914a1e9403952df9ffe433496b92df21054b8643e882ea5b70a840318195250e4b6c8f352df8542018c0ca807d21423edc1b280fd24f7479c0b5927b0fed4b763a1874b07f54b6e3f988a510554b662d685a90dde1d0c3b84401880216a46378ca7073631741c186f50d4910063a586a506fe1bcc2d68c5d18de0e6c65343f988021d141fc52d7a1064b5618c8fb6a5a7171c5de48579062215a968c8a50fda07aa3c8c0150f221fda967c02f08914b3632991e8a46f48dc13352cb80c6084a964c0e109a202da963c245050d1eee3dd80b6a58b03d4961c4e301954b0607a92bf89ca032a8fed1fd0125) (ReplayFast.packedGroup 6 0x41ec83e8365053a1ff477a80d30f7a1ffc400922d105a43bc1e783d1204644ec73e9121806e01ca3fecff1211a065483d829d06ca41f405b83132242408c1e883a90ffa20a2890cff1032a0d94072829d037a1ef41e78801105a0ea288ad22d00e50fd60ce83f484cb0a4c1324003853a000a885c07b241543d603d91fc917b018c8f448b980c647fa45bc081252922d614a92908f0f01943c348ad853a455a452c081255d228e150929a91430194919489d89ae484a44dc06d2589225e03d9296912b0a6c912488f80aa44ca039c05f00e5059603e81648423018c108409380f6024a131c07f04c5059e03e816682d701f40b5445780ca115a22ac06508a91266040849888a70194229445b80ca116a22cc06508b105a603e8168842b018c10a421980c6086210bc063042d051603081448937020424d409180f6024204ac07b01291276040849c911322b4450486b915a21aa40dc8ad10351f3e45687ce8fc322e43f047ed914a1fb2429c8b525111e1645a8784907b22d4429483b907a20ea413c83d104d205641e88148fcf20f43f347d3907a1f4a443c889110d21d6444887490db222443648639112218a3f2c8890fc9223644d888e8f1f22f43c7487f917a2232418c83110fd2116418884490fb21f444b487b912a21ea3c4c8b70f11210645b88408dc7228c371478f913a1b8a00ac78f00291e263c480148f0b1e1400a50ef86ca065414e83a8a17f018c9565099810e45ba401c6fb22c51fee02a915884f7021c13d44af811212ba052c083014918fe37e863e861b1c04186430f8e020c3a3edc06b224108a6035822884e7021c13941df810e077a0a7c069029d028604180a0813f020c04f40a38106028a0a6c0690299052e034814a8c8b1bf432246418dfa1902321c6fd0c85150e37f854286171c0418543118e020c42184c70106111cfe37d873e8f6b021488a4171810a05c20b7c08502dd1e963809140880b01ac88542678ef21d320f4c2b92485052603384cb01960ae484c84d309ba1ed205bc1e9016e052484642658ff6098a109c4db0ac643ba0a4d2671ec6401c87a8e97217201a40a78149032e157c87941498072036403e829500c6158c2af90ef218243ca05bc1e9016e084c0a48ffb20fa427c77c807d032a0a841b281cf04ce200c43e87db080905268929267052e01fc0a48f291fe2397401c81cf01b242fc1314149a4ce0a5c034819506ca09940a4829700fe0d940e782670ffe22943d2806301f2455c92b80d924123b1c01b8072a4af38dc0bd8e2484cb01fc77a8f4901f605ec13287d902c9084e0f482131ff641f484f807d032a0d9415081cf04ce200c43e87db16c640c492b8f5324cf03fc3db525780fa03ec0bb8164842702dc0f48213224b3fdc8928e84a44718d401952158f061d32892d12520f547be12390aea24b01a40a480ff1e9e00e40a78063032a01f414b80d90ac6157c85490ad2183136c9464213816e07a48608069224a084c72e8fe902ae47bc794421380d248548f78212a42b0a5c03f81cf06ca099c3ff88a50f4a018c07d915702ee39ac06c9209807201ca109c1cf1c6e3cec06c83d1042544960348e7d2046055c8f78f488ffb22dc3fe87bca18307a45b1c0690292006c5b150bf80c64b923f9c0e50106027c0de87f3071a0a1a5b1c0e50106028404f81bf037a1e042db838d0e9a1b9c35247f381ca020c050809f037e06f414187812245084e1b2807f052e449205bc1e904263fec83e909f00fa06541b282a1039e099c401887d0fb602dc77c8405880a1ede0348148880b01f407c80ff02ca05ec7a940b7a13e0a8403e81cf06ca099c3fe88b70f6e1ffc45287f3032a1e5481890b300c601a412892152186194c85d8479217e037c05b84d1218215ac0a7421383d210141098b63241148861229068a41340a41e88297214201a48f7824520d2071c81480dd1e9e01149044b63852e01a40a7814901fe1e5477b90a11e9e00fc06980eb048a41a40e39209079e2d8a904c2bd25a220225b1c57903890a1696887fe84270a14109480781f203fc8ab87eb8fd605e40bb8ec68fd73bac0bd8f3a811f0914778400380fe0d94133880310fa1ecc8ab8003011d0fbe14b83ee84271fac7ff81cf00fe0a5c10982628fd7073c03f829706ca099c0e782130ffa22dc4038297207a0fbe06e87ea84271ff445b88070ffe22943f98063052e094410983ef01c2037482c87efa0ba11e4329905487df0a5c15e83d120ba194c36a905508f24162142c1cf00fe0a5c03480eb029203e408480ff07061e541428ee101a6098c3fe88b7100e1fba142c1cf00fe0a5c1b2915704ce1ff489d88b7100e0a1477d817b1eb50a161e7824507de0d6414282bd16c6034c08e8ec6a2af01fc0ca836524f605923cac0eb227644d43ca8781071a4b1c1fd4405852e41ec7f88365080a408c1e880dd06ca0a5c841807f048a419c0e491258ff6099a6fdd2090ff9101603f80690292009c00d80ff1e92101477a80d3007e05ec9338264880b03ac6fd913b226a1e540508781071a448a0f4c1e9080a423487ad0b9214e433414a825121ea489432990ef08f21b548784405880a3fec83e909f1f5a01f40ca836501fa0a840e7831904ce1ff440188b710fa20a43ed928702ca0f3c0d4913b2061101614b8405224a455c7fb8fa71dee))) (q (ReplayFast.packedGroup 6 0x6e62658f6909a641cc7b7414981ba062c0e78063052601fc0a480bd01c603a471b8ea502ee03ec0b2836302a23934197814f078a158c2af83cf1d423a9c26d85fb037105260e782930292098a3e2d0fd078912162be83608293020c06e818b039e018c149807f0ffe487c941922f24f208441898149091e38dc0a88e4d00d2053c2af92851d4e137c7554149839e0a4c3ff922f04220c4c03180dd00fe062c90f9279029238dc752815109a239340f58ea682930a4c3ff922f243a094412281491de907ae2af814e82930a4c3ff922f243a073c3f681eb02910a16209846a84cb00240e78293090a036413282851e0a3baa142c265090a002405b8285017a03cc06c81cf05261f1477d8f05806e0caa3e2cf0901b20a4c1f2927f1bde1eb444b81cf00c601fc7818ed3032641b41b183c9078a0c4c85f91eb24ba134426987c51e0941b603f8261243e49e426892f31e093c260e7829320da3bec784923504c541b606c829307ca37bc3d08f0922823b1a784c7a101b244826f7c1cf23ee48d43fdc21104c20c4c3ecc36307891f163b58f08850b00240e7848501b21f12132c48501b200240e7829300fe02dc83687d91e7640f414280bd01d2416462e927f1f16064c0e78063052601fc1318265243e0f3c366927921c60f2a1f3d1eb20ed0a1683680b700fe0a4c004848501b21f6479d81cf052631746f781cf05260f9c80d826300760a123ecc0630072054c7c5903d065e053c2b1855f20aa416c0cb90c08f171514323846a82cb05943ec826087cf0c14028878b01421fec09b8283070216e41f3874ca3df416426990e389a2417c3b5905aa0db121406c926883bb07741044f0187ca06f23f7c61d0e99121600481cf052602dc3f784851dd647bc7354485a0da03840698e251e0612147808efb039e0a4c1228ef104c6011c142506d839e0a4c03f906d1c4a09941e792331d1e39d41238ea90daa4844752506da47641b412490e321be11e487bd0ff1129438e36a90e2a0db073c1498efb246641b2783c2511e0d1fbe00490f70fde39aa943c653212e48723f7c7ef2079495e26790548fdf094482e88950fde1b5482c50f7801202dc93480e121ee3a9474780e507ca483a87ec2b90ed943de07080e5016e020c87e82450492019c44a90f708f243fe871865321a943f6070923b24ad43de87e86530c9e43dc91290fea50b0ae406584cb09e649740cb8ea6a4d349a4004527d880e1e4490e527b899e22f2934c0e5039e1f1603f87c48fdf09443f752658e461db292bc2550922437a8f7d1ef2467098c8f3c7ff0fda479a783c1cf0526098c44a8ef521723c1c14286d5008e3c0c2428f00a44b0ae4910c4f101954836143874b071e038c02780a1026e10d424784be8f8b1f1413251efa036091481e516d8ed60ae41e5507789b6497283ac02d02120c2c10450738572032a77ad0770daa194c83a847920e507ae02281ea82933db436a86531ed211e47b240098012408c05b81491cfa420c0ab8f4924fe05547d0478b809e04dc097809f014a00b4074916d04110f9e1f383610eee0f1a0a4c0092046037414980b702923bd40bc878b217301040e485c1812249941314149a04603740c585c11e920524841488f80fe0724132414981c6020c149807f048a49fc8338fa103920184131921f029249e22e0d0830526091483381c9008a47ba004c0b721723bd4069829300fe4834833888f1e9205ec01f80910f5a48d413180090b8239f40a990831f420cbc0a7855f0ac64254847819709b6214a447c88f2105484e07981be911f3bd4906906707ca223a906c29324170104904c1c923df0a1413151e990760f5285cd0b92105442e15c8763079542e605b880587ca03940de47bd8ef21c8c2f1876c8657098c88a87fe816f02dc3de832b1ff6427c85c81cf053a0d943fec31306911fde0bd915686570cac3de87f70ffa429c40290a0a163221c2fe48059dee40a41e88ff702f2034c14a88051d0a00dc88548059dee40a41e88ff702f2488414a80d30082442a3fbc0b70f7a1ff47fb832b1dee1fdc18988051d0a42c48505159a2b2052a858c03701a61fcc14a83130422071c83490b1006e034c03987a30f5e0242858c17b0f2a3d3a402d20d01a60a540e3821123ee20148585163879e44ea3fbc3411f4e0c4c069829500fa1fdc74281531e9e00dc8b181c720d247a41e7888f838215fc44751e9806e034c15e9133a22a20223fbc295048a1fdc834479581fe44f2195c7bd016e0c4c89987950f7a02dc3fe8ff7214e3a1403e819523d240a40ab8f4f062605547d380ff009e429c70082950106428494090ad23fe08440e39069065642a445a91eea3ff47dc40283eea3fb03a404f51e9852a429c0ca807d1c02018c19b8f4f0072428407280d9251a45bc1a981c4a2df183c30d90ad09a242aa8b1c2110fe747ac3d48072866f013c3f9432b81fe01a419b832b060a04d429d86f903ba106c019482984c2487c41451598e560d0a62ec31318b9450601c80728f2b1ef405b831322661e543de80b70626450481490a7214203741e88295048a41a40e3821123ee201415e515781f622b28a0c1cf052a3172899d0b91ff6427c892c29d06ca073c1a4c2610ffe48bc108434186821bc41a45097a42e11523fec7bd052a02dc18990968f7b02dc1898ff1211a) (q (ReplayFast.packedGroup 6 0x2401f824b048203c47a48f6d1dee3bfa7b6d1631ed93bfe14d8eff241641c27b6d0c325ae4b6a7a4c24b009609049128def0dfe48d23cac00910963a3c004884b1ffe002401f884b01e21e5477b91e68f2b3db489d403f80123fc401f8e7d00be495c81180d702ae05548418f491f4203fc93f9281211a42543ca84d109b6424c23a908e8833106c20c86f88f2b408c0c59237002207248f99067244e1e5292bd257210549ee4288452a4d30fcc9085257909600228f9c07f053a47ca91bc07f053a0d9491b523ba43e098291ac0ed0096092c1209225248a0b146f781c10142185c21a85b7097d48ce8f692caa12f425c96543f787ee0fc43a647fd839e0d943fe8b62a44b0a0491f4889911221cc2c7520da07a037c86f51e7a19a073c86051579d2e455c71b516f9c6e05dc73551418a1e163a89cc0f10379212e078884aa24347b410850ff8dda1cfa87ec2db0611438e12590a0a1ab13bc235503181ce4782778c7230ef2178c3b847958fd61e5476981791f151e56778879520623bea778cef102f2406a860d0c11df5431615682cca187073c96d83131df6499c860c7f71eb505967268e8f24fe404c71b836301f60592859c3e30789427e0bc90b9047e39d283ed25720b141ae314863ca06305e481e501385560f8c19783c49ff7062c0c98f8a8ff70a6c0e7807f00c6486c92e922f25061fea7e4cf951cb93eb61f98ffe9f2b092c7ff4f6d858a48fa7a9c06901953c260ca818b20913c1e1e783f321de0c4c93392d69e031dec3b74ef98b721d3277bc3e903793bd61e582e3070100fe01f90829d0f0aac9604def826204dc08183088f671b04356c62f0d4917062038452807f092c004c03f001242ca1f3c4db117907a603481e8866f101c3c44009807e0024850409189e60242195c2b92271099631486a4811f18bc33d4009807e3ffc132818b01ba01fc004829500c600fc0478e8f02ae05547ad8fb701fe1edc0a592810626158c8708149a17e0f9c86a40b7839e01fc249847d091e43fc86a927b21bd02463b58c5c811f1ab401fc0b7029200fc83e909f011e40c4048832b1d0d024677c907d05363fec818817901a242e4122906a811f427c77c83e524763a1c0678037053606f405e8def1c0100fe0a480b700120a5419b808f1fee3b840e7803f1e5249fc7bd809104c7055472e40919fee073c14a8ee104c609148f38fec807f03740be803f0b81023e047809102ae05547a7927f1f4d0256169836681230a540e78091006e3c02048c1571d8e49fc0aa8ed2811f03740478ef71d0a05e41228091008241a2048c24520d2071c04892d10f61023e7838095011e3c2204acf07006a073c0c5807d01ba067c14a806302a2023c7128e3702f242e402182631cea3a7c90f83050a8249e409a8027090203dc77a8ea4811f023c0bc80dd039e0a5413192830f660252783c1cf052a3c047128295039e3c04047c08f01ba079c44781a91e0d3c267128e4d007e49fc71b4f0181ba05e42e0433780120a540a480b7066e3fdc7708fe9039e034c13187ff245a48ec8908e5c866f002414a8063029202dc03e82651dee40a4069923b1d0a00dc19b8fa7065e49fc0a78f4f02f6157c2b190ad2152065c26d88530f5a024219bc07d03263bdc01b83e5066e4a32700c7a100e50cde8b781c080133fc4004907a829302dc78481491d0e2014818832b82ae05547a9927f1f59052678480b702923804742832b1e9e49fc7d3833702aa40a2195c80502ae40a20dcc0e9097a02820a4c1b901d23c2405b8f011eda06e40748f0101ba404c05b8149065649fc0aa8f95091a3f627cad27f039e0a4c13188950ffe194c9168fcb00e611b401e8fc88657062c06e80e9039e0a4c03f808302ae055478d8069065e053c2af85631ed63d9426d88bd0cae07a47b741b98372039478480b721863db40dc80e52186404c05b8149019a073c860927f02aa3f541958f950daa091c7ec50c183160334031829300fe43040ab81551e360cbc0a785630a8a3d9426787b8a18709947f450c182ae3da20dccf09016e3c040dc8f6d9cba055c794927f02aa3dea0dccf01202602dc0a480dd039e3db40dc927f02aa0cac1238f9486570a4c01d832a8373062c06e8063052601fc041815702aa3c6c034832f029e06e42a2856310a61efc7b287a110a201cc85dc00708a53db67b6927f217605547ec50bba4fe055436a8fd4a15f1bec3a64f6da15e055c7b650af831603740e7829300fe020c0ab81551e3601a4197814f0372158c45e86531ec93c0605b82651e023fa2784c48f1e1141de3298894a02700247f84f09816e3c2483e808300ce038c84f82512186404c44a50738a9a0512809c64f0ca6431491290ba9e133c2485582510daa42ba784cf09201e094436a90129e1301bc0a44c5d85721b023f6c02d04111ab6247826501ba062c00481cf00c60a4c03f923921be133c23e90d48293099400480b702921ab405e80e301d23a9402780dd0316073c031829300fe48e40e7829309a2134c7538eab0ed631741e683cb070a0e0416e82eb025d1ab605b800904ca05243f680dd0316073c031829300fe48e47848ea50996225432386ad1d560ae4360876b1d4e136c836c4751d413c2604181cf00c60a4c03f8f05a4723bd626584cf09a63a84755806d20e51fb6122920d247d) (ReplayFast.packedGroup 6 0x59614d81cf049639ac0d881651c9a49fc07f8e9706ca0984400882d21de05a618987b682cb092c07e824d047e3aa474f8e7482930a6c0e7848f02c902de3ca80030012483405b824b01be3a9205bc24b1cd5000e01f829b039e018c03f80b71052000c7f4815702aa3ffc7948f7b01fe49fc94090072022063c0a4900f08ea402426d923882933ffc0ab8f2902aa3dec93f9007031e03fc94090110536073c031807f09a217ec92e87bb23d64a0c43d8261217e0c4c1d1814d0a8a1762001c829016e00fc14d806300fe00240f4800302d2084c16080ff24fe1edc0a590e1207a0c4c2b1819102910b0614d81cf00fe3fec16081551f6e3f5c1268fd91bd2201c45e42c18536073c03f903d049a11d41f342139b8a0aac7fd821302aa3edc1f187fb0b9a1dac7ed84dd0ea1084e456903d049a4174109855b1f41084e30584e50bea1dac82f84dd08ea41520b4c009007e02dc414800303d205a4784829b00c601fc30380ff0f6e052c18982c12462132c1d7821321e50ebe14d81cf06ca09843ff8801245e20b410c90ef075e191c0d4874f22521aba303cf09039e018c303923710b205547eb8de989b61d4242cc3650536073c031807f1f1637b482d41699052002401f80b7000605a40f448078ca61d4623a8fca865318dc91141699b8a05a2160c29b039e0b04824416989ca3c2414d81cf0c0e0d94130880123f620b419481551f6e182c2e6874f075606a40b485890bde156c7e5824d20ee3f622e6c60b09ca03d42f992f10b661422194c1cf05360d941308801105a3e2c07e83190b9a0ebc2c4860b0e9e1d420dcc03b00e5000e00181e90536018c03f8329037249fc870903d21be06441a441b985563fec42c81551f6e06e4403485985563aac42c432983d20ca46e2c0ff25010ca600182ab03d20a6c0e78ffb065222b40aa88071f6d22b61558859a07a201e1f187fa86530aac265885902aa3edc7ea8de91c6e0f8c267876b07960f247e583290ab60e042fb88070e960c0c2d5851d026521662658ffb05563e2c8f7907d01fa40f41f1855b079217dc1b188ac8007000c0f44807805e040c082846b0fef199c33686f880073c2414d806300fe000c07f87b706264a0489290f1209243cc1a4c4d10bf6214c42c84f885830d941a440039e120a6c0e7806300fe181c1b29237000606e407e8155063217341fa905a8007073c3038f0900c648dc26582c10fee05540d48fd51c6e133c1568fcb100e039c001480780da032c041800380063b4a3fbc1cf05360d941308801105a132c82c8f8b099e03f418c90550b9a0ebc2ad85890e9e17da303d04902aa3f0a160c29b039e018c1b2923704c2132c40091fb105a43bc1d583190e9e3e2c7ea84cf1f96156c2fb85f50b12181c0b581690b5603e40bc851d0262013c76941e98536073c0318dc500d23a9c160880701ea1fdc155832f247a404c1e5814f004e04243918e8703d20e043a2876c8fef0a6c0e780631e123a8491b84cb06ca03d46e280691c4a055c3fb8eeb1e0a020c82d80cb09be0ab482f4e259e123a8491b84cb06ca371478284751c493c1630592810abe17bc07c88ad8b121732403c063039e0a6c7538dc500fe201c1979013029e0d8c130921f049a157c2b183e70316055c4569278900f3c247508807246d3aae82c84d120b5201e2658dc500d2201c0ab87f720b23bac269808301ce417c15680ca900f132c6e280691ed222b42698f6f25020ab401392a5100d0b067538dc507c63c241608ea09d4f3d6c0ab903c915b22b47b44ea19ec6055c82442c1879e01a41b2923704c2132c400882d21de0c4c3db80270036201c07380cb0582027a6e2cdc51f16055c78d4dc582a6055479d4829801220a47d691388d5f0a6c0e7806306ca065491b82610ffe200491791fb105a08640b483af0ba21abc8804829801200fc6e280f11dee20a272ec7010e9920a641491389c6f3f542698fda90530a6c0e783f3105243321f8c3f107e603c4922804f04fe02846f785b90dfe0fda5b1c1cf16c64302712cf631ed63d940ca84db246d37160788ef71096073c86690c11096433407881bd16c7073c14d836504c220044168195079e0ea41898b6325a922b62688f6a83733f542688fd6816f00fc14d81cf00121e5405b8e5d1cd605947478e5d1c6e0a6c753818b115a3a5c71282ab07c606e43fd8dc509963a8475584dd20d93a8615580f50f660b343b182810e993a7e14d81cf00c601fc23a84811d423a7c329804724f922b614d8ea7039e0d9445682611c9a1ffc9178e2501fe020c034829b039e093485f92cb1d520c4c329814d1d42117c01986370d4938de7478ea51c6e3a5c14d8f0501ce3892782c29b03163c14712d09f1c493c1614d81cf00c601fc0418f049d4f013c02a8e251e9239d271bc18b039e018c91b84d1099e3a9c75088ad1c9a03fc2b5814a915b073c14d836504c2200441680fd063222b40d490ee82cb39ac0c58e3722de05440b291569f4341dc82a43e7a0ba415482d8653032e0f9a7cad21d06ca3db691d87f0816f002405b803e9e9305e485c4f07886a12fa05bcf9504960a6c81e818b016d3bfe15582cc9bdb03f418c83f50b991e5600480f1007e0a6c0e787951bda39740de83e91d2e20a61b288291e0d37b601f829b0012090477f8ded1fda48d49058ee09dff)))) (q (q (ReplayFast.packedGroup 6 0x3947644fd39fa23f4c3278f9e864f133c3038458863f0c7c36d8326a0bb0c4c1f286f120ba0b7483e8360a107163424e507d8af6070283dc671045141de3be874ca0bb0f1482e80bd038941c62bb8134a0db021c15880caa0cf1e243d1505f906a0f5282ec3c5078e0ae42f190598ef21db282ac63120931ca437c503d85920e3404d828a9bf70a4c15e8dfb04c140a626e864d08a9408e083814ca0370ddc15883c4a02745d441b501187620b8c1bd500f89e644a2804c85d200f44643aa4fff8b8e3fc69288ac58bfe2a9e44388c294fb0b142014a5d83ee0c224c9c5b50e9904de29185a6826704dc00d8132900f3ffc4038a5c923b10dc31e4807923a264c562807d00f6201c553857b14fa047c565c50d030e46242994807923a01f403d8807023e061a403c91d03561f9c4458993158a201c56585ff0b8e3fc27ffc91d13262b144038acb00fa01ec2c08577154e29f42e381ab23ae06147fdc7e111053fc62be8a7c9faf0d441a24fc385620f2a13dc2b304f53bae27986c09d4b03a42844ea18dea190a74fc5c30bfd2ad625380b6952b0b741c0499393262ad2522c5cf0b2d264e752880715963a8445488a710be21c488c8e9f154e264c5228ff1152a3bac52e86291f86129c28582650d3e0acc36084e70a62108c8b54eeb9dd63f5a7f8c07d010220042ca8a5d0a163f5a7f6c51d0a853f6e1cd836a9d3f3a8445487e11d3e24727e1c5b30e0a18a425385a51f861a7a7ecc6a90ea93f5e22085429fab1cac2b84fcb8e560d127e4c38b03fe0c427e1c6a90b7a1d527dbc2d1073e0c8a7d6c38b0e993e8616d830c9f170e2c1854f6f8882190a7b5c82322ea453a7b4c26d22993d962de85a69ec718a434f4f5b8b66129c2d24f498c0a459439a4f298b86164a775c07d0102142c28e8eea9e1301f404088011e0b143c8d588729e071b841b64ea5822601f403d8ea111521f840c3891c9d43201c8db8aca9ceb10dc2644dc585620f22514c883110a217c45585330db21cd24adc1b50c09201e403877b14521de4553895b104a1f946e24e179e060bd24adc95b15692726316862b0065256e4038779154e385c45888871392256c54a85bd0bfa13dc522843722d5385e4038777158a27244ad8a950bd2445c53e495b900e27243ae87610e8201f403f8ea112b62ad431486f90d420b3c1368e749393385c45489c89c2f201c3bc8aa70ef628a43f08dc493ef129401949c99c2e2a5475088070eee2b143a28741222627243928ea50df23c144fb83bf0eea1a641bd4f0580fa01fc1b68f038db61cd2752c07d00fe0b3c1718e749d43201c3bc8aa70ef628a403e80810a16165443b87e71b89385e4038777158a1de4553877b1452385c2918a7d0e123a843f18dc49d43201c3bb88051589385e40387431d4a1692403ca451d4221dc4138807154e16dc4ad8ab51c2e1bf43a64e1780fa01fc1c4838f1c2d3bde1c4874c9dd7165454a4ed38e6a3aae3f483d49d4f22ac8894ea1900e2a9c4c98ea1152a3a9c5224ea98252061a753c807154e17844ad8ab50dfa129c3a685a907120022752c4a714893a864038aa700fa0204400859514ba144c2b98a7c932701f404085af0b6a3a82403c07d0102264c403882510ea3a92403c91d132601f4040880714522d8c3ef91831d4b29142d985b91d432a544008a5c9c6f0e4c1ea48079326201c03e80811c6e1dc42de8e9f0fbe460c2c98a950b66291274fc07d00f606ac0c2499393262ad2747c4a70dce1a7a4c9ce8f13ee247403e807f0dfa1d344ad838f2296264c51482d316c60db474bd22b0fbd3a3e55a86fd0e9a0e244ad4e8584da1a8273ac36d13ed39ae314863e9c6f01f403f839306d60ed44fb4e2584da0dea70bc9f7132637b6169836c9bd30b141fd4b6380fa01ec45648078e322b1439289c900fa01ec4038a29222622a43f08b629b8b01f403d8b63923a22b60d78184900f1c8c53e8719158a1c9438186e500fa201c54a8859a4e620144394807939229f440389f7070a1d342d8891d14ba143439a88a910be20a608f8532900f01f403f82d706da208c402c8ab0e690dbe16b83a306dd200628785948fff0ac41bb83cc8ffb1c8c3ba47fb80c6213c90c91eb2436003496547ef8106039406547ad8b6616aa3cac05301411d4620686af88aa181e95980728b9b03cc95f43f380c2153444e914502890fc63e087ac87cf00f41d7c0d900e50ea6317869e86930a5c1e8925d25c20ea2160c04321e9012602480a08503041c3db427f810a17942f080cb004205c2109c5e70a4616920f4c10702dd05962cf87b48293043416e816e816f148c2d785dd0b4901c6080816e807f03540218092801305bc0b9810f0b49000e004800320f6438c74280712052055c0aa90a11e9e3e9c07f9281215a49fc85382a101ae3fdc0c5807d00c602dc85584752152136c42987a100e600ec01f40b781fe4a0485680d7069101c642590a0807f08fc8344003801200fc00180cd016e035c06d8071019e052481e829b047e482480d4149829249a47ff926902ca3bec1f89245009e0a0413f81c11bde1bfc30b4165a4d23bdc8668b63241d052678190df1c2e0fcc0a48fd502a63da49228281038218543f74149a01e0a6c40287fd21e102de0048fc90f2a000c01f8009016e05240b28e8f08f2002412790f7007d) (q (ReplayFast.packedGroup 6 0xd74036806b00ce008400b932f1c6606d44c48e2d0b0604d498b8e351c4e04949918e3b0ed619f2716c06b00d2019c01080171c8205440a18e2d20e229ba719c719262a1cf494d932b264e0d7403580670042005c4b98e33144e160c09a9317263a38d603680670042005c09a9317024a38d43298e3c9c674c541ae87190e7a4a6c4b9835726564cbc993806d00d6019c01080170cfa160c09a9317024a38ec716876b1c4f01a40338021002e04d498b81251c4e0c64719532f937a06d44d2532b8e324c5439e929b06ae0d742be858326564cba993d3150e7a0d7438c929b06ae160c993932f0afa4caa998c80f05e94cbe035806712f2295c4d78a0b0c060b44441888b101e20ec17983db03ce0aec12b532b8042005c09a80bb038a01b4035932f024a3ce47a08f2d0ca64caa997c97f1312259c2868603265b4c2c8b953278042005c98a835d0b0604d438c873d25360d5c036806b264e4cae99193298d6619f2993c06d00d601a40aa81571e1e3c643298f20a64b0c648274f1d82aa055c78e5323954a289c4c889c714b606d416881250c064c8617a917511094c7e53781b514214c760928e2ca6370e141ff531980d601a41df82e306954c5e52b81b5141545e62a991790a614c5638c869510053a36036806900ce3ed4746815520754c4e1028ea106114c46035806905b60d1a987c06d00d64c36313867aa617219c440530980d601a41dc8340a60f1434982917922e54c1609291c4a6071a6c34e8674a6030a5445e52ff8f0e4b2a8cdd19b07a94bf61c4837c90b70a8c96544f989f2445442d52fb817e071297cc6b50c5e19d2950c2b525414bde25b92f5882a12ba976c7250edd4bae2c6816aa51f0674152928ea5d3064c07e8144883f107c37c52e7853608622b4c10b0ad2053224fc1990289084e2d9849f04254b9622380550c854b8e0da92df9d561cda96cc1bb0a0a1882808c38520214b5e96b811d024a2cda96bcaef023e30aa96ad2d511be049447d52d5823e04744bc52d18b2221be4378184a59f0e143a652cd8e421db2964c7070e614b1e28d92bb8e561be2959c7812291495e36c86db24ad483639283b924194a6e1af8a7284f718a4132827b0d3d48ce25384c6920b189c48251ab8e861284262515785c204ac18750cf8b86163a857c42d087e00ca801c01b259d2ac61cf83d48d5b022404386ac951f1c6c539c77f0e7d28ce519800294db020c0438205051928ce0418087058a07dc14449bb83ee0c4249cd23300e5000e0018938928f2174497c8670aa5000e0018585125d24d608f91c4925f251c4b049058d0e18f2001c9470006258246ec9990252248a260c38b0611000e46e8003098224bc482857d0186021453685ef257524164978904800724bc0018905a2ae4a6c95b4003898224bc001857d14d9000e3bf89350112021404380030172009c00c858d120a06fc09891ab11b9241605c80850aee29cc519890492831dfc8574935818200a411489410e361cfa260c545126a24bc06180c1010a13042f792b30e320f345479003219e0e8c4dd816312512a3e5588a8f0b8e2a7a558c5bf0b9e2ac2962c1431f754aee0b19002a56724bc95b4941818200a43468228898315143bf892f25361cfc95989410112020c246848709814ade3bf86950e7d4ace2d98940a537030c04480850dde1c642fa85aca2af1dfc49780c10172455c904874b079a06fc1fe5295a2321d5a4aac08901064aca4a6c089010e09924a3c935129a251c16b870b12a9483e7998f2502f23afa7bbc5af2529255604480870e6a22a44a08955113e188c352495581120214285850f0f5a25424a6c935125e44ec9118951010a23740b18f77028625342b988dd017202144aa8a33837e06ac7f249f39152203c8a7492f86be483c4f98a33126a0d6449782d725362372959c50109894abe09492ada4920bd2955ca290bfd48961c6922493e7020c0438939058a27cc0fd8288a54b0b4408e82f4a5370474926d24d05e93b761d1881c9da33b4476a83191db94a5e454880f249d4a5604480850bc216a2948c70b24c54a2e2878532a447022404285b1244525f6945811f023a25f2945c8e3024a23fa944cf0b1d6205e478652858e2e462a941c81310c6471293fc7170286047c2a991790a6549f6287812524af14cc91ac2f52463205443252258106021c14552238a3a16aa907c9610106021c9078961071a020c043823f0515483e1628288a41b1dec3b851e7871e479a519c38d0106021c8f749d79466275c1cd89a894670e541d18a3293772a7c1d189baa41700dc3a8c4d50ea1482604480850a4617a42d651ef858a0a2a8f3c1f705194676385919ca2f745ec46051ab810602147f28edb02fa3c928cec3230f3b1cd43ce88b29f5b1c047d6516f8a66218c4589112a2c7170c2c851578112021497751458e160b5c1ca919ca277009c3db4a7d871a29f2892c74b080527ae2e189eaa2031c8c3b841e183c2078c37c50f78b7e43ce43888830bfd43c626a840d08b6438e955849ca1c3183c2fa50df81ea1422866c063038e1e12861c4d9081a195c22d50c18102135c42950b98542067490d50ad86ee05ba855c70d0ead42a607880caa14f0a9c13a90a183b209ca45dc8bb114d427e2028256a12b41b406580850701424e7559112a11f467c2c8507d81e6) (ReplayFast.packedGroup 6 0x4d3429c53d9835e060a9ebc68f0cf14f5634d8772a7a71c643b853d1858e0a3a935d26b0ead4f3e0cf839307fd4f368dc8532a7973cf43698f3089f3036c27c51f3832a47ca91bc195246d41d607f9074a173018c85c53c989ca17d2193c0db064d0fce0cd83f28083010404952eb832e4baa919c5b324654b1e37f92c6a78f0aac854527f8a1a49fa522c5131489229626a88a491430a7c450489d80ca22729c6c4cd27194dfe073937e92ab16dc4aa507b856e41ea9e2c39f23453f261ac8fc8912f033c44b515d870a4572976c77b25d94eae16e93aa94db0e3c53641df855e077a9e1d3bf13e14f0632b92fea77f01f403f8deca77b13cc15980caa77745dc17a53b98de20dea9dbc19f058a0ffa3cdc79b222d4ed608982f8a7671a5494d53b185c60d0a9d7c68d26814eb61da876ea5db0ee497653ab870e0dea780c7231e014ea6429800f08a54e9e3578214a74b1bd433d53a381b24bfa9d0c2dd070e0df29cfc40708ad4bfe35792fea5cf073c973539d872a06bc79a539b8bd204da9ccc7790ee14e5e3418ceea72b071c15082108093038c0245393809644c29c8c51d0b4d4e3e3198032a3bf1c148ef8754a71b102424e538b879a0f2c1c28380a71313ac2d085f2a70f041c91e5313871e4c4a9c2c635094a1a7a9c1c1d704514e061368286a6ff09e49bec053013d43d603e80fd032647c201fc407099e010c01f90f50f6205049bdd21908a5216e32b885aa6f316e42a153778a1e14c29bac85f110618123cfc79f0ea94dce3cb8736a6e3182c2c485eea6cb09349b2536f8b4205c29b6c31320354dae37e92b2a6d30f6c302888710714d9e37786f706954d9611f863ea6c716cc2624619873622ea309c6130c314d8631e935f8de6150a9aec653052a03743fd845b001e004c98046198c321d329adc06d00d61c9c33d53598c4e18f29abc313117114f629e874ca6ab071c108535380da01a437986ed0ae14d46355839f21554d3e0aa8f38a69b219440a82f8a697463c4d95349839e22f290ec29b243922ee45d925ea68f1c2c914918ea6331c9498c5345a492453a9a1c6290c85074e454880f231d07460e981d10f1d4cee32a87310f1e229a99bc6270c7d4cd648f81af14554cbe42a87f08cfb203c17c46798cfa1bb433c53299f66055481c531f801e116a774d31f1fce05ec774531f82fa05dc76f53178e0a1d528ddc4a70d3d45e61f281c4a137071c9804f93a4c21cda4f9c9f30e6d38d60a885fe9c4f02ec4a3c1c526550c7634a831c900720448a7431d8afa160c18e453586ae0d469a08e34863b200c4a38143063a054c0aa909b0176071471384f700da019c0108017092a108c7c9853506a226ba29ac50d237614d27c9c021002e0d444de4947863a200c0a981551c4e13dc036806714de160c24a8a4f084617fc8cc853890070c7484d80bb038a389c27b806d00ce3e4c40181570b06125498b8423263e1c5c28689470a69200e06d80c700da01ac0348f8f1f223e247c085f5099e194c3c386af10064b2a357c013000a1aba7c9ce27063a036c84d80bb038a031c036806b00d24cbc7c78f911f123e042fa84cf0ca61e1c10b880385460a847c9876b1f0d0c7684d80bb038a389c27b80c700da01a4033831d1ca238fc99a85f5263e200c2c18495262e108c286934300d2019c729806d1c9601ac7208653018e39442fa83130e2e45e42a9867b0cfa21b4311876b0dc60c54724431da13602ec0e28e2709ee01b4035806726520c4c0a18a1114de4c7c2c18495266e39c47308e6908464cd43298319063a45e499d8e66a653426c05d81c5018e01b40358067268a39bc7388e611cd24cd42fa865310060d5c99489c6a68b426c997c0bb038a008400b932f0b060d461a8813506ae4caa9a1c357265d4d0638c8802a65701a4033932a827704fc09d91f0a67f1e844238452a1371a543bf8e2709ee01b4033933d0afa160c24a842306be1cfc381871b266a4c7484d91790ca643a28bcc9c714b629ec286814322f14cf638f835514e50d4638f835126214cee8b6867ca6730b3c1c9834aa66b031c38e9334a66f02ec03381b5038a39ba99ac7190be94cae882932b1c6201a4033933382a2391a995c069220a019c73253278042005c0985105a20a05540ab8f14a20b3ccc0a98f84a1f708643e381449c73393c0a88e38a1f314fc3a6509d82aa4102848c0bb037d38ee03480671ca239bc0a88e3a9c4f389c063857d0bea4ccc0349091213a38d499389c7258a29ea84ece27018e15f42fa858300ce02ec0348021002e4274728835f038a3e3c0ab81311e3d427639c8e27018e15f42fa93332122160c0338021002e43e484e835506b64cac09a81431c76293c092897ea13b031c2fa80bb00ce008400b81c51cde054484e8e3aa1f302ec010801702a605541af81c51e7e42761ae8134a13702ec035806900ce008400b8e811f46054c0aa90851e96409409a835b0389424606380c500da01ac32386c121f2426c848864d213943e688290f90c9e43ea882c6530cae4412999c73d091a4392995c06d00d626f44d989d3138e1c3c33e85fd0d52401e8038880a64f01b403593238e36023a98ec06d21b142c63ac9071a162230a71ac0c500d601a41a0871f068e29cc17183c89c670f4c716c83b1189389e9959327262a0d5c38c873d2536))) (q (ReplayFast.packedGroup 6 0x4e3aabac42f0a8555ce3878143278a496e92d8552a8834944a2088c0925f24bc4535571836a050c7c2556f83de07f4019556d8e52089431884610cf541562929054aad717b43b65559aab212faa4fc70b293d526638b9498aa7f54fc406549982865262ab4c513293352642c8486985ea21a42a955678e1e144c2e7908f0eb15596168812505e92b165628758aac70d7ca6a5561a1e64422aafc11302b1401e80385fea5a7170c969555da342404e80982f4aab7203c3e6531586ba4c52a4cd4990aa5556627585eea85f13eca17522180da4882aabc1b51c6d55562df85fea997144c2df94cb24e5554e20c846aa46b049491a527d85a249f2aa8c0bf0be9447688e873490b31c2442c554f8ef63c042f78772aa9b042c0a6554b8e421dbaaa4c52528b1551e3498640aa8b526488455438a4a117c210554182260c3a320c1ff0c81473e29286f8a2c7170c382880510e623048b191cf02c20e4c9d0553fa3061642a9ec5c7281554ee1c993d2aa73144c2df9172aa6f16f42b85535a15e18f2a99c22d0cf53f0e1c08fc306f952260929488aa630a9c1bd552f89ee16f42fe552d824a4a2aa90c7272a411e163c2883f084d54ae233946aaa531644a93c5bd0ee154963949520aa4716f498b552188ce19eaa8fc1b507b5547639194f4802b47ec00a5167a2ce1cd2824c6fd0c4e41228b1c50f22c5546e1008644aa3310dca79551785a21c2c190551589d617d2a89d50306f554462e39306aa1f1c143858707196d543628991729877543462285bf187554362e385c31865542e1fe823f07fd54261be837f010e540aa83c085010e0dfaa82c0bf0bdd540e17482eb006551bea3794f4aa030ed41fe54ff84021902a7ec2b30edd53ee06485eea9f30deca7bc6990df153d63bd83b50ee153ce349863ca9e31c1495654ef8dfa0ba431686f8a9db1b642ca54eba3721642a74c2430c85539e2e39071262d539639482250c4e1a2433b51bf8a161b848df54e3859e0bca719ce330ead531e1d882e3298d53862e79316a9bf50a41cf8e32a9bb044c95654db8b8e477aa6cc43b120946fe8df8542a9af1a3439f54d58d1a2a3aa69c2e3077e0df2a68c2e3077e0deaa67d23f092953362e391d690d3203c43454cb90e621ac8b9549990d621ca9eac38527aa1deca4c51cba3960be2a64c1ab0305511e2e19446a98f052c1a554c5873e4942456c11d035222b2a61d109168553062e785c31b1152fe0da94b4a97b0b4495653b5901e4ed2a5dc2e3258d4ffe0d793fea973173c6c354b78dea0deaa5ad2610e694eee168811d2776061aa59c62d03e218fa33ec73503ce19f26adc7050e0e356aa58c7270df152be0d78ab0a95b16c428e8059295701542a154a98df60b8c38f86f88f2f1e5c39954a787960deaa52d16724bd515ea2b8730a94721f442754a1824a14caa4fc2d1113e4722a3fc22528fd52760929408a9371b9437386749deb05c477a837ea9330ed49dc5497a46a14e2a4ac5c70ea9524e38f8355068521fe43f88a6a9234e6c1b88770a91f0b4438a878ea91b1c1c5f851c78726471aa45c729068d50462869411231d50563949414a4a7494c889524b85a2492aa44d2352609521e1ab873ea90b0b441795483883a107a4a0c385128152061c282e307620df2a3fc729276151f62858532a8f704a4a04547980a20282a3ac2d128e951de15d8286a82b089433d5409a4ae5052456c39f28110f5e3f3883b035e0e248a6837b02c20e4c45683d701160aec145547583ce0bcaa39c25d00920a3aa38c52b02da169aa37c6f122b951b61df87250ee146b62e391aca8d71c9c33a51e9a3d22312a34c1fb050d3bd60b88ef4a7734ee43b854678e0a1c346da546582e24532929c2d124a5518e04e828aa8c33aa4a2fce97277d51760948f08a8b71fec22a4acb82522b2aa2cc7230df1515e4548871221151568a782f505a231829f8c38d27e1514e33e8734a8a31b1c1e9544f8fc206228e5d1cb0e6d51363aa944b8d8a17f2a24c1ab164945962ff91650e61511e2e38d7ea88b06a4a1b5443904651063828804a87f0d4c1a0543d871a2502a1dc101025d50e61ca9092a7a71ddc9e95437873e424aa1ac5b9086a04bc2a15433805a05d2a18c2d105ed50be28180caa0ef1bec83b542d8a4a00ca93bd2770e6950ae0929262a8531c441cf8756a84b0efca1254278ef61db2a12c7250ee9508e8a791cb24bd5086390867ea5931a0c964541f886e2412a06c6272819507635586831039506e1a29419820e05c2a0bc6810e6d505639a941391524f36407885f279950469188532a81f079c2118642a81b1a2433a54099022463a9eac3b527a93c167829408a6b31a149ac53dd858a4f72a05c70d0d561d5233ec67d1151502628790cea80f00cc17594058a4e1be2a01c5c31175500680983daa7ff0f6c3f48732a7df14349f74881a30622029fed17510e54fee08f9262a3b714348ed53d58ef64f529fcd1650e6d46466f69191249d4fde30286d307b54fd61cd8cf09fe3171c1cd81af1fe14fce09491c4a7e30b141475375825206bc9ba91c4a7df04a48ed53ed8d1218fa8edc70923b54fae28184390991074e0e99112a7d311146f3c2070c85378e6f18ddb0ea6379a9f3c6ab21554f968ba918ea7c7194c8ef53e183f619129efc1fb0c7d4f760fd828ea7b7) (q (ReplayFast.packedGroup 6 0x394c12395408073234c02e86d720ce00e40ac81a912211b5e06c80d707b1145e76e8aa51f56113c0e586570caa023410685350a8a161c55487090e6222c43e888af0f3222a4407889f0a16145c2898a8b0b6258a48668f9701b21b5a7cbc8d300d20174700906700720bdc4c48aa10d2607fc7cb50cd80da019c27b8aa10d2610ec24a4e0180764334700562980d2019c0ad8e530226589e2438542aba7036c06f815ca2e33b745528fab0396195c32a808d062614d455487090e6222a42a280690e5a3f7c848c69315413f7e7ef87670eca3f1c7ee83150a8e227a76ec08d0a6a15142c38aa90e121cc445388672232031c036806b0d1e19e435490910dde1bc43908aad0bea50a48b88edd103a287454589ed072616c42d283850d360dea848c68f1f9b4c3c550408d80da01ac4de808d154a1a3c31795e2811b26f429a85450b0e2aa438487311152229c0e5808d1f56195432b8fcd21220d3c4c4889f264714d4554806b00d20b3c169834b13da0e4c98c91b9a23a2ab2848c06b00d20d1c167878e9f9b072c7d586570c8e01ac03485471f9a0d047dd80911f7d3f3629a8aa90a262a2c2d887090e6222a4407834f131246fc21d8aa09f5714d455487090e62229c43388af111a01b40348fd11f6a1554126848d0dba3eac7e686cd0cb102364de853515521c2439888a710ce22a440781cb017601b403480670e4a2ab4848834f06a626240e2808d1c963e242aa8157237102364de85351552072c3928aad21220d3c4c48353143a031c2a285f50dde161c384873111521f8445388d300ba195432b844f08a220748ef82a1033a151c2e7878f03a22a2c16a82110b62169c3f8922f122205843c4921b03520474046817ea12301b403580691f6a0d0432b95d29f3b1a3c33d41cb80d2019c0358e410a6a2aa438485450b0e3e640e5815721223e023cec5b10e99072e035806900da3e7c0338e4101763c3c2a08f9d080e00f40e5898906b228740e2891103523e020e5c06900ce01ac72085351552234c05d805d0f3a26f41a98a1d038a3e04a2992ad0362072c16a9067a0ce01ca3cec2d10f3a0c9229ac06b00d2008400b93230a6a160c52b962706ba262409a81251e1d589e29a806b00d24c8c7cc45358d2a14d4b1389bca6474c8c4de86950a694c8e99196278afa050c53753238d2a01ac033932313120d7412c81f700d6019c12d80c5017601b40348fbd1f6a194c552956305994c8e17785831312008400b8a57026a0494036806b00d23c8478c865326462a92b12c2d7072a0c82b11c6ff0df214ec187562180da01ac03487292bc61bd41a54e2587123892b0fc72926215876742826d296d55b621184f709291e460e3879127294f761c693dcaa031deca8053818d1e55b2069c389270101060698040abbb16bcaee55cf870e573ab0dc0ff029500fe030803e8277018409d43f580c20fd21a4c18f06915006a00914eabfb1de42d795fca46b4c141699234ac3306a48c45617823a453a52ec38f14b91afe39086bf0edd585631e94b3215d584e094914eac230e3c3a651c98e124722b07c0f3248558368e9960ba2ee453ab04c1bb2bfd581e7558732ac0b0b4cb01c11d2559264e3bc8992a313143c08f85332312474ab00c2ad215157fe1dd80caabfb17843105501870a5402809d0132b8d53fe17382e50e524c3c313956d215e53fcadd55fb8b86468aafcc6a103be19faafbc0830112131aafac085011216aaaf9c345045a0d2aaf8d5bb2b7d57be37786f1022157b6220863cabd718ac219863ca417033c9054e4582ae054472255e99f9608cc1a555e78dea1bb41a255e5843a0792337c66f0df1578e394867aabc318b40fa863eabbf015c09a54c185ce05d26c1d4c11b06366aae4d5c91a61473e39591ceabbb177409b5333a20a39949998e30a80b1c9ca0255db810a021c1c05433a86609caae6c0892b992dde1cf839b16ed57661ca8bf4a577148c95d52f1a5e216a2aebc2a7055a1a82aeac2a704e5574e1c9881caba3016431e55cf85ba0c2aae6c4150065107620e84aeab97052c1a3481190220bca2c5c821113e162c1b45515aa2a16aa7dbc7111f6d572667c83951971571e1cd83d4a2b345641a0432780760c9aad4c7292b761be2663d5a9198d57161a395c382161be2ae0c0bd079156fe3959404ab7b0b7c1708032ab770b941738032a23b1c1488e479f8e0a1e7aadcc2b704514276749909d1f75331e66383a318ed360e2e38d82ab6f2ab454d85bf150d56d685795b38e56149c17386f8ab631bdc1a1526b873649ac1b555af87360e7c62d55ad9d123d540ab9036ab571cb437c4cbd997a0e8c63555a9873e0e6c63255a790362302081c103020a1be2ac1c7052b0546b609291acab4b0b9c1a155a385a60b4462f55a193da171c4f1559fa52e497a91bc1cf246d56761cd93e6ab372f8c1d18bf6ab3319543c755978ece1be2acac3b30195564e1cf881cab2302f41e551718b9e45c2ac7d50f0e6156363c08faca82f22c4a0b558baade0c22ac4c39f07a5561e287850d1a2545c62899170ab0b1c3c92d8754ab071c3c3888c9cab030d6c1fe557f9c5a1d5aa4cc5132931423e38785cf0a26423c3aa557d817e17da6b1c50f0a26358aa7ec3c129fa0dea282c50509fa032aabdc19f24c155e62438256aaef1c9c37c938f8c62) (ReplayFast.packedGroup 6 0x1b40348735233a22a445788a70726203c44688170ee60c94354820f041a103c73886590c9629d43498fd0881f0674468805d0dba196426d840f08a62124426882d10f60eac2ed914f249e146402287888cb31c0c32c46498e4a1c842de886d0072262438185bf0b8a19244e38a9305a2445c8ce88a7102e0c944de850d125e296a4dec2a110ce15540e8878f0822425a324c0390b7e26244368703137a1cd4453881710ce155432482d1064a39c632a949e8c931c0c3928735114e219c2aa88a910be26dc55686490e065662324c06b00d21e3c3248fa5091a121c8b589aa955b1dec39286e505a6267c1c288e50e9a16c49f989ae937b00e42df89890b7a1cbc09d86dd0dc2151c4de892f0b0d26f63928703018e26dc88b919d115e0e4c446954f0d5219663418658925f1dec37286ef137921b601c813b0dca1bbc4bf892f0ef621b42de85bf130a2ab428689bd12f12ab609d897f10da24bc4c485bd0ef61c0c39a88a9115e229c4468817155a39c439289670e4226443818325063e1b7c1c987730d521a0c32d4e7190ce1c0c2aa872512ce1c844c880690cae19543298e70955b1c940a1896690db24bc3928967131204ec4bf806d00d601a44368aad02863e7a556c13b131224bc436872512ce25fc3818735114e205c55686e10a920c92556c703131204ec4bf892f0e4a259c39a88a710ce45ca436c72512ce1c844c8897f0e0601a443686570caa194c39888a9114e2ab4738cfdf13171a4c4c54aad8a920c5c3c7486d8e4a259c39089910e0601b40358069155a1d940a185571fa621b4a0b4aad80da01a40a18fce925f00e409d897f018e01b403485f51336171c4978fcf02864c741a98966925f00e409d897f1336171c06385f5131201ac034892f1f462ab492f88b1110e00e44bf899b0b8e01ac03480c70bea3e8c0338e8102aa17fa556c97f1336171c0a189670f3e1ca43268990925f1c0c036806b155226443948967125e152455686810cf21aa43cf4aad80d21a3c7ee4aa98cae4f8a497d1d9063224bc88b4aa180d20c647dd47598e061d643aa83190cae27343948ac293132624550813b0b0d2a960b09246954302ec01080170e7204d4545c1bf265529be01c95b70b8e170c53449898b06262252bc039017601a40108017123e287609781bf0356047478649ed8d262ae24dec5b111a6169a4c4c6ef0042005ca1a8a4692232b342e38a8091a70084967816e8f2f26cc2e389d2827715d439187270e561c7409d8ac30a6b26544e68039159a297c05d806d00d601a40108017026a049448f81bf231e06ac4068f0d1e723cb488c8657063242aa09dc7230e4e1cac381853512ce266c4c88735115222c442f87d1110e008400b8135007225e446480bb00d606fc96a88df0a6614e48eb81ab0a22172c302815902be3cb401e80db041e083409d45358e5614d4a4e89ae8a6b1c0c28bc7351152203c0e5d2d5231d00e601c88d30f2d00e648886f112221bdc28b8a1d0a6a2aa40e58aa50d061c1c39988a7223200e4537806d00d215d452b85710b7a502c55683151516498c0898fc91541244628b8a1d223e2a8228bc5351552072c55286830e0e1ccc4539119122200e45378517137a0f3c9a88aad0aea295c18a8a8b0a1e14d455481cb154a1a0c38387331152217c29981131c4d0c56391806d00d2148c18a4911807229bc28b89bd0a6a2aa40e58aa50d061c1c1ac8733143a229c88c89110e464d4455649118a6a2aa40e58aa50d061c1c39988a7223200e4537806d00d215d452b89890ae216f4a058aad0bd224424c4c03914de14d455481cb154a1c1c291891195164fec48845178e56145a469c0390aea29ba3cbca57131214d4a4e8aa8862b17a42b841cb807229bc046c68f0c5e4d6a01cc039062a2a940e58989011a1ca428bc34f2621072e18a8aa5039626f439480390a6a2aa4384806d00d61a3c33c95e32c421aa428b839306a6287439a932311664ab441d815107a9072e18a8aa500721514063806d00d60b4434786790d52234c55685f50f2e0c640e548d380d60c54552806d0f331a3c35986788f2f01ac18a8aa500da1a3c33c86a90a6a46e455441cb80721e5c0e58a1d2852569c8b0479780da01ac840854d21090c5601c808d062a14d455491171152203c1a98a1d069e262405d81c52122191c01c8709018e031403580670d061b5c8e5914f03ce27b412b931905762ab436092770d56055475746d782a605447384315a12214d4554870900d601a4033825b06820aec1c98315143a1a0c3cb451780d601a437a86ed068d0c56035806906820e4c29a8aa92612507455642d9876250fa0e5c03906a602360a189bc807300e43408315154a02344de87291f99023603580390d0201b418a8aa50cf21aa429a8aa90e121cd44539119039602ec0348067002e023416c87211f6a391c12d8aad2852447498b85d3143a0a8497f82c5019e035c04f81bf1dcd0c5629a8aa90d0600e216cc53515521c2439a88a7223222a440780390d0201b403586790d5202343908aad285228741ac8989254a2442046c06b00721a04036808e807314d455487090e6222cc41d88b10fa2229c43381cb00d2019c0468edd154a08347d58657089e45c428b86e1059e0c5416882d705b2154c40e898913da16f455694f5070e287401c8e4702b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4942c18a4e92131ce4540897f150e011401c89f50f224adc01c8739150e25fc54089f506be1e464d982d114222424aae473980721ce44ca899b0b8e0c7239cc947008a00e4036806b00d21ce438b82d102861e4418e85c70b0629942868125260a3c5478c8f0f10ba1cf43c786230caa19ec56447918e72050c52b4739928e031c2fa8045007201a45348911139a2a4c39c879106a63eea3c8c06702a60d4c749473995422b34387806d00d601a47b38f4b0e720f943c8834a954301a471d8aa11e7e055478f4aa182a6055c7c74a93807202ec03481c5145638ec0da8f3f02a63e3a534c039063a1e5c4fac9f506ae389a4fac0bb06aa2a2a4a3c021002e04ba3c8c06d00d61bd417189fb229e203488c87550d52195c33f8ac28eb31c3c8bd92508e7301a439c92c513991ce64ca8acd00d601a41a0834707260b3c8de92508a6b10d4523433195424212106ce2d2b8d0116022820d13ea1ce418e853506621c944e68039017601a454943318662011410687390a6a031c2a285f513ea00e40368759036a415a3acc04522590cc6022820d0e7214d406385450bea27d401c80bb00d60cc40e281b520490cc606385350a8a17d439c831d041a2b3402289f50072031403480670662297c3ac89cd07960e7c74d8fc502aa3ffa3acc50d0e061ca456186570eaa561445f88c310be221c71a91c48663011410687390a6a031c2a285f5063a2b344fa899511aa00e405d806900ce01740e281b51cde3e3c82081530eb2050c09e83611e7e22fc39483310a82203c561904d20a60be4227803d0f2114d610685348e73083453485358a6a011405d8021002e160c39c8135128d14d6540872b0e4e1c8c56185750a6929a6022820d13ea00e405d80690a8a29a44888725139a2a4e0e283612ae129a6022820d13ea1c7c01c85c70e32274c05d8069038a06d40a187391f0927d601c8a2b063a1c6438e8a2f0b8e2842106c0450042005c39789f5041a2844395857506c204d4713420d808a27d44b9820d00721cbc38185c7145e1c944d2836105a253747134a4b872a103a4fac9f5036a00e251bc1e704ad28764e98721138d27d6381803913cf1cd4459883b07b626f6458888713131b4c302492fa32e237a47bc8b3107622c444381b70c0603841ed48d18d262702106c039008a1c0c06380bb00da01ac03381c5041a1d3c47b88d10e5628442fa88d2921328441cf89b291ef083402280bb038a1c0c01c87351162221c8eb80c70e9e15142fa806d00d6019c47888d3a3b21e7c15281b5204a415c737927709ba2aa49d1420d8e5e011446988f706c2389c46988f70e06044c106872312fe52f44d9420d8e0600e4022820c91ef1cac3928a8691a7011405d81c500721c0c063806d00d601a4033854511a21ca43928ac9145e17d44cd88d7036a3e3c81290571cde49dc09e8653089e054c06c8e012395234602280bb038a1cbc1b08021002e04bc995486d80d225ccab88966841b52fc517413b892e1a7a022c13b008a083401c898910da2a1c88b88b1110e475c492486d931221b4106879f0d5201ac4c4872f008a04ec396806d27ad21b6106898900d601a4a1f839323b1145e410840e85b31cbc2c34045841a21b44c4813b0dca00e4063877b008a17bc3b482d90e061c9437785170dbb129c3d645178e6a22c444380bb002e02842ff89ab05a24ab436e88f685b3166c4694095886a150a022c989007221b409d820d05b20114377802102de169c2d887030e4a1cd4454885f0a2e26cc55688e5255e26ba022c7030e4a1cd445488710176005c022838d013e02544d989b7133e2394457c16324e5025638187351162221c2ff802102ea229c43382d1255a02541c986dd1212543448046dd80d601a40bb817d1da1025616887030e6a229c40b83231152203c92c40458e061c8439287351162221c453881711521b741c987670bfa17fc06f88af008a21c441086ed1366267c8848095092e097c353404590ce205c4388821101e017416883210646234453d89f50a264424939914f249e02542a881d1081a1354022829b21e923460aa806d00ce3a8c32b8eac915f29a44db82d123151b7601180c50dba09cc3bd87030e4a1cd445388671152203c45789e3133e54344f348af8dda1b940638025229e1d3435284af0b724b5236ec77b0e061cd44588887276e17fa16cc02128de05c4392820d10da00e44c4813b0e0622bc2d885b30e6a22a4458880f10be221c16c86dd1366234448046dda38a04a447b42d9a3ae23ea106c86d0072262409d820d0dba0b62468c129231d22be3bd86e5259d1b7639287030e6a22a442f86dd111a050c4728aad2c0522364d9864912011b7639287030de200840b8915d0dba0b4c32c85bf028626da36ec9e30b7e279a207c2d306d10b66436898902761c0c2078a8705b256841698659ac062402325c543086a28da16cc0390276103c43689890e06240416c87970c930b44b0142d980d601a416c440f931200e488b88a910be171c43686ef0042005c492811d238a2994a1a8a4a841b21b401c898902761bbc1068a6f081e171c28cd11711621f44454885f260a29942d885190226150c21a8a4a8a3305640d58924881f04ec4368039017601a40108017143a2402106c86d131204ec324872513660b443908a7b0ef61d3c2de83cf0e06) (q (ReplayFast.packedGroup 6 0x24020e5c2d3036a01b49a2955d1e823ce432880af8726588453d40a7802a25fc1988045007201b4035831d0eee16f43b8876d1222160c52781250d2a4d0405380af1e823ce479686530d6629ea057c1ab1201029e05d9178802b029c38b83130662011401c80c500ba02bc18e87770b7a17242df87710726050c0e588c90b0625e428682d5078a25b41cc82d71032227c410885f238a457c091811f0232102c1b4836702ce075400a42d5808a00e405d94f5038a25cc43681b50a9224ba0e5c1430eee011418e85bd0ee20e4c38b82d10646206440785830395045e941914e815f161c05383310e9e02bc08b8397132a00e40a19117008a1bfc458888705a90e663bd877129ea0e4c4b682d706450e5e01c80c7017616c429f85ef130a06fc2df8aa085ab1dec967896d05ae237c8ce91d703470e4ca934117814e050c52b80a705a20cc43a78587015e1dec0a18717008a00e40639117233a22a445388b10726203c40b8867110e1dc419285bd0bde0a848b985570b6214548df8487090217fc0348067034606cc95681571c9e394c267865328b502be0a18313007202ec035806900ce07141b0932b10da3e147238f990226150416881b5034606cc7d98a2b007a467428c82a10756445441540a7807202ec035806900ce029c2de831d022e07142c380af12ce232c1b089a5139a4cac74681b5222e1c2408985411f0a399480f88f728a640e409e8398815f031c05385ef0b7a0c7401c8331022e161c28e85b1008a4c6416a8973145602bc4ec42d5836a0b544ca8337a4c2445a16ac1b500d601a4033833713f614d42a1811305a90cde0da91170e1222a44599277101e20ec15d91a107260d2c16782f505e6044c0f395790a850b568a791a91025045e05385bd063a0cc401c8117139a445c458888723ae239208bc3532611029e19880450072008401182d50b7e029ca1394f5241a259c4db82ed133e045c2c19235135d045e2c386ff0b6214742d286970df1029e01c80a7035606d447840a78072011419882d5017607141cb80a7134a4c644ec81170b0648d45054117807216fc50b8587145616c4057c709066e10ec51140a785aa02ec0e2806d00ce008400b80a70a9a39a40a9812f1e71029e16a80bb038a01b40348f890a8e152c0338e3f1f0a00e40228331072e153c2e2805d0c06468441b88330f9e07440ac8121022e029c03987a123ee084410a80af089e419a053c06903a2019c71f806d1f12017405580a701b208447c187f1047e1e247bf841105e21e3a301c06700d202ec0e28e3f00da3e247c28331008a01ac1c982a127a61dc42c383610e860d2c37b82cf0c064bfc06c927714ad180e32986551f221b8c24387d12abe150a1cbc5c50b9201b4035806900ce23244b38973263206d44b6854f0c063e147c48e3f0a92152c2a383d507b60e4c1cb88b501b24f4c1a592ff132a0b3c99d4603836a23242e285c900da019c02e8021002e15347348e8d02a6152479c83d507b604d42a0839701b2414490d803d2229153e036806b00d23e042a690208a9301b40338835106e20e442f88ab110e445c4ca85830e7a25e48af956d0c0914663849344866f1cbc9a2858702263fb216ac31d066200e405d806d00d601a4033805d0b0e0cdc16a89cd11aa483498c8a2b038a2a4c4fd81b502261504a008f8f1cde409482b9053229e03642a4813d0a9e00f4203880d03a2419a16ac3370072445c38488b1110e475c47288a9101e00e405d806d00d6019c9069319038a2a840898541268a276446681b511ee0bd417c8e6f204a415c82982d50733101c700433780720c7405d806d00d601a4033805d132a23244b391170e12483498c88a7116222cc4b981c512da221c41d81b5154249dc1ea8f8f0c0639bc81290570a820a5c06c83990a9204f4267905324f2074401e83368663011401c806d00d601a439c864b222e229c88c83311336171c928879f07261aa428c896706961bd433f940b1321146619880390e72192c4cd85c7222e229c43387910dc245ca198c7390c960114198851911a600e488b88a7223254f488b88b310761c24035806913a60d4c51791a1072627d41a548d38072445c459883b018e17d45348353225a234c5648a2f036a1a3c1ea83932c41234e384806d00d6019c2e3879f0d52210c4698a2694d31e5c4e989c70f3e1aa4421451985a214643c8c7390072192c06385f500da01a40338790908701b403593d68f23445c453911924a20e942e3879f1162221c3e888170e12050c1928e511f9e2aa426e92ff2ba606cc30145198e72146432544279086109a28cc039222e229c43387090e5e050c2c387910a3229bca868a9a8f23142c28e8a6f0aa50cc601c9117114e446439780c70bea01a43c883310b0e050c7dd8a6f0a3a14623c8c0390e12031c2fa806b00d21e444e9834713eb0b3cb0189248f23445c453911900da01ac03485c724a21e7c86c908507261aa4554834127ae271a198c06b0b8e0cc4928464b8e7201144bf864b02261e44543870500d600848db93451152278c40794c7269524263178e848f232a1c01c806b00d22844a7891b70f220b3c459834b1076555a325c739150e031c2fa864b00722a84abd91b68c971cbc53785870a3a16c432547398e722a0448489118042005c2c1813492131ce4540897f1212) (ReplayFast.packedGroup 6 0x3ce475a920b1e750c8e38a83210646194c9a74e55804e4cf41af87b7220939361b180c1004e39343db83c51ca9393604383571c9a3d341b28f549cab39dc1b28e549cef021c79781551e21395679a81551e2d393638f80c126821cfc1e48e238e8a388a0e4c64f0ca646f40aa8fc081fb017c044808300f2021c04290791fde3bcc8468f9b211641940e480cf006e03f420690669c87030c91185810aee17ba711c2e32bb534be043808514ff0b8c8a64a799dd23c3a0bcc94d02f12246117933682f305e44488abc9397030400183c492b31bc49d248918106021c340829f2682092c122828912b121e62fa85af0b5505e614f8179157a1a043bb8fde853f1ab414f43ab8d821a8a0bcc6ad14f205e414fc0c101861b0404480870d4505e6060802904520224043874f02f20eac73b8e7d1d061354206864d053e1ac4448921908a90eae3a78089004e021c3298ac713960eac2a2814d0286390c7268e550536135420686b1294640a21d5c65310f105e60bc8653158e0eac43cc57d14fd0eae32989cb0112009c0438545029a050c7218e4d09aa1034697845482f303040148229004e05e43db8e4082f303040148229011239f420684d50106388c0428e57010e39dc3a78065018603f40c988791d021dac73d8365075615140bc85ef0b1205ac416c7dd10ae12720bcc60b0c1e39fc73080d502f247ca1d5c0871cee021472b8e7b06ca0a740c980891cfa13540418e230e9e019405c80790a8e213490c882d24360eac06883cf037a398243cc0851cae064c0448e7d081a13542a6858d0bb64dec43c52b18112021c35251ef8106021c9588003071a47ba958c087010a4ac26f4c38d1bd14b1e112867b0dea0d0a958c38506fd2a560438085070e2a5244ec89d25624baa828c7210c5e414295fc62f0df129e655e92bf004e0d5c3db89c51c96050c2be8a78a58b148c2d652bf810e022406180c10d024d04957c7b30d454a3634a8fde806300c401782eca50716e4220935f1edd4996017852902de1eb2930c2ab0195496e019816d2a114966314802f04da0bac7428265229a13b40b684ae9bcf111c6f3524b84da0e240699229851a039c05052178c5a07d47b7520583f63dba8f2c38f03ee0a1a8e5c5e924c946f61cd957f2b8d46e61cd81d52b8d46be2768c5ca353047c574518b8d0631328bdc5a10bdd45e60e38214a2e71c2c9149484a2e309b480851698452094a8b0c1d90dc54456385960696732ce40928af294c71edc016822891bb1bec37f870111ba298a87fc62f0d4143d68438fbd063243420b2c37902ca53e2866c62f0d661a82865c395221a0f4c12f9476a157040c01950978dfe0d1cae292c7029542463bd838d077237a2842c3b507f5420e03887aca0ff18bc83f507388ce41ca83fc4670d6641ce347946aa0a31acc33a504d809e029281ac6b325d940beaf88032a04313ccb004fdf8e3e521a7eec36104a93f4e39086b30ced3f462bf84489f9b0a4c3dd479d8dfe1e727e2c5c3262d3eee38485bf22d13ece286870f24a2171c92d4f0b8b5e05c20bec26d06fe0dec37a810d26de1a920bdc17d02f63c2a7d5c101020a169a7d2c34f21f93e8e04382b32c1d05f60be8f0a9f3f432c329907e9f2f0a8410b4f678dde56c2697d217243931d66978cc5074631d27a5c4dd27813c9e06780729e3f44341ca91ae9e270d4c11282549c5b1decaff8770956338b45584f0f9e1e3b12047c08f0d813c3e79c81791e4d3c2e77381771db505ee0bd8fe49dbb00b40974ed1820604ba0f0c1e104e53abe1bb80089d5b10348414ea58b1205c2722c40d09aa1152717c2d706d110462088e451c5d38a678581551c513a6e03f807d1dad37ee0e48dfa9d273af475b888f1d75078e0f186a29ce3054475f4e5180fe0a4c8f24e4f820e052a71dc04b22a538d6274841708d52c7e3fd84551593003c556c01311792aa60da81ab163d2a4e5498d2503562ca2549c1b503522d52545c4df0d6129d60308063064929be2d785e10b4d29a607f814c94af04949984a37a2ee474a4fdc35306860d1c12d83b705963d4a3cdc79b22bd27d60f3925293c7016410449478e321ddc40b88670646068c2a9492fa0d62eaa488c35d03fe2444184874521fe18fa488c6f50c7d23de1c3830e88d318c4234867a91a70a042b848cd89d612ba465c5b909911e261c58788911b18a49f6486d871607fc3c4482b895a16923e7d56306be1a4499e840504a91e461a691c28f130d3487e473981c213448f246e380b2573233fc4b51d4919462de953b07a9192e32b864f21b5180e14a93a28b931c448bd91a28aaf021407992048a9f017c946454b81de019c95f4549810e0abc065454789aa103422941e384e6078c34f4535820e4dba28bc3ed07c21d3228ac19b20e510460ab81551e250e6681a902f0a9a3e0a1cbc6931cd50cc6349862927bd0b5631486a083ab145c41a40af8b624e42053d5270bfd005600a80a70d2629d2053c0a70176251c54540a7802a029c540897f066201140358069015e075416a834b2c420b3c53d87070cb10b5600a80a7150225fc4d9870b11190756540897f00d6019c1f183b91366072e3858a37249502be01c8015014e2a044bf833114220d8498c89e305a6072c08993452aba1c1c05741cba632278c50880390176071454081cb023a))) (q (ReplayFast.packedGroup 6 0x3aec83c8ebf048a092c75b82191d7941e672a8ecd091e41e47644fa3849a3afa10cc2b3010e03ac0338fa31d922b4406540118ab63b2a005c19900c20c64005921b240248bc00882188017002c00690faa60301fc0e79300a6930a4415482ab1d723b040e78319267708643e392e8a6530424ae153259c424c8e078931d82aa3ad298bc3e322d94bc60aa92af8f6e3ac2882c5450a9a441294dc2b51b9200b4086929b0df256fc3938228a53700b415a86691f3e08a2944c8471f3e1f6c2028ec50c8e1162943c56b1d95483e23a8ec89e2313fc788520b8ed61a6c8f9c8790bed42ce8598ebea3df3afc1168eb6a3db3c5c75b51e78c8e1b02076c06701da032a8bfc07f053a486a787c0ad099e133426884d31d8a3b1c7658ecf011238d48108f0f1d794306056907d01e2133c26684d109a63af47628ec71d963b3c7878e3486673afc1998eb09cf7019c07584891d8611f42478ec51d92101c26784931d9a00a483c84f301960a4415982b71d764a1c75c4ad1838e0a5407084f309da3b2c7638081099e0194568884f243247ac90d82110336065c1898e7b1d612b46206849308aa194c7664a6380ca3af4070803b00e61e8442391f714c63ae414a81c71e360844767831309e613b47658ec72182151c0cd81970a8a3ac48118eb294c73af4070803b00e61e8442384cb22fe191c7418ecf09e613b47658ec70102151c2a2854d1d62298c727833b1d663b040ca8ad0a2ff4a4c76384ed229b1b34767510d81d641f4710803b211544160a68eb08a97136c2a58ecaa11b0d8c1e6508b81b601ca83cc6c91d9d419e75e906584963afa813c6532595404e34d8ece9fdf0ccc75f4f9f865a3afa7cbc0630f7e22f442b801309393dc603f93489e333c6c78c4f238026216a78dc0e105463d2a2a5c4d5099e3b1c76480890a952a16327893915093c667108f17848a3afa788c6cd1d9115a67648647052a24e4014806f0576372495184cf09a613447628ecf1d9601b47878eb501ee0cac76081550ad23ac249cc001001a24e2787c4ef00da197c76680290d6e032c32f8ecd01d638843388eb90c8e37247878ec10ad23ac423783191d863e5c8f683e68ad3118423380290cce191c036856906263e5c8fb87a100e600d40a5810b2b513c3e23384ef1de71dac8704569829a15a408487f68a6b0244760819503323acc29a8eb09dd308b475f4e839d7a3a0c745c6c91d993a0e14c80e11e963ae4740c23b1d7d285615c876b142939fe3db8107029e3acc0cb8e7d8abe3b2a73dc2811d6539de42d8ec49cab094475f4e4d80521b243658ec91d7a0aac44d4e438cae101c26e845a9c533dac2074cb78612470c02a813098eb2cb46a38d3919fe5864667417b82f6483a631d3f51a512e8e63a8cf7072a32da5cbccb31a560e546794b8b971631cc1d18cc297170e7c1cd8c608ac331d41cf839b18c515662b085590df12de65bb8b7917160e8c5d14b7796ee2e241ca8b969c474e0c12e4e15998e57226ffd113196537e66878b270252304a671c56f0df1336eadd8fca95a7336c56b812515a5336e08e811f16d1317e9948e8a95a30a5c2a74ab7880e40a2558ce1f1c26195c6fe405980b21122542c2a3254529e653c864f0ca6385253ccdff0c9a37e2519c125023e2bd2516cf91264a409a50ac6f50d324e2a507c39b073e317a015c5f30056032a4fcc10d02dd27766498cdb072a34424d4cce3193e0e5468b49a39f5a04ca4c1c1af23a500a64a6802892fb089412d496b83fe22324b0c089010e02141bf83830e961bdc2d548298a1e20a2014c6ad00521a0c55b48ffa22645fc88648ef8106021c8f343ab8b721104afb432381820f348f7417995624f12014c02911fd00ae0618089010a4bc2014c029018600ac356857d08d503f61c295da80530c8c014834f05b629743568961069e030c0608089010e1a049a083aa80531ab41918a95018200a4340822903920f1407e89ff13ba27e41ae9341140a23bc7cf40fd86460724356817900de03f44b58a2c83932a5451940fd8d5a0304014822906462a5489d817900de02e41e783c512fa25ac4e883950e2a260c07e81c90ca62b447e0814302aa2a148238ef10389260e19181ff157925ae0608029045202e4340896a92fb030419183cf0d5a00a4114817900de02e43408ac712d70d7412c825b03ee0b32486c6f10dea19d2191c179064623fe4a68abc91eb0e341c2800291d340dc0aa8fb08fd7054c7aa43238d021fac19188e9004e1edc05c8019010a04bc0de806f11ea054c0ab8f7091eb38a479148ef87360e7c4d148e98d02030c0608089010e3f7c3bb92ae91c70b4c80943238d021fac05c81bd06451fae0608087010a4cf494d91ef0de21c649c543238646160c4be43238032009c0978089010602141918a790fd6020c013808511c615f40a58983220a4a241ab814312d5238e3408e550106009c04288e30afa160c0a58a15141e4414944854d260e0d5c4d448e38182020c01481a91d6a3ccc067803706ae1d44323865304523cb2191c019004e04bc34088e31caa23d472688ef0646388c7ef4323804e021c04287b711d239dc16882f5101a204c40b886306460e4c1cf838306fe24a437b874b27a657d4721890d251623fa191c089064639ec06b8155063e3c6c78c829b09aa4bfa73dc0890106) (q (ReplayFast.packedGroup 6 0x3b1432b840d08a91026265849d081a10249d18ec48adb132c27884f309da3b147658ead1d8d06b60588eb900c6041c759807d015606540d685d70ada132c27884f309da1efc7628ecb1d8e215c756456d835a175c0838eb3032a02c475c807d021604240558dc90fea191c3fb8ec510f23aec2b6869b1d963b1c26d858d1f2d21e605581cf1f2915b634c869b0d661be439388790ad91fd60d685d7020e3acc0588eb9021604240178a8b0fea3f4476347f5805e06b43fa882d1d8a175c0838eb300fa02ac0ca80b11d72018c084810b15161efc42b840d00c6372424e85890ada1be434c8ce28adb1d942b685f68feb06b42eb81071d6601f4055819501623ae4031802f0212042c54587bf10ae1fd48fd80f91b923b2c8718ec70b1a4bac1b28ebb0d321be424e840d1d8a15bc9b750e39d663f46031869b19c748dc75d4a8b9b922a2c76584db09ae3b147638aada6de1a5c6714a8b9b9220b47628a8b09aa3b1a416c56b26dd1fd60d685d7020e3acc0ca80b11d72018c03e810b021202ac6e487bb105a3b2c3fa84cf099a3b14763856b0fee38d23fac109021606b40838eb3032a01f405580b11d72018c2eb87bb099620b476587f51b92483c76284d51d8e2a2c323921d29f12a2e360869711271d9437c482d89a2136c9fa45d78042009c06680df0196139c76441ad820e3acc0ca80b11d7202ac07c8021004e3b3c41680cd01be032c76484e309ca3b1476586570ea606b44498a8a835b037c76484e51d961384763858d015a47ec43d81670bae17e40d691471d6920b676781071d6606540588eb900c601f4055849b0ce6486c90c882d0a8a158c762865711232ab422d482d820e3acc03e80ab032a02c475c80630ce61efc42b925d10fa20b476588910cae193c7628ecd1c6a11dc76384711d9216349c68ec291231d4c0558a8a905b19cc01790d51d8a053c0588eb90cae041c759807d015606549ab46738212041c26f84dd09b23b2c7628ec70ace38d224dc49b0e4e1ca40a7449b821604246e492be81633fbc058445989ba4d3c7108e83046e1e343268ecc8163042c084802d1b9208a40588ec5053b19ac33986f8816337240858109005a08a43348ecf0c8e041c75980ab053a02c426e80df1d9213842728ec71d9610342c690e308a902c683c80b11c410a766e4810b021200b411486691d9e008401380cb053a38849a780ef1d910a760138021019603340858109005a08a40838eb3015602c2148cecd04623ada058cdc90cd23b3c26e864700fa39fc3c640ab805a3724148849b105a3b3c961822901563ac4084810b0cd102ae0138291004220b4767802d09364b0c11486b501961acc323829d1d8a02d405880f90156198403b8e210286055422c8ebf1d6a214411687ab221a3ada330c515028a3b2c2a285f50c1e4fb2055c291105a3b3c016849b258608a435a86610d66191c14e8ec5016a02ac017801b0f96450c42887a708aa4fcc22c8007081a101c765854500e63b1c76185f70bea38842ce85a10dba22447e854f79d9241f4a3bc0ef270f3ad40aa8e20a587126c9db8ebd052e51da14ec49b1b920a747639013105a3b3a809c02f005a41ec338869705ce4b0a416c82d09350a7624d901328ee0b9c24d802f1b920a9414e8ecf1d7619c434c92c3ab7e4dba905c021004e03bc9615013892e126c148802d045241ec1d4482d85324f8a337d2eb1d8d19a6334866e89373ae414d8ebb05423b048098377005e009c010801b2a0620b41518ecf005a372434c849b1d961f7429394070ada04423eec76b241614ac2fb449b9d720a6c75d82a31d9e1a6c76382a11d82404c1bb8eb306c602d407c858d25d61f7442b849aa47b11bc76250139d720a5475e8027052220b40768e2105423b0401093c71d6a032c14d8ebb05463b3c0168dc921320b241e28dc505ce404c08593a6905b3ae414d8ebb052a3af41508ec105463b3c1488dc9247a20b41e691e307920b9c75a83e30d32571419f8e711d6120b61518ecf09da3b1c2788ec5081a13cc765829b1d760a8476080b501f20d8c1bb8eb30b1a20b4975523d85461ae476750138ece53da424c76d0dda1a7a2b2c29109a237249c3832f247a3acc0a780f90212149c2a285630aca3b1437c90131d8e16342a38849109a1f5443d92eb0bb60d8c3a783cca027404c75e86971d9e0a8c1198eb8a0270a641499012aa83067473f832f1d814cee151854d0cae4ceaa9dc4d309ba13647648ec51d8e022444d55278ca60944766550d855a490aa43d1eb25cd037e06d80df290d542623e8e20a9f31a6c75d54dd80fe0204a518ebaa0cb055483254c784a239c2832d0651c4152fe2468ecc950b0a8c54254bd8c5e1a6c33b54a38d363b1a899c0d722660fbaa4fc0dd01b2521e75a82191c41404e8098ebaa8ef3e7c760545b88ea3b129c1d3831d7d505e26e84d327eb483c76253f38a9a11629f6ceb502aa41e471053e3a76e3af29e0ce811d994ede1198ebea70708cc9c153a782aa3ac29d2c03d274711bc761539180da00a406582ab27071b2c75e537b81b6153a9b7c4f108d54d7e32993a6a6b703c47a9447f88fe3b329a7c23526971b3475e50fb846a0fe210cc21920f308e475f4219843211f47624e7b8daa3af210cceb91caa3b3432984891d86101c73d8ecb09b6115442791eb243a) (ReplayFast.packedGroup 6 0x37c0318eb103361344a84802f092211ac29381ad0626018c75880ab02aa11bc75f8eb51d8600f42b38eb906320a447608ecf0a9e0f9482e82b900fe0f1408883771d75159e05584051d7601fc2a74491835a0c4c0318eb1005a032426584ef09c613c41148ecb1d923b3c75c819b01be0a4623e8e21150a11ec76641ad835a138c2788ec91d9e11ec74541ad8922450c3d3847d1c42159c75c81ad1d7a11bc1f38ec2835b009c6e481ad0552226ca9d82911d91159e23e8e210922450c3d387c923d602ac26c85671d7a02b40d645678156127e24f807289b30ebc24fc005042112462488ec100c63ac4010802708fa38840aa847508f63ad47648ecd278e39ea248c0631d6203e4010849f0a8a11f4710815508ea11ec75a8ec91d9a3c3c73d81ad80c63ac403080ab01f200bc24882a905560a9c75c8ec11d76066403f81ad2436037c907449b8f8e4b9a248c0631d620084013847f819603b49924479a76e3ae2148c4cd1d9e404c76341ada40648bc0a2878b25cd069e3eb922f039e02c618c821080c702ac07c802f1b92041c084810b1d6601f405881a7035a3b3c15682b905660adc75e8ec11d763ae4a4f836500c6126c1488ec5105a3b2c5568ec725d6135c8fa4291816206b476782b71d720a441598ebb039e02ac05e82ad1d7a4b2c3298ecd05723b0485f8ebf0626041c7598365293e04241c1814f048e3adc1448dfb16ee0f3c1e88ef1038a3ad2148c0b1035a3b3c15b8eb9020e3acc15c8ec105663aec1b281cf01563db20d6c0b1035a3af415382a91d763ae414887f108f2191c90e447985221fc405881ad1d7a0aa475c82a71d76073c73b80b1035a3af41548eb900c6069c0838eb300fa02ac148867324f2037c76482ab1d820a9c75d836502120e0c35480c9005e11ac2b387fd08ee3b2c76687530c9e33da148c1071d6602c40d68ebd05563b041538ebb06ca0aa475c81cf015648ea0d6c1ad1d72041c75980b1056a3b041578ebb06ca02f414883cf07a206f475a4291a93e37ec3658290835b527c0d381071d6601f40d68ecb09be11e471084d91d8a1244327847e8923527c24844d9a93e195c248d09b23d911e60d38063020e3acc03e80ab2436486492e91eb08f23b1432b885b1172004c189845b0a8a053a23cc1a7020e3acc03e80ab0a9e2a1401e8ecd08e23b0a0d6c0ab035a134c26e86731d923b14323856b08da11e47618e2107ce1e848fb82170626053a0d6d49f035a3884204c6cb0d9a3b342488ec8835b069c0838eb300fa02ac05880c9005e06b4762865710f106b62b5846b0c8e4a8a0d3c0b1019202f40838eb302160424055802f0042009c0548197031606547658eb51d820cac10c82b51d9e388475c81a71e963b120d3cdc9272215ac766865d08d502c60138021034e032c0588eb520fa1024767935b269502c63fa8ec508123b3c0138021016206b426f84d32a7619cc7658ec91d7a18bc2b584771e223f4c9e441ad820e3acc0c584d908123b3c0138021034e032c06680b11d72018c03e80ab24ba21f40d686b089b31fd476284d91d8e191c2b18e34835b041c759818b08123b3c35580b11d7202ac0138021034e032c06687f51d8a136476384091d9e06b4760810b021200bc6e48f711d761a7437c8e4d0ade3b34331846a8feb102476780270042069c06580cd035a3b040588eb900c6041c759807d015603e432b84dd1d5a3ad40c587bb24ba2a2c45c87fb117a47ec43e8ecb0626004c22d86b10b9e1d3c846816a89b3102476780270042069c06580cd01623ae403181071d6601f405584d90fea1d3c42b8ec50cae3ab475a818b24ba21f43584ead819a338e10c8f4b1c41215e3fa81a7021604240178dc910ae11ac39092be90af1fd43a784091d9e13640138021034e032c06680b11d72018c0838eb300fa042405585450ace3b2c0cb858d0f7621ec2ed47f588123b3c26c80270042069c06580cd035a3b040588eb900c6041c759807d021202ac07c87f51d8a215c0a38567079a3b2c1b1819723ea4baa42bc7f51d8a102476784d9092e009c01081a7019603340d68ec101623ae40838eb3021602ac07c802f08d6191c42b91f31d951fd62048ecf01623ae432b8ce288131fd40d386c11b92041c084810b035a3b042048ec70fea191c3fb8ce31d89102634b869b08121be2671c0270042069c06580cd035a3b040588eb9020e3acc05580f909aa215c7658a8b03163ad410c92ff1c412a2e03e887991720c4c0f5485780c601f40cb88b90f760c4c8fd83cd06c64baa3fac0270042069c06580cd035a3b040588eb900c6041c759807d02160424055802f1b921d3c3b3876b0df23b2c0cb86971d8e135c2c687bb0f7e21ec42b85db0a8a18bc24e936f081a3b12204c767067e4e2a0d3c409035a3b0405881070216037c2eb8ec909ca13842d681a71c42036406b8ebd1d6a0fa490841a79d66037c76484e11d8e1394765858d09c63b3c10c8eb501ba3af40d3824f0cf1069e10c8eb51d72037c76484e31d8a195c0d38b4a881306b476084091d7e0cbc73f4409899602c475c8063020e3acc03e80ab24ba486c3df91eb2432215c2b68ecf081213a476286571e46132c22a4409820e3acc03e80ab099602c475c80630f7e215c2b68ec71d9e132c03e80ab00c61efc42b921b243210242c68ecb09de)))) (q (q (ReplayFast.packedGroup 6 0x6b475e80f100223b141ee8ecf0cae018c758847f07e60c647608ebf07c606f223fc0111d8a0f74767865700c63ac40cd854d0156069a1eec1ad1d7a018c758819b00223b142a680ab01f20ab42eb94dd2402098418c8eb51d820fa489c4261835a3af403190651d6106b60318eb103360044762854d035a388410c8eb526ba531c76642518cae069a0d6d49f00c63ac40cd80111d8a153405581a70cae194c7678ecd29ba018c75880ab03363afc0088ec50a9a05ac759810d01f248040aa831306323ad439e8ec107ca0d8415c83c5048e23da0d3c7fb1592116a0b5c0111d8a018c7588061015601f40c981ad1d7211fc75e8261293e191c0b58ecb0a9a136c3df8851112105ae013847f1d7a069c010949f07ba032c03180111d8a3ac40b584cf0a9615ba0b5c56b1d9e0944760876b004e11fc75e81a70042527c1ee80cb00c63ac40c9807d02c2018405580f9005e006c93c87d509220c4c1e683632a0605ac08885890a4e55f2248c07d035a3ae40318eb1032611fc75e949f04c2191c05588b884a311fc75e81ad1d72018c758831904a111fe2b58ecf00c63ac40108027055a175c23f83dd8ad63b3c0318eb1032601f40088ec500c202ac26584ed09e61efc7638ecb10a20f72130c56b1d9e018c758819300fa0044762806101563af4a4f856d0f7e214413084ed09e63b1c76583dd881a153422942619d7a527c0318eb1032602ac03e80610ada1efc4189279243e06b475c84911d7e0c647608313034e15ac76781612bde00bc00d8021004e372432e8ecb0cca3aec24e81ad1d72073c0088ec500c63ac42a6856b1d9e064c055802f1b921d3c3b185db0bb216242c68ec7095e09841b183c507ca0f7475a874d0bf612cc764466580223b140318eb11b920584af7856b1d9e3af40d38491062606b475c83191d823afc32e8ecb0a9a527c0c980ab00fa01842b687bf106249e43ea80f90cca1d3c2ed858d294519961e6869b06c619ba32ec027004200bc00d802d0ed645b450a83cd07ba540ca0387dd070115b60318eb1035a3ae424883191d820c4c75e81a70ad63b3c0b080111d8a00bc00d8021004e136c26a8ecb1d8e1dac34d849d879a540c9c544919d7a069c0088ec500c63ac4010802709223af41288ec1293e15ac76780631d62064c03e80111d8a02ac07c92010a9a0eb60488eca84a3069ca4f856b1d9e06b475c80631d62064c03e80111d8a01840558021004e197493c925d1146094442a92e10a8a153475d8ecb0ada032c34d8ec7081a12742c4957d0bde1d3c30783ad07a23ad232ec0111d8a018c7588021004e12422b7d07d270d069ea4f856b1d9e06b475c80631d62064c0088ec5015603e415c82b31d823aec18c8365034e09440b584db099e16247658ec90d76182c920456b835a3ae40318eb10326004476280ab0cae13742b786651d7a527c32e83190ad63b02332c56f0192004476281ad1d72195c0318eb1032603e415382ab1d763b040e7934906ca0c6499d85451142197476587f101be1f54764937102d515be0088ec5035a3ae432b80631d6203e401080270ade199406680df293e0fcc0658ec91d7a0c6427284e11d823afc7658ec707c61f6444e466580223b1426e81ad1d72195c0318eb1032601f403080ab24ba1efc8f588510cba216c009814308b519760088ec509ba018c7588193015601f40d68eb90cae22e22b7c0111d8a13740d68eb90cae018c758819300fa02ac18988b907e7004476280631d6203e40108027019a037c0658ec909ca138476583f31d8d06b60088ec500c63ac407c8021004e00b40d6856f019a037ca4f8ec91d7a0aa494f950d258208a42708ecf1d960c4c11b8ec71d9a19341f9456f8ade018c758819300fa004476280ab0cba3b3c75f823b04723b34710864d0f19198e272860b0bdd197603e80631d62064c055806102c206b42b787bb2286497497095ef00223b1407c802d056e08a418982e72402145408885451d9614ac27986610bde1d3c3b5860f1d820d1475a83ad04660f4475e456f80223b140318eb10042009c26584dd099e3b3c76482b72c1e0d26a3b80ca835b06b49e0425180223b140318eb100fa064c07c80ab24021534765806124ba4b841b290ef06920f3c9798eb4835b05840088ec500c63ac401080270d0206b415b82510923132c26794f701950946031801102c21a040d682b70bae191c0318eb1032601f40088ec501563afc11c878d1c4106b6af7890d0cea1bcc0884011802206b475c86710cca3b3c9c18ecc835b06b40318eb1027e009c0318eb1035a0c6476080ab0022191c24882511c4215ac1898ebf0cba3af41f1889b1d92037c7b8856f1d7519761288e210922004432380ab293e24e4951456fa0363acc03e92a28ad70aac1588ebd1d76527c7b84251835a018c758856f0ad6004424880631d62086475a818d0cba482c76480df0c8e372475f824b048a094475e8eb71d9a426c365807d1d9e3acc3368667230d197632382ab04460ac475e8eb91d76527c980456f9d820c642b5d0791d711246a8484cb002206b418980631d6200bc00d8021004e00b46e48155282e3afc75a8ecf20f619b43338eb906323b0415c83e501960f14a0390c08523018c7588021004e0a42008c011241d0a4674380f51d824a7c18c8eb8802300bc248846b0022) (q (ReplayFast.packedGroup 6 0xfa475a40efa0ce03bc2048ece81df3954766802900ce098476480ef0522138c065949f0576086475a82b305723b041e88f171d250cce18c92ae8523098476480ef1caa3b3401482191d6a019c762829108123b3c27380cb056e0acc15c8eb91d763b048ff921c854f1b2c766429181de3954766802900ce194c3268eb91d9e0adc92142619caa1b547664217a5023b2a055cec51d7202ac75b8217229902ae14a806501be132c0058f191d9e13b42798ec71d96020420680ab163e4974429921b0ca647ac3d092191d9a114c8828313093e116a055c00b0322066c75a8eb1043202ac7108547109e21448f587ab02d2127a10bc2bb01922b445318e208387055419941ad819a01ca0c6d1f7108e216c009902882d713dc14a949f00be191c49c88530ad2134c766865f1d9d051634d80811d8d043e7d18ecc8157002c054c5450295018e710806181ae3ad4a4f8ebd01be3b249348ebe802303d4a86400b9b920044762816b1d660434087800b09ba136c26a84cf1d9e3b2c7638ec90d2e1be43b2860b2711002e00581ad1d9609840e183491d72004476280631d6202ac0308eb5031a05540d38e212a4e39c2030c00b01523b3ca6e81ad1d9609840e183491d72004476280631d6201840558021004e08648108e211d7a1ee40a2884f10a247ac3d5813f09b105160088ec506923ae4013802101523b3c0d68ecb20423af410c8e210c06191c0318eb1015601840e1800b04c253743dc85470a6a3b1a054c00b035a3b2c0088ec506923ae432b82610386018c75880ab034e06346718eb48017070c1a48eb900223b140318eb10156085c05483dd1d9e195c0058ec105560ac475e8ebb0d9a487476487f910a2430c7218ec709623b0a054c0c903860d2475c81ad1d96004476280631d6203e405480df293e3b2475e8291055a0a9c0a28ecf1d761f2432b948687bb070c1a48eb900c63ac405580f905720acc7608ebb03320c6495a421783860d2475c81ad1d9605ac75980631d6202ac07c85a11d8e020410b83dd1d9e0ae4760819925310f760b58eb3035a3b2c2d08ec70b12070c1a48eb900223b1432b90f0842f03240e181ad1d96018c75880f90152037ca4f8ec91d7a0a440a287c310aa0f720e1c3491d7206b476580111d8a15140e180df293e09847648ebd0192182c14882ad054e17bc7678ebb0cae4b9c99783dc8387004476280631d6215141a48eb9035a3b2c0108027042e06340cc8eb51d82086430783f31c423b3c0e185cd1d923c6c75e90a907d24bea0e1c60f017a032487083bb0385085e0318eb1028612447608545035a3b2c10b84591d9e5374279876b23ce11fa248c0111d8a018c758854506923ae403080ab0632116476794dd243648b4917847f0ca63b349ca849f08b63ada23fc0ab069222e475c445b8492388222cc21706923ae40088ec50156195c45c80111d8a0d2475c86570d5206b4765816b1d660084013807f0102201c75d8ec709d61684065957d0d3a508210bc3491d7206b4765816b1d66004476280c9042e01fc0408ebb1d8e0acc2d08ecf0bee1a7432b9421100d085e1a48eb900c63ac403080ab243648bc10b8ecf056642fc75d421780223b140558657042d0d260318eb106924fb21eec16b1d66004476285890b4222947634349869202f40d684011d950d260d68ecb02d63acc087810d00c63ac405580f90042009c0168dc904c20f741a48ecf0cd25374279822901960c4c900818d03323ad4760876b253655f42fa816d03760f221a4c349269e38840088ec5276e3a0a1eec349035a3b2c130816b1d66004476280631d6202ac2a2814108b63b3c9a78e2102aa3ad430783dd1d8e020422c445b80c63ac40a08143069213dc0d68ecb04c205ac759810f021a00447628061015603e40108027005a372433494dd09e608a442987bb01961e848a186610ed61c94af983451d6e08cc11c910d01ed0fce2798ef287bb13ac8bd4349835a3b2c0318eb10042009c76485cd09ca0d22130c021004e033406f80cb09ca3b220d6c1ad1d720984a4f93e284c305ac75985bd04c20f74189802d035a3ae415a82291b92043c086866907e63aec03f864700c63ac40cd80111d8a018405587bf10a24fca1f9d01b0ffe1dec96643dd835a3ae413082b500c63ac40cd80111d8a15340b58eb3021e043405580f9005a372428a87cb10a20f74900807f0102003c75d8ec708b6191c114869d067a1be21eec0111d8a527c2eb83f31d7a11fc7674261835a3ae40088ec50042009c13083dd019a037ca4f8ec91d7a54341548ecf07e611fe32682371d990f7676083dd00223b1407c80631d62098428a87cb10a2480c0d68eb9033615340b58eb3021a0184055802d240245fc0078ebb08b60abc32394dd04523b3c1a28fcb0e4a1d4c54443dd84c2004476280f900c63ac428a87cb10a206b475c819b0a9a02ac1198ebd08a6527c007920084c306b475c80631d62066c0088ec50a9a02ac18993b71d7a3afca4f8239045a388475b803b00e61eac2b3854f10a2191c98f41ad835a098475a41ad835a3af40088ec507ba3b3c32b849b00c63ac4248847f07e60c4c18c90b31d81126e0088ec500c63ac407c82a705563aec760831909361452248c3dd1d9e06b475e80111d8a018c75880f906c612441558ec106324a3c41785148923) (ReplayFast.packedGroup 6 0x388402f80071d623b040cc8013243648bc42987a100c63ae418c84d880c702ac0038eb11d8206640778e2100be0184066801310a61e840318ec3016200d401d8eb703ae018405e80bb017203bc710800b0452191c01995cd08263b1c45b8ec48163001c7588ec1033203bc710805f00c2033400988530f42063a009c0ab1d82001c75880610176002c03f8081001a3aec76380131d6e07643718ec300c61e848fb80b11dd23ae2031c06101de3884005818d20fa018a009c2bb000e3ac4760819900c203340778e2103ce064475a907d01663ae418c801304ae121c761419181de388400393a6815702ac0b4c1691d71063e0778e2102d706b40304169800e3ac403080ef1c4202cc087d3231d7902ce0038eb100c203bc710810f0165037e0038eb129ee0182059d07d263902ae18980071d623b040cc8061019a03bc71081551d6a41f40788ebd00263b0c2378ec5039e00040069121075d004e01e818d0a9e1e8400691f70421001e03080cd01de388402f800b042e151400380f11d6a004c42380ab25e2070c75f8eb9065e158c7608ec5031e0a849d440ab80c2001c07a8ec9042e133c26892871d89004e00384790f42018400380f11d6a03d476482170a8a158c2af8ec51d96133c0c880a905423afc2b28ec0800f085c06f8ebd01563ae414a82170a8a001c3d0884723ee02cc0cb92cb0026115a059c2170a8a001c3d088471d7a02ac75c829523ee002c76484cf08a6004c0b48210800f002c3db8ebd01563ae410b8545062639f414a80ef1c42018426d80a903223ad483e908b09b2001c93d87f88153018406680ef1c42017c0d3819701523b22055c00b1fde1eda054c7b90002422a030c0b302d63b240548ec500da01840558eb10332064c0cd8ec11d663b2c042832b2299085e005814a81bf158c76240b382d63b2405980a91d8a01b403080df1d720a540778e21293e002c1288ebb042e3b0c01e818d0a9e1e84040800d23ee3b1c10884e9062641b41998ec0842f094475d8087016602a4762806d00c2037c75c829501de3884a4f805f042e486c0408ec709d2032c1598ecf04c2191c49c426181523b1406f8eb908e2201c3278ecc84a302cc03080df1d720a540778e21293e017c03f921b042f03bc710816b1d9248b40c68ec3015248f20c6c03d211505ae054945a816702a476280b31d96134490740b381523b14237855b1d86483c0778e21007a02cc0548ec500c2037c75c84cd21163b1c3d0816b1c6902ae0548ec500164a9a054c00b015602cc05441458626002c09f92ae815702ac76480ef1c420184a4f80df1d720a540cb92fe8283002c2a2814104c102a60a280a9028a01a410b84d5031a3b1a10bc0ab1d92018406f8eb9052a527c0d381978ca652fa0c6c0ab1d92481c0558ec900c2037c75c829501de3884a4f8f4b1d9e52fc15986531d7648743fc91f710a21e8422b8007075d051603080df1d720a540778e21293e3ac40a2864725fe136c7658401270d0516758806101be3ae414a949f028a3b3c32b84dd04a2201c0a188b8828b02ac764806101be3ae414a80ef1c4252fc32988b71d8e1a6c75d921d23ee1e841f384811d8502ae225806101be3ae414a80ef1c42527c78d80ab099e3b3c97f8647031a3aec04382b3019601a47588197028a073e02f921b0a9e1ee49178005028608420cbc19905223b020c6c0df1d7203bc7108061052a133ca4f92ff0c8e3c6c767844b0156002c0c68ec10572073c1488eb11ea602147598197042d0a460cd83ac839f037c75c81cf00fe133c0778e2100c20a54a4f805f0016486c3dc922f0a8a08440a18260831b037c75c81cf00fe133c0778e2100c20a54a4f805f0016063490d87b9245e1514108831904c3052c758418d899e03bc710806101be3ae414a800b03323ac40c682110ff247dc3d083af000e052c2a2927a831b066475883131cfd037e06f82b71d9e018474082a681bf01ac0c68ec9240e3b1c13080df1d8909860c68ec900d6138c065802908ee3b3206fc18d1d9201ac06f8ecb09ca032c01494be81bf0634764806b297e01840778e210052032c2738ecf0c9a0a6445b80df1d7d0636030810f85763a0473d8ecc81bf55040cd8eb080c33af4030810e80c74bc475a406188f20184014864f0ca63b3c76282ad244101860778e2100c601a4035806d1d62018475c8ec501be09844e383191d823afc11f8eb7038e00ec03987a1108e47dc0c692cb1d9e02d498b93f31d95098603180ef1c4201ac75c80610626086475b823f1d7d037e0778e2100c601b40358eb900d20184340895901be0c4c3948347047e3adc10cd17900761fca06fcebf00c6037c036806b0d02256433c8ec500d23ac4062800b262e0f8c76583c50796136c9f9910503361d3c3b3884d059a19ec43d823f07124d4c2ec830f0bf2005206fc0ef1c4201ac75c806d1d8a0184340800b1d82588415092ff099e4bc475f8ec924d23ad2031c47901be3b3c0778e21054608649548ebb00c648748fb87a104c23b1426e92fe84c303bc71093a500e50866151802901de388406484cb04324bfc762889b0d923b2210cc0ef00c5037e01480ef1c4200441568ec90196037c26584f109da13cc7628ec71d964a4c040884f243247ac3a8803b1d6e08ac75c86b901de388400590b926be3b0418992f10796))) (q (ReplayFast.packedGroup 6 0x19fa2a4c06b0a91227e2db889e8ad71de42b548e980f63a6a45cc691122122de17395c49143006c83a489f8f024b6204cc09927d52276711825a912303943ca43eb87be0fac3a648818b6e140443ec437097d21ee0a990370496399a43cd3f923ad216eae387e9236d215e0d7936890ab0e54424432190360c82429c5c7298a2a9c8d948518d8a52923c2c3932509167e37b86ef29ea167c8ae46258c4a1e12427c3530d6121362d9914a8d631dec358437986f2518ca814179835e05e2113c22703c9212616b928487ef1a4c1fb48318b6e099a417c72529a60b8c1df941a905b1aac40e47ff886e1ff634993e08ff71a4c2b447f98352571a3fac225287d1fce21189048fe31bf489147dd8b6e3bda3edc3951c5e05dc84947d9823e476a3ebc1a9222e1fa4ae347d5871a0b14a3447cb8252060a3e4c8e91d111f1e3d780408f8b34440948b288f87129c3a186a50d461bcc3b085a48f7f1efc3a188488f7f16a42d280090dde1bcca7a94250eea406c35345eb819617ac35c942685db1acc1d4410982120bb23dec4a7210614ac0988057009e48ca3ddc6a50d3e0acc36047a780fe48e23c9c14306491e460d5814309611e3613881e485ef0b4c17b478b8d224cf23b1d01f1f32055473c475384a61d4615a82288e7b058c0d4839523a63a5c71746e3a3a63fecaaa46c983824cca128c3b904a11ac62b387708ce70ed42b394f48cdf1dec1c290848cdb0b5c44f46678bd219962918f5a8cc303bc37986dc8cbf172445f88c5101e20ec8a781512b8d197694b91b688af019422b4607873649422fdc55f1c9d176e16584028bb31ca404745d78dea0b9c17295348b1b04740928b1c8173147425390830a85014631480ef268648cc028827d017115be34991268adb1dfc1c595808ad71c842f286bd0ed915a621b86448acf1dec1fe83fb20421dba2b2c8bf104221c48ea4563803a00b4098455b817a06f22abc781259d152e075906c8a8f1f143b8453585424dea271d08b099e4cfa26cc6070a8d134e082942c899b09b492c946489670394050c04f014112c608e81592ab6463a24fc7012b7a1be224ed5af18d9126e6638cb88923170c803447f8bfe22042c744798b8643cc2c844778d4a0a3427692f688b7360c6d944598d1e097222bcab709ba1e4a204c26d07120a32200cf0b04cd041e1d89481020e0d4c1a243f7ac2a52cc4e490af2a350fcea42919328510f9e1c795bd061d0f96750911e87c7110c9bc43dd87161e2402a8790842f0a443838d99042e1c2c65094e51b2d0eb60d492de85231c2c3848291042e1ef464a87071b0253946bf4291842e0a421a4c467066708949eb42918e0a0a446d142ad8e6e05643e888b085231c143858ca70e0e53946d342178e0a085c6ce8705052231143838da70e16329c3848d850db6089415687371152203c17a81250ae635b2156c7050e0e369c3848d850e061a046d1846726190a463858705194e0b6c3808a9f0e0e369c3848d8515361c0c35b86b50c5e473cadf8291044a55bc1a183470f121e94153d5c11ea50a463858705069e329a130c38f03ee3e92128c38b05b61e241a6925507f5085e38487070d6636646c087790ae635a45e68d490b6e2d2c0a2947b18810846017801f025d075e08f812515d9070e0cb8b33023a309a0cbc11f024a2baa0c9c08909d6032a0c8c5bf2ac105ae280912e812b0644030816b267a0634af381930b0e1bfc0cb9333228e06fc0b880f125ba02520d6cfb91eba054c74841a7834e440c36590c6834f1b2436690c8832306447e54197868244d487d4095805e0b9cadf84af012a161a0c9c78102e205cc1738385068a0ff41fd86e50c2a0fda0c8c2e3298105ae1a0806b02d6088411b855725ba05c40b9802f070a0fec3c081bf228e039425784870991063e8a385f4831b1bbc37b834482d70d0411b83f882d31dfc99e9493046e0fea0a2c7012c2105061688a572391043e13686a481df129c35240df840604b418740b9813e03a48b540b58e8602ce25f91fd098d02c6a1980612b9d02ae37a86ed068502a60fd888c80c704cc9994061820205c2009c38b0f21003636084ed0d49001e25083a8800b001c75880ef1c424c74002806101e23af414b8ec105263aec14c8ecf052a3ae405a80071d62003476280130f424a242a2854d07e63b2a009c06101e23af400282951d7244348f7400d800a0a5c76082931d760a6476782951d723e7c3ed4005800e3ac403080ef1c424c8c00280df09a23b2c27b800d1d8a018405d80ef01ee156c787400d800e3ac403080ef099e15ba005c2dd11ed00160b480071d62001475b81c700161e848fb82111d7e004c03080cd01de388402f8155028a3ad442983e50019002e0028eb701de388401d816a800b001c7588061017603bc710800b02aa3ad483e80630f42063476180050ff248bc42880a900fe020475d91611d8d02a60778e2100c2001c75881551d6a41f40c68ec3019a017c90d814108de3b1485d908a800b01840038eb101de38840aa8eb520fa018c3d0818d1d8600141088145028602a491e400581de3884002908a80c7004c0778e21000e3ac475f81551d6a0f9403080cd00be002c8fb800d10a605140c990bf1d6642b475d400d80fe01f40068ebb1d664db41084013800e3ac403080ef1c42043c03080cd01de) (q (ReplayFast.packedGroup 6 0x22a4453885f102e352453a811b0252049c6058975181e301c2879377283e19b42058625182135261c7838d16422b8c592937724a618a4a074d31871a338c1c785750e161cd445482d71812203c17981e719f61fec6864ce3872a0b5c84981512339336e0b191b89997125c3514cc783520f523f4c3d50fd2497a519ca33167604746184cbb828e0442646c16318ef04a46c04c238d6e0ea25f0d5e12a692e860b1953f229d2e2e06095bb17152e5e5f08af7025231625a5c48525792ca60f681f9006512162428b4b16512e2e39591f919b52d2e1d18af89673047408f8bfa9637060c3f187df22ea460ca754b0b90be4a2a51bd14f035228da552c3d5106a20dc40788ab1c2d292e8e8928a941f2ce408f811d185d21ee1cf839b17c1157eaec8c0487e3047409b409387e2024a24dc3951c5d12161cd8395160d0c6e0d795c684ef3d0436b8f90826f06a4471402b8afa04dc2ee85bd071212142ba838f071a00ac13b8a4b0d02157c24d831b19f6332c59581af10f5126e67e849b19990c6e340855f28f62c2a13bc02b026e17742de83890636121439585750a461d2cafa838f071a09dcaf08b1b1616283c6ad8735115222c44078887154a32ecb0b8c0696372414824930f05ce42ba552c49b2366333224dcaa518da186213bc02b0aea0e3c24d402b826e179c2ee838906361214291874b2bea1d245c586dd094e05bc01082770056123458d4b319fc63dd40aa8e589637121c8b54283891a12fa015c02b0902123ca17923304420a0c12b402b894e1d2c8b5936309120a0c04d8257044200aa13bc27722521a8a585cb0b16362b945988b2f05a62d2a5c5c5230c5e1b744fc92ba96971c1463692ad199604a45854aa597f231b46114a4b965e283e69e8c2102522e2a43dc85b0c332cc4a3d8d3e8abf301c5fc8c230c32308209bc55f0a461d2c18d8389026e07a47ea847b0a461d2c1c4813703d23f5423793e08abf148c3a5831b071204dc0f48fd50e5615d41c787450abe11ec39f8f5b09351f16a218b1e8abf0c6c3a58575071e157a32fcaef035e303a2afc5230b4a0d5c253849ba5ae355469c9409183d1216291874b0e921d142f491cb19c62e5a18dc389071a1d1418d85e91a9d0c6e2ba838f07120e3418d84850f8a157c1ca839b160e277409494090afa126a2afc38d07120e3c2ba83c70e96157c43d819f0cbe15ec1b081331a91197e43d838d152621ec3e28485071a0e241c7857506361d2c0da82d3141e197c2de813702c2292c411917510360bd40a88fb6941f06a4580487b871a0e241c7857506361f1416984850a461d2c1ea88351072203c410888705ea103c0b095dd0b4e16f42ff887b02522d5432f8b0090f735c432f8c8c8f8b12141c68389071e15d418d83c710f62fd456f839b0f8a2fb40d78adf141e2f9a3e2cadf17ce15ec09987c490f712141c68389071e15d418d839510f6424c55281a915e921ee242838d07120e3c2ba831b078e21ec6188af518aa15ec0998a3303824e74625487b890a0e341c4838f0aea0c6c1ca83c7026621ec2bd8af30f8a30ba43dc38f0aea04cc242838d07120c6c1ca83c7038221ec6148aed0352075c79a487b871e15d40998485071a0e2418d83c70e96157c5a58711072a06d4ae391bd1f0e21ec41c902d110e1b343024b4b872a06d479a4485871a0e241c7857506360f1c2428c1517c62b8c60483a31696304c2bd81330382303408f81ab1e692d2e1c7838d090a2f8c60a83890aea0c6c552c71107461d2c8ec87350b7a22a409b882115491f161b0811f1ea912161c68389071e15d418d85230e9612141c68389071e15d418d82d30f8a31dc57c8c6b0af604a463881ab169616f499085fe96970e343328c688f8b0e341c4838f0aea0c6c5d08b4b0af634c466387c496971d2c1c7857502660e341c4855f038215f45a54d81ac161f2a5d0c38f0aea04cc1c6838906361d2c2af85dd03822d2c2de838d174234ac67cc6290d224f7a5d0c2d30746468c45f880f0b1a0bd25a5c3c706c234c46638d488f8b0e342ba838f1bf231dc169874b026e05848ee8e2e890b121457c947b18d512163858735268a22a445387c5104244641d192471696468a18dc74b0abe0c6c6648c570e222fdc58482d12c0615f45d0431b878e0c6c2428c0515c22ffc5fd8be1073e06bc507c1330382047c79a4485826635a42428a0e959306d40d48b12941f07041e38f331eaa2a4c0da8a0e86370f1c2bd836106362f8462c8c651ad2502218dc31b180a2b84a228c02863704cc1688d691e2a3d5418d839f159233e26b4c11d024a2c3232fc39505ae197c9e244718c8611c431f4d5da7ca1f8a6a7c7230a8d35267aa903702a23ec25c5cc21165e33446818d4f1716357267bc40504520adc16a4ce38d2e1692653c1772b8d31b61cd91d8972f148c9cd89f928b12e2e0d788e28abf157c0f4813696ef2e2c5cb4b4b82c23d9258fc39b081d2b466008cd7162a51ec6784ac9a55a301255bc16f0b55154628985cf0aa12ab61d191a2953f1c2c3828c9e9537360c6d44a8b836a216a083c2e7020d0f960ff83e4950b1c3ca4a44a3894649920bec38902f9152e033854a852317e414840df871e037a531c5b92ae928561a99090939318bc7e949398c5253ca488c0371e4d23de15591e288d31c9c234467f89c2) (ReplayFast.packedGroup 6 0x24e1c680a701a234a41c680a7012603446878d030c524812068c0930aee0e3467c8d0c81270e341c4838f039a03442a281272516219442f87d3110649f4a9688650fce2054092914f05f2024c5844369a4624a2a160c1ab231107362be81cc84f7058c06e41cd8af200ac1c780a707120e343a581cd18062bcc6218163182631240d7827b1106180427b8c210aea30bc28792d1011639d4627427b98062bcc621816310e246942ba8c2e839b0e3c1c685790b7a1d14053802b188631242e18c550e461dc41c98af3182606bc82f838f0712300c5798163104221c41b4836b0dc2097c2ca849704ca313a0d2c82310c24a2a0b3d60b130503761ca881f093503460928a4a814f15d413d80dd014e059c8a788130fca034401581a5130607320d2c0dd04f6502459b81fb034907363a29409229e203c41a8813110e2ccc0d79197063650041c98d6d0e461dc42de86d30c01059e13d80dd071a059ca0485751a19059e015838d01a209ec05380dd0e8a15d4a04914f101a48ac8c182d31a122c740b381630e5607320b3d14f1026218c169928b249a31aa068c27b014e0b4c06e857900560e3431286191a322c8c50d857502c6342c287816718e2453c646880d1026460c91587e510c620042c88369030e14dc26b819d074203441604167871a15e40538a21007209ec06e81671a421c1c16986832399186613d80a705a6037401586190f8a058c3d347c584f60374053914f1026218c312857900562d1c2ba8b350a1e14dc21187fc8c3309ec06e80a7229e2034915918305a615e43a2836909362c7c1c987c50c322c045aa85750e561dc459a85bd23491f1613d80dd014e0b4c01587a7842e4ab230cc27b01ba029c8a788130fca18940c3808b0c3119b624b82648c3309ec06e80a7229e203491582d306d20e4c58f91830af21d142ba866d1a6e186428787232a5119b63a5843720d6131c340849729da4732312c27b014e0b4c06e857900560e343a28d1f16a2365c0b1914f101a460c915836909362c7c1c98ca91b5e1cac3b885bd0b22143c2ba8d6e814f18941c48579014e33a431492051999189613d83890af2029c06e940919a9029e1c4827b01ba0e34053862503a6315a312c38901ba09ec1c680a7161215141898625198a1c1ca298735115222c43f087d1110e024e0d5815f02b2060c0c4860501b600ec04992e88c4b0e341c480a70152330a053c02b071215e413d80dd0e8a18945888ac9154a0e4c33692ad05ea1c0c3828813014e2c62336c6db05a21cd457b88b10e56221c2ff8e9f0b7a1dc458c462584f603740d786250cbb0f6c93b88350db64cc2312c6d1035e26f439b45d18b7a46ca13dc27b071e0e342bc802b07121d142e88bff17ee2ff45648625106e22141ea91d71d3e0e4c2de9101180918961c4838f0ba200ac5fe80dd10c24a2c2ba8bfa8ba309ec2bc802b071e0e3406e87450ba2303461e81a90e7a058c8e98bed0fc61f7c3f2872b1156460c41c83d507b6571c1c98c4b0ee216f42c886d90da21cca2e8c27b00560e3c1c680dd035611e46058a8b188a00ac1c7838d18161c8c312827b0b971b3c368885688f306ac8e987e30fce22ac44584790e6d09ee1c7857915da0e24570838d15c609ec56f858b872a06d4849427b84f61cac1c7838915c215e4576838d15c6037442d8af50c4a162c2ba8ae68b1728a423cc6cf0c0909ee1c7857915da0e340da8ae28237101c27140dd8aea00ac1c780dd0b16070a06ec38f0af203742ba847902361cac13d838d181206d45458c310c4a1a0c61680a91855162e06e838f0af215d423c811b0e5609ec1c6811f15c606d43368af50c4a162c3418af08b170e3c05492d688f3075c614411b871e037408d8bef01ba046c1c78adf0aea2f9c0158beb071a15e45f18bed035e09ec0b1850f08f22fd4391862501521a0c5f840dd8aea03720e6c40f06da0e4c2c581cd0b25162e24b840b84be09920e6c5bd0b861dc468840dd871a03742c641b7a52e1cda06ec11d01b906963fd8b2a82cf1a1c0d240dd81ba1c8c2bc857504f604943a28b35036a03ec312880f0d02493c0f38e6b166d03ee4418835036a102c8d040dd84f60b4c2bc802b01f6059c4878b5507361c1442d8c6d236e174432e87c5031622a445988210b1620ec1b381cd24de0a4c06e87a682cf00ac2bc827b01f6046c336892512522c1c0b387370e6a1a043838b5f16b606963a495e1120a189cada416784f600ac2bc80fb0cda22c4459888710764fdc2bc838d152503ee169890712162d1c5a7839b10b631b48db85cb0f8a06940db88a9116603ec0b38821107647ec1b38fcd24dd19b62e18c6c8c4b1cdc45888870e8a4b7c205c1a30bfd029e44380a683ab07541ea427b8aea0e341c4838f024e00ac2bc811b0e8a2e5c395840b17fe2b845fe8bfb035e143c13d84230a62219442f883b110646cc74f85bd180a38dc3b8427b871e0e242058c01071e0e24205811b172e0e3c1c4897112da1d245fc86292b66190c9f481f513ee09ea205c3891ad1046e1c68389071e046c093857906261d143128b13222606d44589437110e2c642ff8723081518961c68389071e046c09383130af21d1408e8bff035e444c84994371162157c44387232366102e2de8546824f2c2408e8bf682371c2c015838f071a0b5c6718d310e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c516415d8dee150a046c06b00da04840ae868f0cf21aa413e80c500d2019c0468bfb11aa2a043cc862f159a578cac189cd0796050c1cf94291f8e39247cd8fc11182231440d886b10764a1437085530baa22d41ec81a9123d0576347815d04fa1e64035806d0cf21aa406380c5011e1ca439389b30f4e2a1a0aec68f127601ac036868f0cf21aa413e9117114e4464454885f12c60c7c1c9962102ba2a143d380390afe26bc49a88e482bb09f488b88b10fa21c242a280c7017601b4035806911ae274c0a1839d0bb229942bf8039038a17d40da815d1f023e247c788b524ed176688b88a910be24d4492431f80d601b434786790d5209f488b88b31076229c43388170e12191c062806900ce44742ec83cb13a6050c9428e49063e3f04370855309b6180c1e945d980d601b433c80c7018a17624b1c68f00d601b433c86a912b2048413e9117114e4464384872f0c8e031c062862f011e578c3778361079628444b18a852b261d541cd80390b7a173c4cf89b7275616bc34d85a492c728741ca89631c4a2802508c0c5079601a440e8fc702862872505c1ff072d281e1689488934b1a0c5594973886e24e23b4ca211f5d14d63bc954a86a307dc12941ad81ae036493b4121817601a40338021002e1da4090852f026a06f499941218ed209f4036806b00d2019c010801706a225cc4bc8135119e4ccc713819f242215e40d68a4f222e22a4459880f10760f541c98341135e463c0a1839d02423ed47238f99099e14d24b9c76911e10d463b4835114be23c62ba857f002921e638086f905ba151a0e7c295039d1da63b48879264e4caa43cc0bb03791da605d87690afe07123b4c35104fa031c035806900ce3a342ba857f007206d47c288791502050c2a689cd213a0d0498887690be921e60348039036a3e140338e8d00d61d8c421887906824c441c987031da521e65fb87351162221c4d988e50a9a475a421c31921251e5e034806718bd1b162be8a0686a31b1434a83508d8b1a5413e80c5017601ac034806726820f2c2c2857d00720c743cb81c5036a1d8c3e483191f0909f64d2827d018a02ec03580670d8a096c16681fb14451b1613e806b00ce0962321c39300d601a487a427d8d8a28bc13e897317f628ac42186430bc600e443c88f08c871b145178bfb1456210c50887090e6622c444388a910be25cc13e86430bc22a8401c46439422031c32185ee93b310ec49c49a58d26288a421c683144e1c84421497384fa1b1451789a5145625cc5088723142e1a0c58549a58b0a0c724b9c27d0d8a28bc3849117114e22c4433888717fe00e42bf8a0b0a1a154c0a189a526320d3c4ec8973024a14625ffc27d15412c2e4218a269543475c4784a178d8a28bc18a8a170af244b42ba87371542282c4548113161509f613e8a2b17f715f41ae8a078b0a005213ec27d144e1a3c503479980da01ac3cc4a0784fa289c3628a2f127701ac4e4484380da01ac340930d144509f638386830e6622a442f86c5145e09f450883150aea285c4218a0a84fb1c1c34187331152217c13e80390c872fec2bf8a0a84fb16f42df8a07142e3d6c25386f30a3a1a94505915f084648cc49d8a2304fa190a421c82911e11b1606380c500da01a401080170e9e2ffc01c912d0d8a28442ba8a0b108616f42e18a170a4615c43938a270d821aac47881310356047c7a1484397fe1b14508857d14561c1439a88a72232210c3cf46c580721c3c2e3831d14561e7c362916697ff2ffc2bc8a1097ff15fc505858514561c1439a88a910be2fee49a88f09087502c3548843144d2fe628e87b48ce70e141da95070ce52fde384870b13652fd627584ed284d2fc684c86a097db57fc3584b978d3e1a9415981e096bf06c493b80d902bd2d5616b82d317d92d2e22085b926c12cfe37e94ef280d2cd68218fbd02aa3a52591cb47167e173c5aa485b9876216c61e4b1d9b42170c6d64b19878a509c1e6459d80f60204770441d8df21674275841c9627058cab34b09952a0f22583c38906f52a7e3848a9e960344442a14af7a39e40ba57ac5131a112b2656485ee95e31be4576c52b0a5200ca564c5f70ef21dba545c62918461eea53ac6911fbd28de08784ed1d091d7608e89f28abb183405f855d0eba17d2510d0c70a9a42f250dc63704d61a824fcc4050d411fae3f58e8893ef0e24136828a93770e3c4dd498382da14ac0884971810e4ef24b6c1c7204d24a62498f60921f00ec27c437586ea27e2483c0cf1e9512165a584851631216e62585cf1869207ea5c8dae8ff745aca978f5a8f971bfc77c47c5876a0e141bd47a7a226446ca14464b80ce012c855404d809a1122312d0ed0c96421a2b3d20d07720d342b3461984da0b52300d1e927cd14de37886f50ced135e262937d097d0e8627692f4839b09ac31b95e482cf1c942f0939881a309ac0f240a7894e0ea2049c26b0c6e0792015c0a70afa00ac5ac87ff165d00ae2bc80a7005615f404981cd07120344675811d146e366a068c02b0afa029c068812786623682068c0d102c615f4053838919a215f405383890ffe33c2068c1cd01a204a404981af014e00ac2be83890f961f8c8ba88612516584c67340d18126029c015857d039a0e242ba8d6b19b204740b34093814e15e41c680930afa348a049c02b071a029c049857d1a39) (q (ReplayFast.packedGroup 6 0x90c035806d1f1625647e48013004a4cac1f490d10c86270201bc05d06b2008c06380c5006e21b43c481232c3e090c3608ab9004a43b401b805d00d601a4a1f835900461e2412183e92c3e009400b80bb00460174162809f00ce05247468efd026a3a520a4c06b00d2019c3b141358546241a01bc05d00460b1401b895c808b101c212403797ee017401182c50e6a22c43e888871262008400b81310afe008400b8131022601741ac80bb00460b1404f8069007206fc746854107ca1e5c203891503563e14773815f0c0a050c01b84e2804b07fc4d24023826a01ac033825b00ba0d4c0a489cd026a019c035825703ce00944ca802309ee01b403488f114be0494a18881310c6221c9458a97035a00e402280150a4654dc2fe41ad8af24c14540414980ba0d4c09a806700d6095c012802311e205242bc8bf7035a25e44d7864911f506b62bc8bf7004a23c439a88a910be4b5429991c50dc219644bf414991e2079c02e835309ee00e40228015039601b40348149041e18142de85710a164b548b781ac841f05242fe41cb92f2494c4d741499106221442f88ab0e6a1b643858967294226ba09ac48d00450096011848d0395008e09a802300ba1e041c58701018e03140128359027a0fec107932700260c2cae786f70de21bd40a483cd14de09f42578b9684fb017410ac5b72b19083e02e81cf8f0216d47d64135804604d424381cb80ba01ac033835904b504d602e8023071602ec00b8359027a0f940df809f08061d0c2648a3e8047073c02e806d00ce008400b802303960d4c4b3870b0e6a22a445388b110be446444388f112f204d41078039008a161c10a84231316125210ac70b00da01a403393770a62261428583150ae2266c2de87550bfe17f43668410841f23c42bc897912fe24d446f41cb80d6019c4c5825a8047073c0e5802300ba01ac0348067041e0d4ca1f8a1504b60e4c34086930d1e2afc4168ab2841f008c035806711a2095c0fd89c08047017401183531261008e0358067002e008c12d82530d2608220e5c1cf0e161cd4454880f254a01ac03389150d26072a0e7cab900da019c3498495086e291a0e2c125268906c60ae830e835b06ac47241a1a2322ab209fc6ff132504f602e806b00ce0b141a8412380ba0d34984412182860b44434411985ba1f1208ac5b11fd9036e0f38396811b020403e8f7a80bb023413e80bb00da01ac0108017037a04542be85750af204c401c805d035e036c5618a5f023e3cb479c865313da3d0206dc1150af200e402e827d035e15d404680db02321c1c4f34119823e296a06dc1150af200e402e827d035e008400b85750262151405d81bd00da01ac03480671e1a38ac7968f39023228a48d9860509b6036c09086030f0e1abc93b870b042904860d787070ca61cd496f88a911461f849ec4119817606f403681150af200e413e805d035e008400b857502623ce40358f2d00d23c3408c808d0242296c329834f075a0c644d74119822a15e401c827d00ba06bc2ba857d011a0484035806925aa0d84022811914b625e4383960326722a9208cc0bb037a01b408a8579007209f402e81af0042005c2ba813125aa3ce40358f2d00ce38ac0348f0d011a51ec5148991119246cc30287070336136c06d81cf24ed017608a85750afa23ec48f805d11be4b54a04405d822a15f448f8575024215e401c808d12361c1c13e81b5296a1cd445888870c0a13442de9353114e231c01080170262151405d81bd00da01ac02e834f11ca046409f812302a6036c7968f39041e1ee2091c8e5223202ec0de827d00da01ac0338e691cc2195c32a8319062e50a47398e670f1e24943b3910b0a1621e208cc121069e239405d81bd04fa01b4035806902790456090811502322fec48f4119822a2404046891b0042005c0e28131017606f4090827d00da01ac0349117114e048c96a8119069e23940a1813da28a3e047c488eb0ca6002c1238f908247045448091171152217c0e291c511f5046613e81a1036223ec2868713118e0484036806b00d2019c02e812302324b540ab8151069e392c72088e508a2113c0e8820f23e104560e280bb037a008400b8131063e00e42c2827d011a0484036806b00d2019c0d4839d14b6233c52f8a4f0e0e04f47c08e3f1f123c3432981ad089e04547c88e01048e3dfa09ec27d222e22c43e8808d14b61c1c4678021002e04c405d81bd024201b40358067028604f44d7834f12f24b54a298b5f1c563cb479c844f1c010e7613e81a9038a02ec0de8021002e04c418f80390b0a0234090806d00d601a408f8f0d1e5a3ce41ce8ac30ca63d04126848d27950e7608f827d03520484a0488430fb226cc1a7897e863f04842fc801506ba161a0e2c0bb037a0234090827d00da01ac03480670b0615fc4788039069e07144e38a7b15861c2c0a181b51f0238fc7c49277066e171430141c58afe00e44788583017606f4090806d00d601a41a781c5139a2a0499a81431f023e2432989ed1f210716090827d0afe00e4383873511621f44478834f038a0c7c1ce8901028606d40ac91450226002c475439d84fa15fc01c87351162221c0d7898924ed0c7e13e87351162221c4d988e5035e46ccaaa85bd136e14747ad89aa838b04841a7827d017606f412381ff03ee23640d789c104fa01ac03490930726) (ReplayFast.packedGroup 6 0x347c5a8811d03521b4432e45cb869e267a1a4c0b90b961a0c5ab834906a62c940da86cf0da24da21a4d47f07260efc5ad944116820d24354911c8b9702e434185cb07620d4c808947f04da2f5a2e5c68310ae172c69348578d021b3c36886c3063e215c3178988933f1e940fe8261070e1c0417180290d021ca41128347114201ac46384192bc50cce1999381044a1ca403a80770f860d0c1a383c31ea50cce23286bd0665266e1e49271057225f423e833293230b6c00982a701fe0d1a4c5c8b72b952626112952491b31b3c36194e68faf1f0c46c40b9931602e43eb89950d021ca431782250cee578c354846717b62f042e3879e8faf02e45e942a78f2e1e2205cc2a70dfe262c01486810172098434187d713122d5a3ebc683132236dc62687d7272d264637f80290d022626394862f044a4e044c447d78e0a581205cc2a70fae262c340868301722d5c58a8b5b164a18bc1cd82252882578c2338b4081731cbc4cd80b88faf0a9c37f898b00521a045a88ce91b5e1a0c6d5822527021ca431795e308ce361c3eb8d1f13130b141a98f13116e2352153c029054e26244ca8991176e2b6ca3d8b7093231e2400987010e5218bc9c081030f2d2626153868304c226241a982c50d0218bc112897d08fa578a153c98b00521a044c88bd3132a1ca431782250cee578c35a86b708ce0a9c3678bb715b62dc45cf937517810a9e16d834f068e0a9c1a1499193161cbc340899104c22b4434189890c5e08944cf95e316b62c94233839b28822d024c4c9891ae5267e4c5899113371a04394862f044a19dcaf186a908ce1b3c368885790ae34aca738d1493231a045a88d6f0d0636ac13082250c5e311caf1812908ce476c6c3498b933626444c5872f0d020c7c05cc0b922a1266e97686b3142a26524c5c681131610944cac68317ad10964e481df219902e62dc8575086a02e43418d2716ae367c2128d8c93231a044c8498b93161a04341831f1ae5262e130898a93231a0c18f8daa93171a04341831f13133134a3d8b56930b0e24b0e48b586b2573c16e915503de07f4380862f09a652c2292c525116925fe0dd85da92f304040984971894a02d24b3c6d10d86537a2b2c3a32bf6170c0b18564913322640df496387464464915896323451d660a1875892c716f47178161015d25762da92b2929316dc0a249438d6a1adc06545fb8d6a4be427483a88bb351b41df85d90bf64e82258c1a9096105961da83850e4a48349768165202121be437859491f7058ca6540b1816223ea1ebc26d07ad24ee28d88b483e71b4493b41b1871e150c0d885210a3e080c0f9803292630afc16380ca92571c843598774924b02fc0de491f8bda032a48dc3b9139620b2090c717024124561ca81b523362122076c25501da0962483c563061d240602e87252902041c0b848fb86b219bca8082cb037d04661658868816302c402ec5e100b902c61da93a102320b741ac866f14ba0b0c05840a381ce028a00ac015160123c600a897091d700545f648e5802a2bc246fc01515d919ce00a867291b3005457b48d7802a2cfa46ac0151651234600a8b8a919f00545f048c9802a41b22f5c0150bd51ac600a86b086f300541bc45d7802a175a1f3c01507cd064e00a819289a7005426948c7802a4e3a45ac0152aed127e00a849e8023005400848a3802a498243cc0152b5121b600a925a90d3005495c484f802a38b2421c0152a2520b600a95fe90570054b0443f7802a0fda402c0152b99200e00a95948fdf0054ade4505802a14123e1c0152b751e6600a942e8f2f0054ab74787802a540a3b1c015215d1d5600a90a88d8b005484a46af802a4f1a32cc0150fdd173600a85cc865700541954643802a3a1a301c0152581032e00a80ca89ff005427f4033802a00ca2ffc0152221176616e8719077e3f5a2ead34d2609171631a95488acf393c1a24531818e3a12212c1af2aaa1094442444f84da1f0a212c709100910062f08f5a822f04a408b43e58352047440143d9865e053a004c0090b510d463928350873b0054390856b1c590dde31795f886a300541dc884e84a31c9412843298d020c7e11289c8863b0e2c00a87250acd0c66828861f05d90c5e31786b30d4d0c5613694b7021d09f622392e50a85083eaeb80e70599072e0e583770db9072e25380ef0d4618bc04841ad9eb61bcc0a4c5b3094e03bc75785a882830054576882b006504f62d785e10de61bb42d2869700d9048e37c80c7802a0ca2062c1ff1cd502ee359890880db178482c406b802a562a034c01503de55bc31a8af080cf16cc967405da9ea1b941c2946f02da100201cc6b3259900de2d984a71eb616a4012c52b02dd008e8d3860480430ddc0b94017a652052a00ac05d002a0d7c00b80150d8a00542be813d1291005e00a86c5002e005401c831d0b8e4c5400a88b9157d005e2c2801580ba008c1ac80150042005c01285750261009605d932b0af206fa011c01500460174162895d1256236408e85752812250a00ac02300ba0b1403580690042005c0128015025e00dc036932b07d20d045fb806680db00dc02e835317ee008c0128015058a019e4988067120219244bf406780ce237c0a0857f11f5019e88b88a910be192449a88f112f100de011805d058a2572012c05d006e3f2455c802300ba0d641c580370622))) (q (ReplayFast.packedGroup 6 0x1d443c08d309b3b52041d88bd59c9e0d02001ca95000523ee5e78b87172a2f545e288fb15b934c669883f89a1f1fbc6874d9b8b72131a6b8d5d51ae12566127823512b12c6635c85e51631193e6cd864f0ca643726cdd0810c9a4222254c4a90195366600686a08fa30f643e84d8589521a7a6c0c2b304e535c66b69129001a18d489f4d6d8d421a8c04480c686b70e2c1ad877f080535a602b8a4e8c2f185c9094d5b89820b7c3a943dd80260f744bc94809a9f00bc00f81309a9337bc18846418e02044c17d86409a6302f40df465d85b61ca432e4d2184b61d441fd47538ea60fea44cc40311320fea68bcd8f1b42173c6dc497f8f0225fa688ca6300d5343e18e830a9a1724d48cc94cc9a0f17d4681c0c9079933ae079850899c70c241858055226133569859538999b050c6664205a6260814614cc29062133367df8fb90d9a3ea2664c71b06ba535a43fc87f0e653316392806c994f10d408a40b9844a1a3c05c4b1f963e329c8a74cb7856e1dba64dce35097d32361d193e698db50a4363958898d74a0c2209217040e005262fc513291d29b604e843900b505de1ca849b02ee445221fc20514da0e3c9898309085a10fc3f74af5ab0e2bd262bd2d71e65312e21987ee98931bbc9cc4c4596fa4a2c5c04c3b880a094a5f0c69303fe15a2154c2a9045118b67b783ab0c5a4a0a42acb41164a215458a4aa1987606a4a248d1e94c71bdc5f045db8d26176a101c38f040522d654a88b48b971bb42e549898d1e262248dc3b5123517663bb85d88aa31c3c2a849ed8de22a8218ac389062918ae31589ec8b3b01f42ce47b98a3e298a23bc0650f710de623b86a082d30d540b4437386e60de2451c2db196d035604188a2807f035401f44d9807a1362621c70b0c9121b64b0886c93471d144d14c3d8d1e53fa421d50710852a5e3448a9698772c940da8b50986b04745814c2d8712529a614c0571bdd3086534814d05c23e2a609c7050e1632ca608c09b27a1303630984c898131084377867a97ef1bdc17d8bf695431bdc5508a6e938f1c844e346bd8d7a23aa584c6f70a42147c3cb830c893f10a421c849e938f231c4e346318c625522060c0c11611301616d8729069e08941a38701028e41543cb4bff875a2b6a5fdc6f717ef298c5f04bed863a1e5c1884be185be0c741f187ee87830f043624af595ea341a5d6c35907161bdc290851f00d51d8e0fd82c504b91906a3e86f88ad71de42b545db8dea0b7c17087630c8115ae1ac87210ad6176a5d1c68316ad2e2e16b836c96bf012484f48d388ce1c9c46992c4967f1c243858c98965302ac6474b0b886a1322580c12f006610ac00a4af7a88e207a578c70b0e0e32ba576d24f290a3182101c203012e0a3a2b0c56117452b462378570959b1c2ca464ab38e0e2aca561ce35299d260e175898286eb0dd4038830a957f10f421587ee909331e468b88491991241e16f8906957311942f74ab38e121c2c64d4a0194020a1a552c129292d2a862f0837527312a5e31395ec950f03a4145493b8dfe24ea540cda30b7e364253dc7050ead29960998004905b3bc42f1889f1059176e35888eb1056176a52fd36f21aa1db252dc2d504ca1ae42574a4f820604c2523c09b098928fe12e832d04ad28b63408a2c945f1a048354a2d887641aa055ca2d01561a04835862927be1a0c21b8bac945b02ac3408a2ba0d61ca4112846f261928a646f85a4944f07fc7d24a23840207c4019462d8c5618b418e4a118f32284424a4a21817a03242844a1d8dfa18a4ad94a1785e63062239c473045e4c32508ce3509852806a3c828a93db10c431e49e7aaa2135a4e9c5af0e99207e40f8d96939b12042a145ab8a3a16c455b81010b55197632e8346938f17fc37c49c18de616924d9c6ff0a3a1be24cfc43d00b521e637f85ff10f12646211915e87870f0c0654901877a032a3fac02b05191f4672793a08cd7400c24a465d85b60cbc0a580ff06150c76096831c8b971bcc33585708a33147432e4017868e18bc00b4175820205d2199d20d09e64bb2194c2e30762506ca4040b986660962055c0ab0af202e218ec12b006502ae05c80290d0602ac5ab8d8d0e120ca46db8519063a24046269605272d146634180ab1b1a02e41948db713662f5c6cf8261138e3132194c68301562d5c05c86831b1a46dc454885f126a27020e2c1bb06a60b2c1fc40ab86521ca405c80290b9602ac6c8822506a6215c9c0870519be264461b81c50afe3582055c5cb017200a41a98729044a4e044c888570e1215fc96b87d1133e02ac1c98519185624d442e86c32529146642b94090a32335a055c353044a1ca43fa834301561bac00b499f966e2bbc0e28b148fa331446bb81c519e5172e3e880b90b9615fc61b8d610a5e266e17792d728111f4611287290172172c4cd857f1856343496b8b371aee06a488b94f1069222c416783930fa20d2c09c8158933714bc96b91da8b971a041a7899f1336172a4e3c6831b1a1c24a1589c18afe35ca4d9c6831a4e1c9401485e127320e4c1e189b3222e067c75549b7838a50ac67249b389fe57f24d7c39b069126ae727834a934b18bc43c465d8dfe52b40ee45cb844a0d0439495a50d024b1c233814a869346dc459883b223a1b2c1e940b981720d243418dab10ae172c32e485787620d4ca3f465d988e) (q (ReplayFast.packedGroup 6 0x117e2c384030029106e230868f121a1adc1e643dd86b2023cae7845d03de07dc20d827307ba0e2c18586f1256e004c00181fd0fde1bd437b85870f722afc2a1874325ba542c16582430482451c2848495082e1a921eec38b06b2023c18582e108ba07dc009800303fa1fbcae781ef0de2117c37a83dd2132340c321866b18ba35b2335c6f50de23e72321c2b507990f7620d845f07ba35c220dc2c31a610f76347867b25f208ac11781df1c5e0fe420f841519d61252153c62f1311023e04782a707ba106c2c3854b8d2a4cf2153c12b011e11742a0853f054e16b220fc4a50d490a9e0fe81f707161c04afb874d12e20a9a20dc45d03fe023c395835906020e2c2ba8ce3068e08944518345045e07dc0f781fd256e08c420d914718ba00bc4688273022616b43de841e88372cd40558bd888071224243825a86b754542d3408f8806190c22e8301011e07f420d81310202161c22e81ef06b20e2c3bf835b0d2a0fec44c8d21228e152c1c046438836100c1ac94d50b0d17b63178c231b51106e201841b0b061cb4095838b039211740f7835917da2eb418087010c6a1be220dc12b0716072422e81ef06b22fb42308bad085607f4463842103fe07dc2528baa8807106c22e81fd011e15d4098810127420e2c1808381056207dc1ac88b503de07fc2f68da700ee48fc24786c5037e100c8d58baa8bdb15d422e81ff0afa106c0fe813102024e841c981f7116a07240f784d302261a042d686dd17b2563c454885f0c8617b46bb4643a83a2f5a2f6d28b1b45172e0ff8baa8b5b11740ff81f71755106e1c5808f06b211740f781c90aea07f438081f703fe0c0467185ed083515b63a1923f091e122426444e9a2d62eaa20dce2111321d0c2f9841b09d248fc2b644e99b4e096c2e585248837121c246841b017a027c274441b8226428420d456d891e1224274c4c91755106e34786c1083d023e22e82cb058607240ff81f7244e106c3cb8101011e15b49d08803113613a423784c3175515b62d6808f08360d6432194d50ada11aa321c45d0b5a072420d8359071607bc0fe8d0f0b0d17b63de8baa8b5b072416182cb011e130623180ca883f332c2f6408f88ba072420d8797020a0e2c0f7835903fa343c121824103fe023c2c3877f083e063c2f8950b1a0e190c0e5866a883f0e2c22e81ef06b207f40e4841b1a1e023c2c38797020204140fb81ff11420b2c1218241083e4e841c983e91006130425585ac8eab207ca238a80898329cc3818b350d9e2f6c5e994472161107e1ac845d04860e2c0f781fd0392106c687808f0b0e29cc37694d505861302047c45d0392106c3cb8101020a0d640fb838b03fe228411582c3048609042be808f083e1bb426093a107d22f644ca8b348983429c6cc441f88ba090c161822b06b207dc1c581ff0392106c3cb88a1020a023c0f781fd1a1e15f408082cb04820c0408985710b7a107c9d083930c861b1424a85e708462f6426086831b6e35cc6d591631b3d1306ac788bb1152217c29c8d76883f403c16582c3214e1a8c27580ca811f1c9c33c857109e6023a20dc45d03fa00bc09885750b0607245d687010602107c230841b2b55107e0178131085608ac165824304821254260872d083e18d421044c1805e231c33c8c0909ce1294284445d86b20e2c26086f10f12072422e80770f4a1d543b48e2111d51da63aa876911f6256222dcd8308b62a6c2df8d9492b30d6412a870107160c4426086f10dea0b7c3c481c908ba192c03a86f71bde385c55f8461050e4c0c21048fb892611723b4c35909821bc495b87550e020e2c18886f505be1e240e4845d0c9601d42ed86f70f4a48fc44c8def1c7e1d0c55f8c21091e11f424984c90842095470b890d095a1aa447d85f10da21b3c3b48d4291f723ec54f8731114e44645ed91df25a62efca708bc88eab0d643d284c105be0b0c162827307161bc43c481c908ba01dc3aa835909821bc43c481c908ba0e2c18882c50e021bd416f864b12b21e941618d7184e636624acc46112b111761ac84c10f120b7c22e825d04a61a3c70b4bf585c235b23aac6a711d511761ac84c10de24adc3c481c908ba1af616191470ea9117616582c306b21304378878903920e2c22e8e2317ea23ac35e846512192fd622e8bf50b0e0d643c482c31c46130416f82e10dea1bdc0e4838b17da2afc2308495121a108427384a521bd2fd61ac845d0f120b0c71187a509820b7c16282730392176c37a838b0622044c2ba8467185251ac24a86b521be1ef435284970bdb2f2c5e98bdb1e0a2eda22ec2c506b20e2c18882c305961e240e4868f0bda117409685868d4f1bd437886b9284e13ac353445d85960d6426086f50de21bdc3c481c907160c446f787ef157e35c4475845d17ea10826b8c35909820b0c162868f0f4a0b7c1708d708bdb1e9426082df04e61bd437886f707160c443c48e4107fa499c2f68dc89c8711ec2b845ed91d6118c2f685709c831dec6cc4e3f87160c442ba8dee9c5f077c6d482b70d4d1fae3f58fb09c5b12941324e278d5a37e26adc38b1ab5388e260825905be08a2710d14708060fe43bd8d029c2f1d4469882288adb340c8a3856c9c032fdc187427784ee37ee0ab81551e4137e63178525a80a14940194dc98f121e941e64db38dae394a6d4d0a10d49369e12d8d21113a) (ReplayFast.packedGroup 6 0x161c07a821f044616bc4e9860d1f5604c4027828d04be355454f87351152208442f86430a664714370849d06ce333a111c52d0c3e117210fc6ad0e0245ac29687ea81eb01341ae868f092a119c2c38d4f06060bec1828701175645ac186852d20620a7412b408f809a0bec1828a95011e087c07a842b0639087e31786c481eb023c02b804d06060bec00185da811f03d42f9808f0be613a4026830305f6000c11140f58be62a54026830305f60c14317868f06ba000c40f80f504ae087c42a889b025614ec1ac831c91370bec27b81130c5e1c042c3872728d61be4354850b11362f6445a8a9318263d246d748b5a36e22a442f853316fa0e7c686489b97b244745498daf004634aa42aca950c5e1c04230846720f60a7418e852d23762eaa40fca950c5e1c0424a846108ce161c29d831d053a1e320d8c5b503611fde1c7828e859b18bc10f80d081eb03d477f953105991fae14e893104ad1d4e38083870c2519a631781df0cd21a82362c21f0f1917ce54a862f03ee034c74282c71285156e0fb8bd888bb1fdc1d4432790aa2c0a186c5b7181909de13b8db31c790c2e74e8dfb209d088e0308fc2839f399c8259019064e411a076d5f70ab50136001830b044617cc244838f070e013418388ba809b1d4c02682230fd6073a026c0030616088c244838f070e1c04356804d060e07bc0fe82fd1bf2226a026c96b0c5e0c2c35685f30afe088c0018387071e1c04076830d0dee1bc416f82e1172e127c20a804d0d8a1edc99940ed92d618bc356868f071e0e1c3a5874500061c0417f80571a9e158c0988e270892041428087bd0b56128422e82730d4219a407645f3941617ca3f5c563090e1224154475384460c2c1c7843508762eaa111c8b5061615bc1c788c100060c2c1c3838f04460c1c5bc88b50af21faa111c2230ea6073e40f8493039d1d4e45a830b0ade0e3c460830b044622d42b7838f070e1d2c3a28003118e23442b182a90d8a123431088eb009e1d4a475cbab02d61ef4abe809e91a315fc45a48c78af222d2111c30b071e15bc45a8223118348fc3a94223861622d4111838f070e000c45dc57911372de43f5c14f078e1faa111c62f0d1e0e3c1c380030e020bfc183857f044601d403b81311132226c082866904a9088e31786ad0d1e096411181df09fe1a843388494916b15bc2f9481f903e0c322f9c00306160e1c1c785f2839f0c2c1c783870006073a44dc8990d42077c12a4899abae0b320e7c30d0dea0b7c0e74447888e312a40fc30b071e0e1c00186f505be35c405e95d7103e27e412a415d82ba0c322adcb090a8511762ad845c84a34f244f341cf84a235c435095d7039d21a62ee8140903f4314adc825484a31e248628251056e094a1e5c0c907951fbe6b986ab1aed1f266768d25072a32b23c4c0bd017e1b0224ec49d13510c8638887570642230224ec49d074656bc65f4769a4520a1a339c0491875190e66b8d0d11fe323a30ac70113a517964ee8cbd07360e7c62c42a984ba0aa412c45ab8d4a360434f443f8f0616aa188d22306ea2fb2185c00306160c443d281fd0bc90c46321831113760c2c0fb8d4900ea000c2bc8a69078e15b421f87c88adb187430a8144887f0c44001843f16ed0c4618880030616190c5bc83c703fe1c045d585b70e9a15b430e8672842b08546dc431186160c2437a8c292a8e3524188804f0c861d4e0b58baa8d8b156c895825304ba1a3c11446738f92338c18095ac8c87190c0fe830b0006179433946a7835606a469146738c8607dc00181ff0be72de42f9464380060c2c3d283090dea30a4aa38b770be70f1c0e085f2861715fc18545f3954240da1acc421095a0d621eec0bd013d0c2e1ee830b0a7e000c2c187831cb90f7600182dd0be62afc24483dc8be717cc0fb83010dee07fc9bc8baa87bb0f1c91183dc8be71c04188853f0b0615fc00192148bcb0b74ae785db92f23f0a2e5ca5d175516b62db90768ad710bc688445d8bee18821eed13b018607042f987c9213a275c4f789eb14090e2e21789710f950dd601785b1095a2ada1acc1711f8509461669168839f077c12941c9a05a1b5482540b18a7e4852001c0030ef609440018359071607241ba897f0162073c0f7845d0dda07dc2d6877b07ba179435c877288bb1ac447583bb1631073e0e7800301620d641c581c906ea25fc2b5877b0e020c448aa86f10dea0b7c475864b0ea60b14aea86a6839f000c1ac838b03920dd44bf802f003e073c098830b0de218d447586b91b090dd60018375262a11742c345ad8ece2fc222ec45d03ee0e2c001877b03fe16ae3e58baa8a1312b42d544598e461ae4ab5437586b20e2c00181c90e46117433986b106ea07bc2ba81f7213207fc2d6866105832e4c5db8bcb17a60b0456d441b8dea107c3f7432388c21a3c48642158d0636da001c359064626ec0018fc904290f764bf878110d20fea191c003064607dc1ee4215842a2eaa1eec2150b950c8e00187810e02455437886f50afe293c03a83dd058a0c8a1eec38b1f4a0d6422c8d5a86470d6400187a50e02455437a82df0afe1bc45278075058657546b48d9906b20e2c7d280030f4a455419185db0d1e09641ee867121fd0f7624a808f8a022eaa001c38b06b2023c18583dd2b9e004c681845d03ee000c0fe87ef03de426420d8c5d17e9)))) (q (q (ReplayFast.packedGroup 6 0x2ce02b82db0046000c05982c10e520894a45834319c618bc06083872b8237144a186a08583000c02b80ab05b6008c5cf82c1070e573c451810106fa0e4c5ff42c1800602cc0e4c05701562e7c39b88a722320c12059c02300ae0c9c0558bab17261cdc4548359058216dc05981fd03923e821accbab0e5e0d260a486670b0d0c9e1c3882f29a605b4451432389e61eea059cbab10be21c45db8bcb15b64ddc0b184231002125c059430da3fa12fa182cb9317b656745eb405780ae016c1078003060a016c5d58149173e2e4c5788735115220845c2849b22fa2f2a182c00306090c2e3418cae86071a0c693402380462eaa10fc51b0e020bec095812d0605008e1a78023043d0c0e06394588047016c38083871062008a10fc21f069e000c181421f80060d3c10f805b0ae6083c5598b9f0e6a229c40b8327172606a4a1c8b84841f1c84359868f041d087e1a7800300ae016c1858bab0292087c6308cd7162a339438593fa843f2e7c10f8adb170a1cf45e541498bc204f4200814918910c2e001834f060b015c181cb9f17262f4c2c58b8480af1c0402d8387004620c45d5402380ae008c3d281fd05ba0e1c1c9837d2b9e0dec1388979059b2eac14ec387152a04b41c5831c80af0b741c3802307260df41bd82710502000c0e0805b1542015c0058245048e073c4ca827680af058416e8a950e02044c0808057025a0c744e385c515661cd445487e12369015e089897900ae013c5d59233170a2edc9488bca84071d6c9c240238006080c5508bd325c61b3c011420380062e7a0e7c247045a272207accb119e224546c7408f8d4e023c0da8b528163031c4d9406180c20e02047c6a7164d01a621a88ca80b7282c034805b000601341ae808f03ee02c46da8db91c2a0e3c9f388bf118a208441d8d2919e2432c65840b1811e0e3c0fb804d06ba01a402d80032a1e02c410a8d2b19e61ccc459883b115220848658cb28163016c047838f03ee01a400180b10d061aac5bb881c81631584058950f0e6622a445988211076349c65790cb19dd023e026835d17b201a402d8003011e2f6a058c3491a4d023e4ca950f0e66229c88c8b7927ce2f5a034c06905ba000c0fb826d01a60afc616406980d2000c026838706ba023a034c003009a0e1c02d835d0e02073c07a806917b202c45ed4069801607f40f78003009a0e1c16e8203152a0d7438085af130601a4434872c8163543c39a80b1043f0a745db40f581ea2f62101c2811f8503d63c18bdb01ea080ca878735114e446410f829d823e2b6a10fcd670fde3f146b741cf843e2eac16e83870006073a10fcbdb0e020e1c026835d00061e0c089805b17b2080ea87873501ea02c20e7c5db0393015c027816a81eb46345d540b19152229c42f911917ae2e7c9a88c44811f15fc21f405b811e1a3c05881f7071e1ab418786f10bf6016c55f8bfb12621fdc8f2804904d2032c0748097092a11841f3405b81621a3c0fb808f071e0c3c37882e10dee000c2f983c70d5a18bc026835d0e02080c35481cf0b0e05342b6861300b608cc11c8671092a108c24f829d01ea0c2c0e486d51e3a3a6202dc0b1009a0d740e781f7011e0e3c18782e104061aa434782df000617cc356862f0cd6118423e803304ae016c15d8b7701eb03d46aa41cf84061aa4058868f03ee023c1c7830f0de21bdc00185f30d5a18bc323804d06ba151423385790cf61e0c1198239028a1fdc8f2869b043e16ec46985bd128603a40e78e15090a17943cf811f0f922a4c95541cf83820f1c55081ce843f127c25e8494840702c434781f7011e0e3c18786f10bf60b8416f86ad0c5e013487f8677064609a411980330406032a02dc38f061e1bc437b849f013a016a07aca9f043d02c604780f5175618bc347804d06ba000c38084350b721ee42bf85430d5a298c3c186ef0a423be43cb8387041e1adc4a1879900ee026424a84bf002a19c4058420f8c5e1a840ef867681eb083c354800301ea01341ae8b7917b244745ed420f81ea01341ae862f0d1e54ac2c38bab0c5e1a3c00186a103be19e4237847d02d6083c12b81fd07ba4282111c89904ad03d65d5804d0e0218bc16e808f001607f454a81ef0a4a1f4411f8245070e0d7434785870ea616dc3a6861d04ee1b3c3688411206502c634d81e4811f0134047822306ba0c1417d83030162012412582cc8163000c38084350b7203d425f84c90d5a1294058923e84470134047824b060a088c02482cd8fee2eaa111c08f091e023c2448701009a18bc0478075149e1c9c11c824b00ee1a3c1ae822323ca11f42c386790b6e1a6c25f4223813e05ac2c340b1859a0c72047c701000601341ae83030162023a07ac5010f063be2047c04d01ea0d7404783030e02184c2c340f5811e0134182862f0d1e1c04393846728d6293c33d86b70032013c11987f70f322eaa047c04d011e000c181835d0e0202c62bf80b0811f023c0268303060a18bc1ae87011a9e03d402b8d69089204c439387bd004e088c608837904d211bc2c389490c1a032c4a184a109e90a762f2849d0f363852111c08f009a1c043178d690e4e1c0c377856306ba0bec182868f000619a412b82bb2baa1a843548b7917b2087e39a88a71166205c41d911d07a6212207ac04d1a9e0d74001808f06060bec18281130d1e1c0424a846508ce) (q (ReplayFast.packedGroup 6 0x1a6c0624203800607dc1308049004603441c7862d040903162b1872300061d0c3a580c50ede35241e282ab0096094a059c0490582199c05980030e0209ec1c7804910620d3c01182028583000c380827b071e0124418834f004602cc068427b816603d60118bd881672f84024c0f505ba012413d87a4809b013416d80030e3e4a343a2858319c60d1c05983448507013416d8057068e0c1c67140f5809203d40268261050505366318db8826308741108d7081eb012438080f5050609840fb8a5d13761bdc37a82df026215d42f492090e46353c325814d055104c614180f50aea0b04098857b0eee16ec0a242c180920b02170cd8f238a35d216cc4ed0ed90b36352869f0d764282160c38f040903d616080f506020e5c01193151aa905761cb8baa81eb03d4160815d13da4c542c3415d809226ec16082df0de2037c5d5856f14b6105413240f585820b8416f86f7009203d418885b124460e3c17e82ff02ba111c5d540f585821c0407a8777059a0bfc87c42cd809203d445c89bb175503d616080f506020b1e1cb813081eb008c16082df0de201244dd80df1aaa03d452d42c180922974141ca0b175509ee0ff85ca843f3c7471c40c584521d4465b404986ba008c6aa80490189080e6948aa11b422d64678827b196103460688d288263008c6aa40f5886615ba06fc2732132032435d8ac90ee9034607a8dac8143121c08a404986ba008c3498d5480471c04397802304c207dc1c7805b11de0124359862f01420c240688831270a298c347952b0b0d0346011838f03ee0284130805b00921c8447780d1139217eca3982c7253d0286011826100b601243598a1b0c5e1c84477838f03ee1c04050938501a22724119828f013a0f9c081803281a31a3c02440a18046098402d804905da1c8447781f70d1e272482885fb0632105c05082330fed02863598a1b0c5e1c8438080a105f6013c47240a18d6643fc1f380970a910126011838f03ee034418482df0dea1bc44dd804904c223bc38080a101be0aa4025864b083637bc252842f04f2366a06fc02301420afc024838f03ee034418482e10de21bdc380826100b620c460888ef0e5e037c2c3847b123e1edc2b840df8092008c1c781f701a20c2417082df11de16e45f6856b094a0a0a050c0d10142124c16640d18006008c130805b05820e3c024813101a21c8c0fb88ef01be080c1258c11057e247c10f83050036027421c828d08121edc16c8af10e690b6612f830f0de60b6423a8570861f22a442f86410c850c16011826100b60e3c024813101a21c8c0fb88ef01be080c1258c11057e247c10f8d4f120e00cc26980ff098215c216cc2790d3a130a10fca6d0609080e011838f03ee241c130805b0e46012460888ef051e479404e840504d2095c18284d32726247c23e857081bf087c70040d18e02008c130805b071e0124418872f0b0e008c130805b071e012447781f722ae2fdc06f80c705b208cc068820285b3008c024826111de2fdc06f805b03ee4794135820282631c04011826100b60e3c024883103ee3044477824d051e479404e826b04d2080c16c8723060a04c426980ff123e390a182c38f061e0f9c37a84a50852550a101c38f0f96455c5fb80c70066080cb1142cd804609840fb8255080a4792050c02304c207dc61d91e48093000c011826103ee016c1608049137602841c7830905be1bc437b87a50aea352402582a918ea17a40a6d2671c850286001802304c207dc1c7804913760b3416380a1051a097c18482cf0f4a0b045598735115220840a6430383822a8482142cd8092008c130838f03ee0a3c33991e4829b333c67f8367072a3202024c02303ee01240a681b1a496013c204414d829a008c1c781f7120e012417d82c100060984477805b0e0206c418182cd058e02841468c750a4617a4a2c869d0d321efa181c723049a0a3c027813109a603fc72185e918e906c60d8814d05b106c600182c1029a008c1308701071e016c3bc89d318e905363808023071e098402d804911de07dc096876904d60c748ab80c705f617fc37c8269029a0b3416381b10a7e05120d8c75b09521a7a0a6c02304c2016c001804911de087c380838f132607dc096876904d60c742848a690582093414780a1017e17bc55987351162221c23d81c11a860c9c55083988093012401181f7071e0c3c17086f10dee002c160826100b6000c0a6857903620b34125872f03821edc8a88276836331d42f487b71c850536024872f0b0e000c0118261071e07dc160830f0092002c02d89ed18e90126001802304c223bc18281b1038207dc1c7830f05c20b042ba8ab3029a012415d824b049a09dc5d18303035249da024c02303ee0e3c187830504c2000c147804911de06c42ba82e1029a0704160835908223cc473181531f050d6655987351162221c193c6d3154218146a64305804607dc1c7830f11de2afa166c02304c20e3c0fb828f16be4792160c3310047282c01141c98d761dca076cbd506f902ce11083c880af0b6c1a180031f421e9493883472726094a011c05705b6008c05980ed0e520894317909681db02cc01180ed2b9e1e940f782cc81db000c0e4802301662eac2dc82c1086a03b2160c0b3175616e402b82db00461c04096812b05821504afb42c18e4a031c37c9097043a17fa058d2230161) (ReplayFast.packedGroup 6 0x748fe441180aa0822204c729044a1a3c4a186768097012ca4544018a4e32ea1f3c3b127610f7601682e5043a572a191c3230d3d0b6693a89108327064c16c43c981c2036474843c1a70a1a84138803287530e2413680d3069e0c1417588d487330e241368409013a026c18280830f0e210c1e080b509421a8a069c38904da034c2048305013a210c1e580d4871f079c0d8438b881206c404e8786870f09b4a53437b8b66129c61183a912861e64523406b8d6618bc03543758b6e255495986eb0dce0d621b9c3b505f509fe3c08459105902ce3c083850b6e1d3437286eb076a45743e294fd29ea1dbc13f869b0a0a06ec05984bf26fe0ffa1aec6a9121104ee7e2813b219d06b6253810f062a1bcc0d6435984da389451b903d10050d3e13689090d6e529a1a3c5c71679081602a87ed025d07ce24b90ce82e3000c1cb8c1f03e602ac59681711a9a002c67f81af040a350c3849117137a4ffa102c397183e2cb4a3d85751a7107ce1028397001633fc59681711a9a320438581af03e508161cb800b19fe2cb40b88d4d190251ec69c81af222a0e54667801f175505c60018397183e0d1c1cb81711aae02ac5968205027e2eac1c4875d199d08161028d38868f0e5c187cb2d183e310c640417180160e5c67f8b2d115a3204055925f068605c466742e985d20c3a1a1c8a91166203c410883b163d0cde015839082e30b8c5d5840924963da471280d301aa006c0b88f0b146e177c25589c0836338948e380d282bb1a3c18f40f5817603d2026c337212600c62de83931255002e1cb82df03620b7c0ae87210ef6000c1cb8c1f17560b6c17682c501a61acc01c86ff00162334018804c836328545d5415d85be06c450a815c83630e5c5d582c515e2000c60f839701a606c2193c327188d0c2e055830a864f2d449528ca885bf0b7c1cb8d5685bf05741628003072e307c06982de863b000c60f43198d764bb218bd40916510c4609285d4861f18dc3c643098a3a0dd2113c633044d0c1e3a589a2860b18d420f430180063f720eec00303b9072e245847282cb0594a404141855605020d6c1cb03590bfe0648a8a834b04a40d242fd810a0dca06ac0e701a90bee136817d27710b7e38281b1999e5814596401fa496014c0d8801b003e045416e86f502e23da216ec10f146e12ba16dcb2d28f634e2163c6ff12b90b0659694cd1a850aae04280890b510aa64028a28853b5414478428d85c626ac1be428382a63e2209dc6a9027509eea0c837c81db1cac076422785ca089a135d5a502960d02134c5e9241909861dc87250d61083e0018b66840b04a492b94130e61080e2f4951c83ff0ed41c2877b0c5254049b283fe83fb129c8dd85b3021e1eec279800883ef0e24136837883df129c8dd80ef04d600cc46f87ad1eb604344494053a496014c20441e5894e46ec3dd8789039f139c26b41a78f02274a096c6811cd504ae2d785a6820b0b547b1827301924bd206ec7990991034637c81e50bfd031635982d48183253405a40b98e4a0d2c9408770816b1aec35c80ca80b700e402d85ee80d71c84966952b157219d2030c77b07761afa005c00b2295016e27582ec80af06bc06e4049809232743898cb480931c5438b8d92804736b45ac81af1a51005e2e880ae80171664a1340038092000c54a838705ba002c1a78729044a522c8e18fa501fe3014ae5400b8092016c005835d275d002e02d80170016000c16e83870e0201243188721152a18bc359810300d61564a10823b28d5005e50580230092016c00b862f0d6646ec6aa40178016012402d872100060b7438080171a9e14b495f40178e0201240018a95070e0b7402d800b025a04ac4e3827100c1002e001800b00b6573c0e78048800702d41a782db0092089406280170e4e0d0c0018057010e022418b80c080af012416d8727069e0894a458147180a034405c805681a304b449d40c58092005c05a82db069e1c047d081ef03fa389a05ac05b009241fc00bc049002e0d74664871b0e8a1ddc02d82db044a522c8e1804b81fe572a00bc0b500960124001801700b60b6c394822529160d0cae580c124e200b400d80ff0cba1d2c22f401780921c840258701018a0b6c1128016818b02d40118049000625ac06840b5816a012439482db009608943808016816b02d4024805b0ef22524011896b17b102d60248023016a031207ac6b321fe14d413483c4818b0124107805a816b02a46aa404b804603140018023069e02d402580d0816b008c05a80c583fe156a05ac023058e0d3c02d87791292012c5ec404d8e4218bc01c841d05d9012e4468049809615f40fb804b016a01342ec80f50e3e0d74ae787a503fa0b741c38a951172012438082831146293c4bc8221046208ac08283810dba1a642f887990eaa069c2f8875521d50136025835d018a01320fbc583009503d62c2804a818b4c5402540b580964c5402d40b38a0a44da025c04b070e02cc513826101e902ce02d804b05ba0124059827b03ee10247b4800b013a25e2059c7010092012c1c382dd1df210d405a80b304da113c03040b5952a002c3dc93790a421e5a059c701070e3be416e812d053a02d413884a700c1012e025805b04c209ea025c0b304f61c041c780491062080c2ba8a5d05be26ec0fb82611a9230a404e804b051a0aa424684c30992))) (q (ReplayFast.packedGroup 6 0x3ccc10880631bb2393c19f814b11423c940f08f4500fa062c7a6803b05364dea050c04b00e2017c08883b709fe0d4c2fc825b25ae38c47ae840308f63d5c7ac803d014104461a98781079e0d046f48e4f0222063456981c586263d1c7aa8f2525b63d320c6c78106a637a46ce95d5005a0b948ac41118f020d4c6f485670681017e038804b026608841a9805f046a08f427f92d71ea206347ae405f8442017c27f83b106a60c642a581c5015617e496b8f611c6204447ae41c5a54207141f49332838b13fc2fc8a0f1eba283c7a88e310222063636a8f60822308c423d8f451eb200ec050c4cf09f1017e1a9805f0156028411b92d71ec10286055878106a637a40e2822125ba032c05081710462042e5698f6081431e041a98de90871017e1a982210a96283c718805f04563d1401d85f909fe04647ae84cb09f1017e02f83531eaa37643c08de9038a08841e792dd07f23d4406585570c1e036426581df1ebe3d340ce8e5080e315fc025c54b0b0e028403a835300961c9413083b907ba1d2c580811105ce03fc1a2404b814201dc03a854b06a601c49c082250f86012c085811080e31bfc05080770a960d4c0c6811100e208d471d83eb068101c60e783530142152c03b818d092604446ce8071083617c42ad80ab093a43a20e7c0a10dfe01d410e8221047a08bc2ff820506720cf437c807701960ec42a5818d06a6073c1c6828728e61a741ad41cf839e15aa102c35307f208f4110854b228e1b042ad80ab091e43b485b86cd21cd06361a9810b8b72042c120856a82231bfc03a80dd043a0844224410ba2b60a6206ec489002902862a580a10b0e0ccc08c83530e4a0ee4906826b04422854130874b06660fe42e6865916162eaa050c54b06a60284394822510ae107434783dd058a0b0c12c82730412161c00d842b295a572c2dc866b0a6e119430f87b28143152c2c383530216028416182cb058a152c37f821102224784102856b0b7210d406e4111858a152c1a9811107be0fa40c685632665063612c96270b7215aa088c2c506a60d04223814b2c4e150c01689e304b1042e2a5858702160284115823705860b2c162854b23c22f6400584351421042e050835302165204727929d2665042e050835302160fa495093328217028416281df046e152c08583530ab602ac8218e9502ae3d82085c2c306a6451c9ad91292bce1a82050c54b0b0e0d4c088825b02160ec437f82110142586c038841b0be2063424e909c81430284b13818d053108463778432831b451c0df8c5d01e617c424e90b521ca1b3487541118a96161c1a981110532063408583b125420cf419c821d076e152c038841b04220f240558b34879317c422d909c842301c420d86ff079e08c4108838d27e20a1c02785ff0df21a742b5835b8f323c1a108c1df0be2084482691e10a0612741e442998e864492108c48d0be22c2c14c418d821604441d892a106a64cca088c10b043a0ec42a5835307da0f84088835b0f9612cc0c6821086b701c420d83cf03be10440df80f30be21f2c14cc3c902e2116a088c10b067a0ce410e83b1076e0d4c1f083ed0dfe451c0df86592aa603cc088818d0a7a12520c6c23127e10446088825d13c61252088c6ff254208c4050899f02e617fc088410b8a960d4c96e810b1ece0d0412d961b2c4e161a085c54b0b0e06341c6835304420fe414c810b04231bfc8a382110c2e11ac936410b831a0d4c1fc822102160a642a5835b0156149410a435b9d2a3ef40a98f60853308c49f891470cb106361a983f925ba042c0c6821d093e097411091470cb206fc0798b0b0a9608c42b5410b8a96161c1a992dd1c9e0fe40a5810b06b600bcb0d82210a960f3c4e68543090e10d42f89147112212bc360859d053202ac6aa4299a1a242dc74a90e7200a43a4876829900be065439c456b82e235522b3c253029600b400d82088ac722840a5412381562072088c11102450f2685a83c9216a428c447906e8ac336e40a68b1319e1156e2928db8868f170c1a3455990a2536a2a4c5b3287914fe74f9199251514d646a828883df1bf431493e903dd14b61c693dd12fe1e543fe45259b5a363c5ac8db50a375334553953c88030b9c20045098efa29d227ed41f09f913a627486930a9613f45d744e98dfa13a227ec501110210dc561912e89eb24e41cb8a1d085a288a274c729187a0894313898a89a718a46cc44c98b66129c55b44c3884641aa260cfd91ec512f631494ba882718a48dd43098e3e1a149ac93370c4e1bec112930d116e104c511427d8a3a16c431489b3061209f43e144a985c6159c1be449f8412278ca55449d95ee216c5ad811d16b633cc6d78da31b2206ac371405980b21252025c7290095122e8bb8188890b35e40948b5c88e743dc9394467813603da230c38d04c1029e35480a688bf058c207445d881a138a0e7c0bf0942073c0f14459916e00ca0b4c2e307620e140b4444f84221ee2224c4890a85111e3a5874325ba1af41fe41cd85ca073221fc2c517b110f6727835a887302fc25084fd09ad10ce37986f7131510ae34782250e52006c03a843d2b96096437b94aa88530b8c712441b8b62106a204c62f0811107e17183bf1c4907360f681cc861b16e41868d9a883b1a3c4be441b8a3a0d6a18cc3b90666071418c80ca882f129c8b592330b56) (q (ReplayFast.packedGroup 6 0x9946ac40579b6a2f7400b8cf5158e0bdc6ac4017834a34b40ea8cb5072a000c6298b5d015e36c40d7805707aa05840b18835107236944078887229e005c24240af96ba069469681d5196a0e540f18dbb0006314c137849b02c2058c6d285e1015e0bf46bc41d583aa0e4c5ae800318a607bc137845f1b4907560ea800318a62d741378ded02c636940f7cbdd03c636ec1b18ac71b6a356425181ee84df000c629882322ea453c9278d59022612140f392831b6907560d28d2d0006314c12f827d16ba09bc6d881af03aa35640b081630cc23692137c1e31b761c940018c531de2059c9cc8d931b4a16f4289816304de164213ec365034a34b40f18dbb0e4a000c6298363158e2d7419c8db1035e31dc6bc833f1b4a09f46da433f9ab2000c62981a51a5a06bcb06811317ba2b1c2dc8c6b1b690ce65ae81e31b76000c62983391de24e646d28d930b7a144c08e8ba08673078c6dd81a51a5a0e4c1ca81671969078e0f182ef034a34b41cd8c5307ca2d7217ec1292c262034409922b10c6103c0b081631b4a57748e28d92834b06946ac423d871a38941368985062a05f418286f106fe40f4276884f22520bf20d2c23d034a33d45ee8ac71b6a18a49f48e2504da0c143c34333871a09b44c2831502fa4f5427687892252280211ec1a519ea2f741d983b51b6a09b4269422f835614fa0d2cb5d17ba36d437e838d045e000c3bd8c531ab218a48c687cb1b4a35e40b1823d034a37b40f3825f06f24d0a137d185081d08be6dd8b5d17ba36d41c6826f196a356431481fd1b4a15941178db085bf047495281ab09150b2e40d928484df020c6da424184be19b42ca41e38006314a0bdcb37191e310c61541358e2a1c3465c40fd8b8e23642ac40ed8b8e41c454240c389ca032a05bc5412bbd028e00e8edc812b16242f84083929a000c27a80708033000c00c857900e1006604a800300be0064013894d025e020c912805f012a0edc1dc80a28107020c04283b906a623dc0bd89188147030c04480870f66078a04ac57906a6000c0388087004e02240a595e70d49017e17180fd00060d4c02f809500e21cac05b8328812b0e1417180fd06a2017c1a988570006404413891710762028c1fc92dd01da04d416f82411ec61a7c10495e7012a006c940424186a60fe411bc789037d04d61d8835301460fe48b892dd01da05a45d740ed80be0d4c1c282e301fa0d4442b901104de45c4076869f0dda025419485cd26c6039426b40ed81421e2426b40a382d245c4a4083b1014603b45d78339283250fc11b822b1cd62f62076d17102d2028c1c282e301fa0d4402f8857201e3d8c5ec40a381da0b2c02f8353070a0b8c07e835110ae4044137917129020ec40558333201e180c08c84ef067e166c26b80a305be08ac1208243210e3a5487690db026a3bf219fd4191f9617c2199c0ab06a652041d890e9048608dc0b8834106725062076c35301da4a74199433980be0d4c1c282e301fa0d4442b85b3012a0792199c5bd0596017c1a9838505c603f41a88857202209bc8b883b102d20ff43a180950d3e028426b82df175d025637986ed0b4a0ca202fc2e301fa0d4c00183b1012a50fc7e5805e812b02543c087430e82404434e838505c603f41a8948128324aec2d1843c81db08ac076409587620e141a9948107f60b8c07e81190956506404a432386461692076c3b1070a0b8c07683e685ff3d8c30f940c85ef18a49f486fd071206b41368e85021e38b44218787235e3da41ac834f0f6a26920fbc5130b9e2222029c62904da4d0c0fb80ef00a50b96168839f2ab90af61d18758853706d48d6429983ce39aa14ac38905f509ce09293cd01f50836106860684d704740d5960c84cb107c11a4261907620544138b1e84b351c451141db8df204260ed810880cb019404084d52435072e0e5890484ab0e243bd8372842332c41088b8683cb16cc0fe81e484a73da437a810e847b0b4c0b1823d034a125c205836c8493099417f90a0847b04a40b182f727fa2002108c9d1042108d61c486fd035a18a430c826d27d20c14421878705723da41c387b52b2d08be3c087f084231ff421880a90c5207bc0fe4205817a0f120f0c72b0e4a17da0e7c41914bd00fe149803e8257183c0b7812a831b1df44a441119e7a39b40a98f8c8217104412940e1851e2eaa050c4e70d8101c61a9800b00be367434980710afe038405080ab021604cc569892882170d4c843831304b6096474a90a7214a42fc8fb87a11222489c77e40e186a61ffc29640a186a613a2038c9d900e1017e005805f047a08bc735405f8016017c4ec813280bf002c1a986930ec6017c05080ab021502861a984e900e31e2c2c3405f93b2002e03881330222012c1a9807100be02841db84ff00ee032c0708241058a152c0c6800b038b16dc21c418d849e01dc5078f6108123d1c23e8f590ca636d2070c3530a96038405592d7125103861a983cf0626283c7a38f511eba0a5407082bd101248bc9aa86d51e8a09247b0411181420d4c02f8d9d00e2012c3c083cf1bd2044456983411c9e0714aea802d0295044603a878106a637a41a0814b005a082424982548143012c038805f0222028408c84cb07be0fa416283b709fe0d4c6ce85f90a9606340558ad31c623d747b08243121e3d120c6c4cb141e37647a38e311eba) (ReplayFast.packedGroup 6 0x2d62149c003068204745d18b5883cb493c02b40e78a360aa414982ab01ce3fc4160874f0a8a17e42d984a703ca1bcc7ad82510a92349a073cff105561a2c38d82930d5a18bc1b182c9094e0dec07781df0bda105c33d846d01cd0b26155868b0e3618bc15482c902c622bc84788730d5221ac33a844b0aa10b2634585c70e1e0b2465183a303562b12164d33d1a350b06164851b055221c44578d9e85570a4c28d80fd002e0aa415582c10593220ca6642c181fa21c44578da085571ab41bd8bd8855325cc149c2930552171c2a2851b05560b2455688c3110e0b02164cd5319021a2c99e42ab8556181c67f42ab918a20ec18d8cfe85270aa42e3851b05260aac7f88d008557160c69d878b24fe320a149c2a905560b2414992508593160c1d1839b18f61e2c67d42a981fa0aa428d80170556536469e42ab8b8e1c3c1558883117e5132155c85f0fe6457a154c0fd1aa90a4e46188872999050631481410d0a0792145c00306c10a26340891c84df1b6c12cc0ab0e6502be385917511565214057873284930da48c740c9929a0322117c11f045d072e0e5888c847b1c24a2b403f875600fa024cab30091001e35a800684130aac15441a38252143c0b18ba1034638a2102c11d299107a63ac86e12ae5073e171810f099904c634894b306ae1c7c37e8629129a33e4735906b06b60c240988249082a11620e4c0ab0e6d06fe055925e837b06bcb03419b86a637a20c9c23d066505be1aa846082cf0b143ea81fb0f9d05264808428827b0e241c3412b859e1be2079cc47183a1ffc5b740f186ae0c22030c6b30e420bf403040eb885a2412072c2c5071a0ec41a983fb07f24fc43c080e5037d0326087805280af33a4314839729e607ec21b8b8c807f16e46354025a8ea0e5a008c311067100263bc85e10072161400495fd1eee0044392833709fd0046001801106c20024afe826f091e15e40a79332801309bc2f08779004a51b42d78f770e4a032400489ed02ce331419b86590d5e015c2c280030c3615fc243847b01d607a42d1816f005a006c34d8693027a052437c8749051608240b88317141e375c6f08ddd1b9a375401f8dde81d7000c53785290a561ba42f0877928da16bc0048cc500223ddc34d874d0a6a0e42064c011124901661a08125015635d202bc003004a186c0b38cc50bc21de4a3680110b5e06f400480f101d6039402b869b05161d3437486fd025600b400d8209147d015e2f0877928da16bc00489ed0006331439280111eee1d2402b8391039e520c34d8289027a05244d986f90a56233c02c406d8b5e41da012c06d004a17843bc87731eee02d2012c06d1de217849cc86ef14de408c3bc87730b5e169434d8e3527a6000c01280c90022033407980eb01ca0d842bf92d7000a3d747a68f511c623c547af8f5900f61344149819b0a9a11da036c0250192004403680e5040a05244fb8baa8193004489c406d802206f2012c6fd002217843bc85af004a16a42d286ef0ee2151c1b889d2804b12b4012405d8b1a2b8a012c5af0dfa1de43a6839703f600440018f770bc216bc12c839080233ddc2f0877900da004441581bb0392032a008c06d004a17843bc95fd002203243b940118022141cafe4011802257f40a4805d090224e202ec57f1eee01b4012891b1de21784906884f0dde29bc811839d27a657f402e8d551de21de41ff83070006123c246836504ee0c2c621918a802357f47bb80108193141c48d406d8bc201742d7806d2bfa1384004406d8ef202fc06485e100ba16bc00484ed03261dcc3728516804b178402e85af078a00942d284ab0b5e17843bc805d078a00942d28f77071a1d343728771066e01b42f5882b0d360b2454395fc878b1de42d78a6f0dd245221dbccd52aa90ece0388d28874310d449c4395aa8a54e21bcc11d16a50dde0b0825286e748cc28e811504fe1b721b2caef16822c5491a8b368507055c141435baba218fa073c5b326c6135c91f80e704ad0d3e3278624869329a4aa6937884230844652431d9286242218bca0f14c9031608f811d17cd018635980610e42031216dc1fb00a5043e314810f03ea081c92c84ad006509fe027943a818b189c0628377214211c20d8c9670fd105ee0bd831d000606c40bd8c2b18a21c148db88a91162217c44392d724c647142998539187e30dc2858423156a1fec62341b182f6000c5b88c1f185606c420f80bb035a2b3461f92d724c506c6001817b1802307c6158aef03620d3c3ec9619186e199c61f41b18e5e000c57792d7131e30ac1a48c3f24c611e43848c4704fe30da0bdc2db06ca05ec1b9837906b505ee177817b062e0d6a0bdc365133635dc38291b7116620ec17792d702f6514c02f82e303ce06c41a74379883e0e640f39253293a323a1b9c2ef062f4b5c0e9831713e50d96a4e8bb686b7527466b43598e0e21fc32d434f981e52746864341a316313a146c3bf05190cfe0b19246867335bc69b87ff17690cde2f0806d05724e6217ec77b275904d6383813484fb006c1758f69013d04161d0810484df15fc0f142658f46210402241ef8a82078a05bc0ff016d075642281d483c7000c09941d58f5624420d2cde50e99050673584a704910146a3880510c5203bc1388445028102be0f3812c80af1d1419b85e92921005e6da8bdd002e33d40d28ac700ae))))) (q (q (q (ReplayFast.packedGroup 6 0x249c00188e1277e2084004891303ba1ddc38c80fa82fb029c0ee817d058209442c08aae84a3000c00480f304a20b9e0048003023a03ca160c17d00fa01ec1608003001203cca3083388583029c03e807b14ce0b0441287e51d5207ba160c0a7277e07ba0bec0a701ce077403e807f16c61f7c91593bf06d60e4c0be41fd800625ea0bec17d03df000c4ce417d96c61f9c44581458ba24f4a073c589002601f40be88f3000607bc4ba40a783ba1bec00980a7028a23cc0fe85b3035a129c4ed80e714261c7429192ef0992043437c8629144907f60a280131411051603e807f014e05145b187df24563f6c3a7817f035a27c4314941f03f905fe4ef80c9148105160a281ad0192245a0a2c0a711da0b24410883507364682053c1dd0df6004c03e807b014e23cc50f877d0b5e3bdc0a289db12ea4efc41287e51d52160450640a783ba029c1c481ad00da28f2053c1dd00fa01ec05388ed00ae1df42d7857b028a27944b781a9023a05fc3f18861126a16044f040a78736029c16083e512250b062c281dc814f01f403f8fdb104e2314ace880703ba0b043be85af0af605144c0870f24d6029c4bb42cb83ce4642164c01300fa01fc4768fdb11e506360ee801313b6282450f93bf031a25d215ec35d100d09d61cf807d01023ca48cf95fa844304941724213a02e3fcc32b900a834f195c76f40e380f2032c03e807f11d23fd432c80e3065e2cc20bac00312e905be03e807f245605bc50c8a9d1fb627a20b7d22b230601f4040807f1e5216547818a028283126c4b4401382821614009416580fa01ec46d8acb1295004e4af8141071a0b1c5308165104a004c4fe83751491004e1c681410f0201f403d807f06c64efc1b5836d132e0e4c16b8701139e069c1a690fd002605d41fd922704ea3b5a0b2c92102821e0403e808100f61f9443a8ea91002265c30a8a98828305bc0a0821302ca06ac4904165828205bc1098a990006265c0c08a61000605bc0a082131532265c03d86ff04422b3c49082df04d6273c0b289fc844301f40408f2910e2220c74f42138006088415e82c90596160c2be8212859721dc41393bf0102160c2be89e114a205a41ca89b08593160c4bd42bd9e12060408f88e0844308842be8a6a84a33dac9df4221930e01f411089e9277e20943f28205121508864c3816913721e44485421380fa0204400910914a105be0a08aab151a15f4538851300fa0204001859501e621dc41393bf00ae05a40b789bf0e3253d42de949882df2abc0b48003137e03cc0b78a710aee0ce40c0c1251e1105be03e85cf293105060b781dd0282000c0b48213044215f40c0892711c2240ca8888e6830301f403d81ab023e06043f18861238a260416f89b4844301f403d80f3137e4eec489421382820e143bf82130f3a0ce2109c141000605a41c2877f0f3a01ec4bd89b105be23f20a0c003028224dc2a489de8283050410980f30afa0b22109c07d00f64efc41287e51d52084a0a0c221028203cc5578339137e2d549df85770746208c1658a708283088417382d3028215dc1288a4d14720af44d642518b6250f428e8577094e09447ad4141946a15240a0895685cf25ec2bb82c88443088419c85b1287a254a110c07d05ce15dc4bd93bf104a088410942e780f201c2164c99d1302039c47041dd9576257c3ff8a4882df01f403d800303ba05bc4cb82c913fa4efc41287e512423aa453086ff0b62452c4af42c98ef6000c1c28203150624844cb807d00f61e745658a6082df000c0b7892d0a9225da110c7e50409087e03d82de82df05bc109c8db0a9223e20b7c07d02de16c4a1e8941126e07bea2f820482df01f403d81ef030e05bc3f141ef825225142a48a3482df21848ba8079231e0bd43708533136205bc4a241dd800601e403e807b155603cc489895302de4eec4df417d943228c40048a1e82e709b418a910b0d45054e42c910902c2125c129414796c62382088c2c901e503de10f8110804f0a2c1814021943a15d480180f703de10043958527028e2b44013821302e605f420084f309d600843514107941e3cca07bc72b0a4e051c568802709d6054a013c147004e07bc200872b0a4e2b4407b82e701960884194834a81ef041c2bc81c1143a15d480184810912009c07b893108cd03de0838579038228742ba900309021cac0a3848903de10042938ad105ce00b40ee80f70006278c18d84a7271205cc1df95e883bb15d450e9003096e054e50e85270e56006c0a981dd00060c6e08385790aea07042408487028e12240f7831b015609da0a9c1070902121c2ba8147091228740f7802d0e02278c18d80ab1b8e37940a98dea86532404464832b02e61684351431b8a8a11bc2bc857d0382023c5078f391e7a3cec7158f2b081a00ec27141078e56149c0a38ad10aea121c24084890636009c08385e706a6046412e41078e5607bc200810702e50c6e0f7801308021cac199835306360ca40b9431b85ce009c39585e70b420cdc18d80ca866700bc00d8027005a1bf41994337805a400c4f1809b26c50cce31d87d6863708844fd4317a5ae37643a642ab8a8a2c8c2e382aa86131e445038338818b031457d812515bd0c1e6c88cdf0736345217ecd8f0ac2368214ec72507120efca68946d053a1dba164d14f00ad0b0600180f2855716fc5a742a9823a) (q (ReplayFast.packedGroup 6 0x3c02052c061003e004c38388070e0a017c81a8a0280c301f403f93bf104a21d4052919103ce03ac00987050db2018400f807d01022b04548920d0b7a165a075c0130e0e03ba052d3bf104a21d4009870b0db2018403e80810b2a26e2030c013005606040308175005601e407585230e4e05f4054888d0d12189c10088d70c5611a4116808100f612b40528efa82fb05f400940eb802600ac075911714ed03ae00f8061111a01e4100868901520e1403e807b283e03ac1fb878702da0e040528ee30b3a12ac34d81191dca1b2c76c4181a592201a030c00300c22634198892c80c3004c0ba802b00c205f688989c280c305d4009802b02fa0cc4499870b0056007c00987330d060184403417d802605f4403950f0d061cca0bec013236e01f403f8ac114060b2c4464175802600ac0e4406790421f8403e807b277e019a0b7c9c3290a26320a2d3c3131902be438882100fa02040288145277e02ba0b2c7cb02e10516438882113c24efc02840ef911a201a057c80113d1014603e8081015d00ae4548821003e00ac02880ef0006051412a8025904201f403f802512d22e2c4b74145800626349df825513e103be4548051104203bc4e18ac102ca05144f841238eae4f9c091416580fa01fc1b74145922e22a4438880f0fc2004c03e808100f6000c4c68ea9290a29640f382c702e22a8c0d68f291521048e35490ff100d03be028800301de1ffc4bb40ef80a222a4012880f00f21ffc029810f03ce538c266402590424efc40780251341039e4ef803f13c1019e75488ec80a3255c4998397115221c4407807d0102079c028894f1002251449f80670ef61e044b28f2912a5019e2dc8fad290a24b2028c8a7223224fc31486fd0026104c2d980ef0d520acc85080670ef60144a918964815f25ec40089868057007c45480831042000c4c693bf00be27c200fc93d0056004c05788a72232039c518801f08520e4c09193e70579007e05788a91042007a073c0af115220840158003083e05ba057c013039200ae0ba893d05de269c0098079144a02bc411816f046a282200fc00302dd004e009802b003e24f2015c01f0056029e001892c805700ac00f81dd002601ec17780a712a606bc0e0811d05be24cc1ab807d00f63b9c7f2827f1e65029e00f81dd0b0215ec0b289448057236c00fc1dd0102029c01580030eee05f40a2857701ce242c48988e112064424439887722ea209c9df88ed07120a743e588e7290a079c00f40e7805607740a2857702fa1ddc00180a7002606040738a8d14322d8c3ef922b277e27a41c487cb1475039e009817d03ba05142bb807d00f6039c50f8a130b7e144c0d592d081cf00ac0be81dd028a15dc03e808100f606140738a70830b01f40408b63035e1f7c3f29183107219442c9418180fa020403d898712ea03cc4c081af0a2621ba0a2c17d0006029c009807d010201ec0a2898712ea238407981fd0a1e06bc437414582fa077401587770e32000c053801300fe05140e081330302295419c8a0d035e04741358f2f04da27820c0d45d151a09cc50c4145814e0514485417d83ba16040ee807d010205f43f187df22ea460c915818110021654289857b14a106060ee802b0006029c485898714aa4efc09489e9231e0e244dc8357105d05f600180a700fa01ec0c0817d1216261c7548a548303004c03e807b11e625d47548a0c82fb01f403d817d000623840a2c18111f900ae053801300fa020403d802b153a249c5188145030e299a0a2c1dd0056249c0098a31014e2a7403e808100f615dc54480e78a260612015c0e7014e077403e8081028a00ac546818d067208143ef9183148a15dc538420581ce00ac0a28013143e01f403d817c831b2a340098a1f00fa020403d81868057077467c80a715220514073802a830f143c0c2c1a910dd05be4ba93bf13b500ae0ee801300fa02040b78a090b5a0e24015818d1426209443a8a4482df01f403d816f10ee1f9c0bec1a9030905be03e8081100229140b7802b14ed05be0ee877d0df61d342d685b5146905160738913014e242c0b78875028905be03e80811002291447e8575120505160ee882505920e242d688f881cf029c009807d0102039c479892712163ca413a887711ce20ec41382c905c6555c71240e78026029c0ee807d010201ec0738a9d146206bc437850f0a26299c2bb8a8881cf029c001807d0102004c0738b630fbe460c794816f014e01e451d82f71521039e053801300fa02044ba8a191e5221dc3f38204814f029c07381ef01ce07740098003001223844ba814501e5039e07381dd002601f403d817d04a2087c3bb818713b60e243ce8a0d1d5204a46ae418782fa061c0ee821f028b2d8c0d787e70fca222c41c83d5072605120c3c21f04a205f403e807b0582204c3f282e7030d0b06173918e843f09440be80a7043e0b04557425181ce029c1288a03035a2932160c0e7014e280c1c4806d03b9094607381dd0df600243bb82c100ae26fc1c482511ded0b060ee87770e3205f407386fb00260b042d88ef713b62d8c3f080fa858307743bb871901ce004c16089db04e62782160c1dd0eee1bec1c48ef70b6609444d6417d81ce029c0ee892711da1ddc1c4879d02f90946a69859b28d905f600988f3014e249c004891303ba1ddc38c827311f9039e05380e702fa) (ReplayFast.packedGroup 6 0x1ec3bb82731acd01ee0018c3e80f31c642c28777251a15f40a793b3000601e46198c2701e62fac0a181b5026607040cb8f0c80f31ddc00186950b0a4a342be81c300c2019e261829927b501866458b330612357a029cbd10662368a028c125279900ce03a80dc805700ac0198585226900ce3bf8a7c80574cf4547877f071a0b1444e8d210436096a012d25316f5007e1248cb0802736e40048dac801f04cc0e0808f020d000600980011152072400088a90026444c00789c305b624ca007c013001e007c4d0800111521c2c399868114061a0c4f888070152109200fc00111522064009801f004a1c2cb12873304161a0401581ef13921a0c403402b80fe004c00f802500fa46440f3800111521c2c39986811e3e0aec40c962504160f3c3978300804b000445480130e6e000c4b4807f00fa46440f3812d1385003e00088a90026003c92f807d00fe007c009870524d6000441a86cb24dd003e00088a90026007c4d0925f117e50a441a86cb2b11000600180530002004c00781e700c20094015841f037e096453387090aea2a22015c00f03ce014c012801302e2007c1e7839901a50096410801f00fa0094015814112dd00ae01280011042004c9df91131341009600781e700c20004410801304b21c2401293bf13c215d44f2402592f615d44c0400f8002004c007802b006626b440780250066014401580530002004c38594850e661a044c68629019257ac16e405192f652144d8402b805600cc029880f003e0f3c03c823502dd00ce0298001101e004c20f81bf04b2443c4ce402b8002004c007c00f1042203c00f807d00650096029802b014a0092015c02b010201f443888010a5e014c40780af00a2107ca4289b8804b019c01280670002203c009816f001f003c12c406780560184029880f00f2107c087816e80571f8404680a700fa01ec0be402580c214bc029806700560092053c053014b1ffc0ba408d810201f443888010a5e0004407801300a22a74a4281bf13710186040807d10e2200429780530002007c1e7801300c203ac0ba808d015e2a740df80d2811b01842978053073205d405740618002004c096873680a7255c1cb81e7000600044078013125a5214179826f126500ce019849b277e0292019c96f290a2682007c821101e01f403f86db06da0bcc4b740018006003c000892c801f003c00080ef114e44643f0801f000600cc0a380f280670e24136801f002615cc09f8981133a1c240918393073e10a44b4400f8006003c00080ef0dfe208400f807900fa01fc4b78fdb09360db44ce8969059e1c940308629072e379c37c81f50bfd003e053800190424efc0008937001e000417780ef104200cc0f3814508824d0a019c821277e0bbc297880f05f2044c0738144801f000441093bf13bd00060778871101e014c019800103ce0be417981130dc2045403e8081001d000600080ea8067014c077843b12ad0006077843501de203c00081e705f2044c3dc82f30dc201e42dc8543022a1484511808c800303bc2dc880f0002110c9a191bf0066129c046c87102fd00ce2dc880f088646fc4388d9b009e04540bf400f8b2a253a000c0ef0b72000428f84a50c6a10bc2108475097d000603c880f01de02c42dc805302da031c1388001086a0052000c0790162031c13880330bfe0b4403e8081020203fc36e80e3248a47f404f923f206202fc0008fe904c60232000c0ff02021bfc007800100fa1a6c34e83970206270c395872903c238d44038187042606140c090151efa403472f854d09c5061e00f807d066a0cf47f28ffd07a23fe20c2c07d1ee6395c0aa8fe08303195c72d8fe702aa3de2071c07904e200cc08086ff003e0f3c009872f00fa01ec2ce8edb0d361a741458ee510f2040ca5d8807066a38d40d38ed4818f0b4436f8079030a031c07188e9020200cc1cb818c818f01e403e808100fe3fdc3528101018d038e03c84a1096e4d0c4e181810066040404f8383017a038a0c2c2d10dbe16e403c9283030a061c25b8015031b06044e14187810201fc83482f11e9d061603d807f1dde0bc40024181802602ac03c802d05d218dc11383c10416201c354835882db014c077880f05ea044c941895681631bdc16782f502261ee41f1878680a7007c07788b31076203c03c826d00a60c141c581ad0b72007c136808100fe079c17c82f302260b3c7b48e2507260f541e982bb13ee2fe4a0c8543096e05447d34053901e03bc00980530712229c88c807903021e740b881e7295a0bcc1678f691c4a05b41c980b10a621d6c3548a7b15810606009818103ce05c20c0c80f01de014c43882f30dc205fe03e80810b2a2a42029c05303ce0be41798113059e00fc095c0c9099903be077812b146a1ffc52c412b81de21c43f0807d010201ec400812b02fe05d400180511d52242a0bfc07d0fc201ec001817d92ee3aa447c4175835a000c033898c8257020403e8871100203bc41087ff000625dc51d93bf02fd03be4a280a700fa1f8403d8ea911b503ae0b8801280c3000c0a2402b90e2208400f807900fa01fc4c680510dfa18a410381f5039e237c4b78fdb133a0db4392812a803f004c01587350026007c38587050e0e201c03080a5000640d44ce40a5800625a2030c0130e0e201c38287090e16007c03080a5136a27544d083b50d66))) (q (ReplayFast.packedGroup 6 0x91c08dc00d0236123412d411b8462003470186d11c1902de01e803b1be90036006824d0255003600687470dfa1d0437d86ff0e0202dc0958233047e092c0c3813325ae37446e98dcf1b7a00ec06b815500e6046c3d083d90b0e47dc6ed939505420c4c4b681eb1bbe11d431041878e8e1d243a086ff0e0237c46e381570266069205bc84b025502163a387490e821c046e38df102ae05540d280b71bd5003600682330255003600686e7010904ae3a386fd0e921d0437f870102660c5a08dc6fd0dfe1c0496b8dcc801b0034127824d048615146f98dc100761234243847b1c12382c08d8e06801b1bf437d8193087e151437381b7001a38340c3824b1b8e00ecaeb812b2252028427884ed1c36384c22e8e1882571b9c00681871c1a092c6e382331bfa15e437d8e1f0d3e0a8c0958313032e069c33f80cf1b95003637d857903261bfc380800f0dfa1bec0df82bf036e064c00b818d0e8e1b9c119893108c629e400680a109da09e42628d54837f1bf437d819317b106de2bc86fb0dfe064c37e86e50e821c040bf8c4f1b5a09cc69441979c360c4c0cb41a7838e44840dc41979c1a061c12593551b8e47dc01d87a12115064e37f8108831b1b9c95841879bee08fc7064185ab3a0984462417f830e06140bf4187821216146ba417f82fe04242be8d7482ff000c6158d6102fe2cda0c2c1091aea06063bb928c82ff0c24647417ba2e63202057c1c9015e22a2018c1af25be00c47c94165800600960128b6682570a2c706411980062db2004c00901a504260bd8973023204241074119800604240b881e702320724454880f15a60be208cc10902fe05c2084c33102f502363ff812a810f021c046810900060cc460f4109810e000c5b3808d810e042438c8003189e1c6400187ff16e5021e043808d02f60462043c16502321c943818181010e05c40f3924915d906060b28baa82ff079c012416582321c941cb81e703f6009208cc119072e1c640b2811903f62eba0b2c08d02331c643928cb10232281c0b2417d90ce205c1688c5f02860c9432a855482cb1c643918d8e82331c6408c8165177104660b28ba502321bb4144800302ca1c9406d8b6922e62df20b2c33102331c646ba87250016000c6158c8f02461c0c39a81d31152208408c8cd7010e2eda08cc7db166d0426046817a810f1bb43788e250ece3a12040ca371261016e1bc80f28017016c198808700b6002c040839681d753a4835408d8dda5462043c05b001602340ff405b80b628540758019039222a44078087000604242ba84350b7257dc025410996e22e4c569914e81d7016c0e488a9010e000c057c17103ce203c60f924f199d016e02d857f02f5016e005877b015e1acc317907300b502be0058003010e1d3c052877b15e205ec37f80af061e1cd42dc88a72292219c5b88b9317a658145819539168102be2ba817a810f09541c2877b015e2eaa042c68f2a4100de001830e8017002c084877b000600dc1c6879d25ad00de001800b0226042496b8ca71755002e00580370212290a01bc00b010a021c330400b806e17a42de80eb02120024001800b167e1cd445488b1101e221c088945523ae2bba01bc0eb006e05c40f38109241a000c60f9253190103ae0bf838502121dec08c80eb175504660c0817f076a25841c2835104060424004877b00061ae408c931b030a1d940be851902c90616084817f0b3e3d6c5d54181800604241da838503021acc8c5896106a20c2c1688203167e1cbc14992ac83030ed41c281090ef6000c3b780eb0e4205c48c589f5061505fe1da8961014d05f659f87311152203c0cf85bd22ca03cc19c9565195104261cb89d900121cbc2c38269040617a4291862902fa1c8c37e80030c7a1be40848ad082fb1c8c37e80030c72076c721417595ca047c60b416f9d463f3c0aa905682db0aac59183471689051ea388208828b07940794141929a08d209fc1ab02c611ca093cbc306623632091cd0d0c521a4c198891d1749045e38b8143128d04562db936a821f000c61840018002115a083c0010a9d041600083f48203000445e40ef8d0e28aa075ce8f2319039e915918302c609046f640e3a1fe005a06ec3cb0be9034e3a780a4819306ac0d48d188183036c8b940a5814a0cc403c40b18e6622a4407924f162251ec669407980a6029403c807b0162014c0608ce50afe15e46b38d7f022e2d22060c7790712351c3e585791ace35fc9f78b48816302c403d8d1b018235fc063c575017d030688b88b11166221c41d8d97169206bc9fb40bf9ace51ec5a440b180f60954058833119ca28546cb877b017e06dc0f38ca327e2022c16f8b48817f1a04341806b1b3d02c612a807b058e0cc414889b71acd02be3e5817a814f0ed405d819280f3014c03c8127014b014c0528079179d0296029807b179602943418a2f179a10dc39086b305fd02961cb81e7014a1ccc454880f05f2047456c40a58e161c243838b81177a0a9c5e6408d876a1a4c37e877b13b218a4967891d0b7618240dd80c10ee502060f886930c5224e4166891d020901f65c08c4315b101ee0018c3f127210dc60d40798b061ddc38c8003276615f4946807915ea302c6898d0918de5284168930710ba16f440b878527a501e62c2807900f61ddc946857d00fa0ce46be807f940e328203ec71900f2) (q (ReplayFast.packedGroup 6 0x2345a4404d80760b8c0268b9b011a346a026c04d1b2e01345e482e30119013602680d300a60b8c03e808d035e2f3c4a88059072618040788bcc80b31c7c171805906ae1d1413d834480fb2f2c0068d2f071206bc02982e3007610a47b4826d07260ef477a86010f6a006c01789a51b3d016653a8bca809b034c0268bcb039201345a488b305c600ec68d83d71b2d0136171808d00062db40298bc915b251ec07e8bb3097a2ef201dc059007601f45e4403f801a1f7201dc03b009a00fc3c083b10335013601f80030112045460d8085009a00fc08a817103ce002c0298705007602ac16380b0811300fc0018c3f058e022201fc0590076021402681c91152203c00180f3168e351404880570222584c0898339007e365a048c05f0075022604280bf0099016601d805f010a0134044803b0156002c02980b72b3e079c0b8942302260244050928300b102de0488085009a002c02980fd19b90286042804d014200ea048c09101110286050947b01062d22050c0831acd0246042804d018e15d4042804d0016014c382803b0156036c05840898076000c0418c3e810b152c01d407f80a2220a03ec019007501e608e8125166501366d08083007700ec0268da1009a00ec5e7803b009a01963ff8d4a80c3044c094803f1ad50136030804d00ca07ec0b8406580c21ffc026406180fa0462026c04d1795016607e8d7e809b000c61f8b49009a51ec6b3404d8016014c2ba82c71afe03f46cb403b8006160c2c2857d014a070c01d806100b201940268b4680cb1434299885f1106217488c85c728962a1202cc5830b0a15f401d80610006070c64a8d7d167a0b4416f81ab00a24a9455287cd1026010c0af8863112e14cc3d88511084d00ee052800300762baa026cd0b00fd00ee2c185850afa309c0798d0b186500c60b881e70392229c88c88a910e2203c0188bdb17a6351c09d86e10a26285a018c389085209b416e83bd005e3bd2014c00300522c946218c0e805304242ba8313005200c401d872f0212013421a8059268e044c2bf849305160d24364405980620424014870b00761ccc4588887000601645778c37086a0dcc0d480792aaa15fc079404d862600a401d872f00ca042201dc0030c8e1cbc1a08c43174500c60b881e7000600a40189173183d00c60f386470e5e04aa014c059009a2f6c044831300b2013401880850052000c1d4803a811301646ab804d80b20214084857505da125c08480030afe01345778b511682445c92988a903ce21c40b89109094e0292026c0030e1601343248c36809b000c0268c4301e501360d7804c810b000c6268c4316ad00c602c870b0e6622a4410803122e64d1c0f38171010a2d5c6db817719de0e645eb408586261cbc084868f00cb15fc0134031862601640018c5115de3134032803101e5019607a8b7080b31c2c1cf80590e662074459883b28a1016602c95891d4e20da02cc6cb0f4d011e38286830da21b0c7198a7b181e31cc66188bf05a22084190889506cd00ee5bb8c511a5632cc67986830da23c7c1e98895106e206ca8b400d8076123c006404183ae0ce201dc03b001b00340c3818d1bc100363698187001a06346eb403b807600a408d800d0e92019402384e7056e0102023c11b007611d403286810dca1b9c33a800d0df61bf402387410eda085437f87010d42101451f80590266378a023c47500ca00ec340811b001a182c023825d0d021b943738675010a0cb44fc40858dca1b9c37587490e821dbc04286a10d3e077c9c4837c810b00343738749051e19fc34f404780ca0adc023406580761a0408d8084808f13940068749007600a408d80418dfa032c3cc80e901c100ee08d800d007611d4240848d008e38446e38e051c260ebc3d08847008215149cf85c10c8e136c26e8e1d0122387a020c48d1b8e046c2408047001a38141d787a1108e00ec37d86ff0082182c2c3404188ea123470984811c22101c3a387490e821bec37f8e1d09b61154229854d1bd6586c0d280410572042446e84ff0b0d010632386e50dd61d040aa876d056a0cec1408405271500ee01d848d1b8d00ee01d8647001a1b9c372804108ea1204246867b1c26526c7088e05056e101c06c81b90f421ea4423880b08aa391426d8e191c3a02242e681931be1010608d848d1bed00ee08d8041091a371c6fb803b1c1e186c05b8df080831d0437280650ee2046c0208a21014212340068dc71c0a37dc7078e1d1c3e036401d8297033a137c08340418dce1d0437280650ee213ec3dd867f023600342468dc71c0a37dc6e582d900810216006825680cb1b9c95885bd023600340428047091a38446e38e051bee383c06c8297032e184403987a10f4648b4423883d0f5e01046e5867f1c3211d4709806509b239144528199032a1c4cab44197801a12347028dc70236036404280471be201cc3d4880b0327003470283ef1c1d02de00691331c09011e05b8dc3008e36fa042c483023600346e38e051bee036401d80850b9a1844510807309761e8c3e38dca82ab29e4558412ba4a60d0208dc12b0d02046c37386e508ea54cc08d86fb025608b4380847502aa1bfc0c941558d021bf437d81550525064e0c980170266377c3298dd282571d1c3a487410256061c0d2818d8dfa1bfc38092d6830f1bfc380813282ab1b9c37295328257) (ReplayFast.packedGroup 6 0xc4c04f8aa1019a019400e9379286a044c07c82ad173e4b7c1ed829716e22f4c8df914f020a11fa00ec0ab0bfe08749b3839325be2e7a00dc575086a16e425f84a5094257dc0348043007a11ac4ec80050b06000c297801d003600d403a8099009e15fc04e84950a86012c55086f303822264022823b1cca40ac81d903904ca0eba022c6f30dde2a842dc84bf0942125c8b595f7008a1a8402a83c301be02e43a2828c80ab003428581c9115221c405587830e9a0e44480936702720ab401d8b710b1e04740b6404580ca02d462e936680871bdc3e1804f26f100f600680030aea16e421a95f70d1e01c43948225097e52f42bf81c10c5e01a400280ab0df2262c290803d01a201d404c809d044500f621a85b90aea091489e806504ed001600184350afe0dcc006858300aa005c0028043000615d42dc84352bee01c44ec8313011e0704022803d08b61c9402d8069097e013c2508ed10d2e2f643ba809b0785016e02285830aea0c4c021800500aa005c00185b9086a57dc038808f038200f422d850309f60f0c39285b9086a57dc05a8774808b15d42dc84352a0a53ecafb80c32ab100f6001803d08fa124c11c905720c6194c812403d886a414c2dc85750a5e39bc01e805b04fe013c7f5915300da05bc7c78407008a20fc42287c1107a1eac974908b08a2418424c84b520b5016e829803d098e3bb471a891104ca415a02ac00d00060014051844f0aea16e421a95f700e2160c18986470c5e1ca40ae822510f2192c2bf85f108b60154027808f038239bc812901d1dda033c10c40058076000c2ba85b9086a57dc03885830afe150c0e0808f0a16001423d847500da0c7c25f85f108b6125c79f847f00b500162c1804300ce16e421a85430a421bcc00185752bee01c42bf808f038201bc0028e691e72052c141406f8d1e5052033c5b9086a150c37b95f7091e091411c803300d2024c91f40058b06005c2dc84350a86148428580030aea57dc038857f011e070401d89d90a5e001402d8067032216fc3899555092e221425f886b091a0a4c36b8552800b3cdc0a584071c5600f4022883f108a20f43d5891100e6422c00280ad01ee126425a8f3a80cf30e408e8b428087000c2ba85b9086a57dc03880430afe150c0e086ef0a420f74019814b2665010e006803b0b06000c2ba85b9086a57dc038844f0a5e044c2bf853b011e070481c8043011609fc027812f134a03e407f806d2076019c0378077091e12fc0af827d092e1f343f0880f10e20624a61811080db10d42dc857508ea326a033ce65007a3e141898045107e21143e087ab0a2a422c84e8663207d010e21a90390a5e01a4773848f08ea010c732903b03aa0112032d61b029614842a1406197762b5c19f8b8e80b316cc01d4053a36e37fa016c71f0e7d009601d802500a600b425586b91ec500b64a683f7001a0164835843b00a6042400b80870e8618a41ad894d005a14ac47285d7021a33dc9cd85a7050a1d841a74053a0d610b43a2862906b639ac02986a103b2018443690a700ca0abc20140658c521a840328e6a80c339ac31480530d420ac4030806586624282030d06b085a39ac31480530d421a7c255894d06b61e1c006874303b2051c47282b10aba032a029c7430c520d6c4a680532966237c8d7832280a741ac21687450c520d6ca5993df10da35c4aeb8052804b00ec077862900b2000c9ef891d1cd6079c0128bae80b300344a6862906b652cc46f877f26821d14036906b07ee15f421680590262053c030871b0396040c36440618c520d6c3a2806d268252cc4a688df07ee15f4835842d00b204c467c8d712bae33dc20140598efe1d143a1886d28e252a406e4053856e100a026c12500cd00ae34a802a808f1aa435580e28077011c2bf804d00f600eca4e8d34807701ec03c804d008e17e410b803b00a62d2201dc07b00f200ec023804d014a06a4a4e80bf115a322c21b81c902d622a4045944e807700ec68d803b1642000c605811d009a011c2fc821700a719f41cb404d808e16146d08065179d011e052804700760134660800318160b4c59080531a3a1c14b0140538076011c68d8cf91735011e052804700062bac0268bfd00a630fc0d7839b0c0231040548b6c808f014c02680471622029402c8b4d00c22bfc03e82e50aee01e203ec915167901860268053008e01645a680a50e9e04c45a44059809a014c0238b11014a0e6c88e89af0d8e4dca023c0a5035e01640238ce728f603f4669857519b9011e169839b0686238c40881e7008e04b43f48bcf00c2352a023c03b000636840e4804724bd01661f88b9119f23392029cd9717921ffc6a2404d8076000c02c8085009a01f468c80f300a61ddc06492a5101e20d45e483d507260a52029c07d009a000c079805900763464456805280fb0164026808500fa029401d800318160e7c0d78853295e1804619883318824464317868d28521aa4a95407d814a013402c8085007601f4348808905b62e6a044c2d1035e0e7c14c881080fb013402c803b115a346a026c04d00f9021602c804d0076000c0428c0b1a3a31bca3d8029024628b40604085814a01f40428bcf05b63682042c03b0052021416d8bc8810b0e7c0d781b080fb2e0416d8ca280b3013401d8aff00b22d3401482db15b101665a48cf915b101360268ad905c6)))) (q (q (ReplayFast.packedGroup 6 0xdc0b881fb001600a4018800d005d00c669789c4801b00f413683890016042401b817103f615d401487430b6200c4a6880bb05f6003459f8ca916060c2c1c981bc806300e431a800b006e05c40fd803d021215d40148003006200d201cc03b001600dc0b881fb007a09b41c481090aea00a40fc81e70006210c16e83930c5e0c2c60f8d4d02f600e4a01841f1b2100be01e826d0712002c08480370e5e05c40fd802903f207b4001802716021e0c01794d10176210c0068b03061601ca01ec57f021100ce28e803a801f2764084400b821200cc005800e806f00140844033810600cc0058109072e079c00281648067002c0078108801704240058005066200da005c1090aea002c001829f00e1008e1988b74804316dc02d401f8cca00ea009c5a50075003e0028baa801b00a46394007802601d40108079000e00346dc803b16b2004c6d6822f0aea35d2003cbd90006313c6c780071a52003402f8cb105a201e468b800f058e2d6493f8d74801f00ec136800d1b721c3c6d6800f0d521a8c24b8e850c4607da007c513150a423c45f816110e207cc129400780ea2f6400382a9001e09b45ac800d008e00ec1e78db91b5a2c740118179163632c40b08a7e800f00346dc80470076001c6aa400f99e20034023803b079e36e40078b590046336a007ccf1001a011c1e780771b7100360198013001e363c0068079003e2f62019c013000600f2007c003189e004c010800f00f200ea007c0131b5a003c0018c4f16b204740068d290352012c23982e3077e058497e8bd88027000c0098c4e801f000c627800f002600ca007c00d0516000c02783931de215d4007404f8006313c5ac8cb1254a203c41a800d198e34a2006cbd9001a2af4053400d809e00346aa404f8006313c678838d0ef600ec5ac8d550f9635d404381a2808f01e41e7814d19e22d641f28074807b0084627401396b2011c2da8013007600f46788bd900b634a41c48d5500aa01ba01ec03b0b6a04748a781632c1a20340d491831a5215cc6c78bd9232a00f468b4013808e17e45ac811d05de2af4009807919e2453c406880f12c620d465887f90ae60eca023c5f916b2047402380130b5e01e4678914f101e20d43fc8d29009e2f6203ccbd9035a3552023c03b008e33c45ec8d5507120dd42db80551a5201be0038db8808f35d45ac811d1495008667882d31b5a35545ac826b0356047401d82f50b66129c40987e510c6060c0b092ef000a0b82003c3cf0b1201dc67883890b6e2af41368047060a01bc00382bb050e27dc0f381f9013623541f9884304fa32c41de890102c21414250908f097e00846c7406f87260e7c2148cb0800f09b455e83d31c6620d436d87110e1e519c40782f31962363c037800703ce10a406a87f480ef1d3c1b1803b16b20bf4694839b0ae635d40b18075025238a203ac003189d007e5ac8003189e15d46ba81290076012c20f801e80e70e4c1d6406f800e10a44fb809b120101b62db804e80d734541988b98801b00344264069801a4522033c00d1315019600683ea80b700342ab4055801a099a029c00d1ded013e00692b2809300349674045801a448a01ec00d2295009e006874c803b2ce4586812515c100162c18004802b1c5c3c940058742000c0028015004e15d400e800b008a00a461a8bee803b00142ba857f002a2cfc00e8003007610d42dc87550e6a22a44078871007900560018053283e005c2ba80050092007401d80270afe013c00a8b53195636249528513003705f4406401580a615d400e803b004e15fc02780050b7200542df8055092e21f427b848d003617f45a581e7276a220a02ac395032206ac58240538aea00142bf8032809f03cc5798c03027e30e2025cb590046313cb068cf0808b00a459f8c61268a2fba013c57f000615d400283a1004e00ca021c6d52169009e0138005086a00742ba8939153e00ec2dc875500a622a44078871000600f6193916709ee12fc24b858f220e1b8461b9603168100e688b918102a500d66598ca901fa3262013c00d003a00ec00285b90aea15fc01a800b004e3bdc3ff80bb02e600a41858497195208f464c40278afe00d401c8069000a10d40058475091a41ac0139051007900e600680390e8a16e421a80050afe00d4afb800b000615d491f8349089e0a2c0e093330a76013c13f8787061a0e041be869d0ebe1be201cc0050afe00d40058003003a10d42ba834905160704021923f2666028c8f09031017a541401c82291272042a021c0050016007421a8069091a41ac013806b007b00a41854035800610d40028575127200ce6278cb11b5a363c3c88b58803b10d40018372803710d42468644802b30e45a1826b19c1001600281c91162221c454880f015616e421a95f7000615d400d84f70a0613ec280837300e2007401d81cd029200d400184350b7204440a2811303ce0054019809d133d00d67dd8aa90c09007600184350aea16e4afb8071000a006c28084f713b20724458888717a6256c5cf401b803610d42dc95f700d212fc2528043007a45ac01d84a1092e022c00281c91152203c3f080ab000615d42bf8071003a073404d8149002a044c088823d024e2aa43838189161e4d14574401d8006006c21a85b90aea57dc038857f097e01a48b5803b092e276400281c9116620ec454880f0156) (q (ReplayFast.packedGroup 6 0x3d7409c803b207e393c800818b00421a542c2848908fa4d04873804121a6435c0da81b3024601ac0928c151f6603b415280008077001c2c28029800a0702013c027005200e401d800506721d3c09181af10a63ffc2f28c7b191e05045be403b800e00140918039067200a401d80030e321ddc01e8be7018a03ec40782f901b601ba01ec005000600f401c8123067206bc01480270a8a07040a7813302863c3456981750ffe01ba01ec0390612009a01dc029192600e419c80270f22043a01cc585000d00a60038585000a048c19c81af005200de002800706ae000c09981c11e6606045194029800a001c0918339035e0d5c0018027041a00a4002813303822ce47994029800e001419c8123035e0d5c0018029026607045698f32805300140918339035e009c003838906ae1c7c2a280290951009e00280070246009c00b8d6114a632243488a750a120d5c07893410672049c6b281af0d561c34017c4910049009e00280070246005c0018c25115a4a946b2880f0e32009a015c57b000d009e3bb858501f60ce200dc357000d0016003835f000e000c002802f0afa4ecc376802b004e546400d400d8d56003201ac70d0e1e049a015c02b000d00ce34a800680631a44003402f8a96001a014c3931ffd009e5e98b71170a2b6c3c88bc08043160c003401b96f62d9c5d48ba70f222b5200cc1290036347c0c2801900ae22fc46282e3101e20ec17c838f17a5006e003816900ae292c6a68bd300b250f200cd3e70726567402b842917a5005e2be8006801b1c3c80491c480131434387878e800f001c00487ff0019004e14f801304da2c1c1758985062a13b41c4837f01463a94894803b1401004e1368b0705d60e241bf8315012e3a940568786801f016401d84be801b02444b980988017007c01d85bd098100260498331013100160018585009e006c00c85b70f02009c1c2800f001a1614004808f007a002c4068817006200140098021002e0274a44928500722a5c0484021a232008401440138062023c2db8781004e0e1401e881310c620349158573002620a403040138076004a010c135102e002ca4492850072008401d8032805301546468084800b00240068019003616dc3c0802711ea071444f884f000a021a010c51302f9006e006802e801f161403b800d8b0a1e041c6800d008a01e2006c0030b0a013c00d808f0f0200348a7918f05f2079c007803f01ca01ea007c06d00950036001804f071a023c3c0880d102648ac3f2806900da029c049800d05b6012a006c45f279e474a004c5850006013c2c2800f001200341a985bd011e1e0403d8079231e20348c182c700d201f4053850f22822e842c8849706ee012a007c585013200262c2800d06a600240368030801316dc3c08069001216142de80030042178c007808b0052020c38b81432ad2058c0598074801f16dc3c08049011e003c01a80370109003e00780378a26048201ac08f174215fc04640218006161400683530b7a023c0108037009d00260068353015601b400485bd0006161404780210142011c01a807501060b5c1d180a4808f028401bc03d101a017c0d08046801b006c2c28781006e16dc0068de907f2067c0dd86110042135c02d803b011e01dcb068046807b002c17a400d806e006c2c28003011e0e4c036803d0012178c33783b907761dac0a789cb0a0a0194005800d05e901960418ccd00e500f601b806d006e161400c8021079a0ae415882d501210036406881724560034942808508be003a006c00d08be00f202dc003009d00de2c280990f0229f430480688037161416280990af2161400d82c501221a2427e401b80360b14017c5850131006e2c2805b0012005c001808f0b6e00840328ef1006e0224014800f005e0c643898513229e006c006403780b616dc0328ef10042000c2c28009011e00dc0418085229e027c40680e701361104046403780b616dc032802100061614004808f0f0200dc04580750632058c03982d7016a21748e2800500e102d603a8513230648ac8ca859506da16f424b825f089900de0048513002e1c4c010808f016a00dc18c803d0036463a05ac0090a26023c8a7880d01ce001a02dc2c50b0a02d405b80990d0216dc16282c300b652ccaea84d2816f02d44ec80b50006023c314813326ca1a4c7b040b58b0a0b14048408f800615fc56980030afe023c0b392d6814b050c2e44013814a004a058cfb902a240fa057c5c7073e07a2019c033002500ee253803a815b12b401d40ab8bba00ea053c5af00750296291803a81471ab418e409b8c5203aa037c17f1aed013e04d8331000d00e6027806f074600e2005c2d305a200f2003c00b000d02860058210813f002c6c7409d80162f1200bc00b002d026e0058b728133002c5d7409380163552048c00b17b1023e0058a0e811b002c6b1408b80162662044c00b124502160058ce08107002c61c407d801634f203dc00b190901e60058b2e80ef002c56e40758016300a039c00b17e501c60058c2e80df002c648405f80162f7a02ac00b1b29013e0058d7a8097002c668404780162e5201ec00b18c900e60058cd8806f002c4ff403580163152018c00b170d00be0058b168053002c579400f80162d0a006cb050017003c01b8bab000600dc0b881fb001a02bc005803702e207ec0148c80801b) (ReplayFast.packedGroup 6 0x3202008c009000e0084023400f80120084003800f106a0144023400f8042001c02380510175002e0108009001a003c015800b000e324c05e8cac801f0084004800d001e001c649400f80160034004800f0022001c643808d246a2e2401f8c66802300240068007193d003e0288883106a02dc6d789731aa1002e004800d000e013a004c02100220034168800900fa525c211906b00950026010801100fa0024406956480130084388801100fa0b4440b8867001600ac035800902864a1400a850d14ae154c1d383a503a215543e685d30caa05640ad80d70201002e01091190e22004403e82d100a20924a449497110601ac211800b0ffa027c00f800f0b7a13dc2fe8018801724bc005809c803301cc03d87ff00b500468c7880f106a203488c8c6d004200340088019231e203c41a8813110e359401580b706710066010918f101a205c0a18fb709622cea008d18f1026218c4078835110e203488c9305002e003401c80b718da362a006c0210112023c01c8017001a004400d8019231e204c407886301f60ce49828d411b0e1ffc5df401980420b44035807d260a143400c401b800e006c041897300c1006e0108039000e006c19c8c9700a252241888835059e568c1c78b8280370084003808f011209cc02340118042003400b8039000e000c079801100ca2fa45f381b500364712008c021000600e4079800d002e0044035807d0286471443287d302b200760d580768023000c01c80f3036a004400dc86510be20ec44191b10b7a38dc04940118042000c00b80390022309429c842300621ff461b4011804203cc0da814302b21f3442f91c5004d0036010801b002200e40018041001a023c00b8027023e01dc5748915003a2b4c029805902e9006e0088003000e2f944b98bee802300840038125008e0084092807d0072000c020808f011203ec407948503ce0474595856902fd00360068007011e005c01c80030112004400d81b5004a0edc017827300621ffc61b403180062daa017c02112e605fa012c021036a001c001874f01665554441885f008e001c001808f011209cc49a8ade8037008419c80f3008209244b98ca88023008401c8007000601ac03e8513002203cc02a94a105a20066053885c80230084289807d000e000c2df801100ca528442f888323ae0212008c0210b7e01f4983927f00ed003600b800d00d6000c03c80210a2601f4a50885d10ce001c01c80832a7201ea006c0210072001c001800d067203cc020824918fd003600680170042001c00181b500225554441888510be21aca9c801916c22f9c4c887fc8033008400381b52aaa22144359539011e0224139804480230084001808f011230641398d32801b005c01c8d4d004205fc001808f011200342df806b04e630da006c02102fe001c001800d17de30dc05a8070801b00840bf8007001a01ac9838060801b0084058817e8003012400040078036000605c80390002018c0778021000604cc01480908003005c000800d000e0064008800300450046008802112e634fa008c01112e6021a008d30510be220c432883b016d001e00c800d000603cc010803105320042000c063001a00c400380190116253431489391cd600942eb8481012a173c033800121d208ac0214019801a00644b98d40803300641988bc6803300c403581b500c6001c01a81270d5600ba006c06300d200340358d871b2206d43008393014a10a45e0400d8032008403480030b7a063c01d800d1b5e012c037807f18a10036001800d2a7a1aac45f904510be028c982805c8033018c01080690006026401b85c701e60ce400c8b50806f018c6d7804b036a00da006c3390082003204cc03300d202fc86c90e90c9a43ac11b8099208102fe23d847521d21b3c00040698006049c6268dab00d236dc14d80211ae5024604c8c5680c7018c00b814e80c70244018906b0072008400184890052018a05ec051106a02ee44180b7aa3e1b4c4ad4091802e00e40108091000602ec05b806b00fa01cca888d0b00ed02de05d80030072008405b80f30672281c6c340b7812202ec01080af1ac202bc05b40bb8042024401c8003191e01846548c9905362fba048c0030066024462880330122005c6c88033012232cc0108a0700dd02e60198090816f000c1108c3680ff01fc8d840b58a1a4cb48d840b3993e32245f480b18112023c13940ad995250446c34005946603141cf8005023e01f202ec1b500f900ee8e08eea805b00ec2af806c800b001402e4007805a001a055c0050751029e08b8006814b001418340a3800a197a050c0050279027e0028cfe813b00145cf409b800a0f2a04cc0051541025e002959081274f4c0034091a682001a047c777000d02363be800681171c7c00340898e32001a043c0051a0902160028af881070014634406b800a01aa03ec005024501ee0028cfc80f300146034077800a2b8a03ac005078d01ce0028d1e80e30014607406d800a3052034c0051a4d01960028be280c30014639405f800a2d9202dc005173901560028c70809f001463c404b800a34aa024c73b000d011e647804598f61ffc5be403d807203ca01dc00510f6566a013c02715cd000600385850b06001400180011d220704099903f02ae3d72000c007007600040588f5d0b06078a000c0070afa001c00280031c76))) (q (ReplayFast.packedGroup 3 0x6d400e40018016003414f800700020afc05086f501010006005800d000e00044fb826d07120a7c0038013012e026c50080ab18b900064fb826d071226143518097140212e40008052801f008403e8c8f015e3582005c00b000600245b8400b8006005c004805f0012001c5b0800916d6002c00480af0079002e004800d00450026010800b00fa0024003804d00c1002e0048017001e00440058007192e48d402b80ad05b62e0a005c00b0022005c004800716fe0c440f38e6b1709002e04680170016002400a8019007e001c63e4019800e316c09b8afc802b00440048007011a48d400a85b70ffe014c63040158662) (q (ReplayFast.packedGroup 2 0x1048d081b51066180488c9251002e003c09380a9176100160108001001a0012004c0210012003400080070009002600b802100120004006803901e6002c5198027015e46a2005c02100fa01b40358fb302a23ffa004c0210002001c06240018012000c0068007000201d40168039004203cc09980291e6a) (ReplayFast.packedGroup 0 0x330006001c0108001001a28cc010800500120004092807d0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41642 : (runProg 6 (evenMask 217) (s41642,get4 s41642 0) p41642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h78 h79 h84 h100 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R Z7357 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),Z4418,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1657,(R Z5334 u50 50),Z1657,Z1657⟩,⟨(R (R Z2478 u46 46) u64 64),Z6470,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3758,(R Z7590 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,Z4614,Z1116,Z1116⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5458 u38 38) u50 50),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2666,Z6815,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z418 65),(R Z4086 u78 78),Z7841,(R u65 Z418 65)⟩,⟨Z1322,(R Z4959 u78 78),Z1322,Z1322⟩,⟨(R u100 Z2067 100),(R Z5603 u38 38),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7010,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4279,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1498 u125 125),(R Z5214 u22 22),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2280 108),Z5791,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3306 126),Z7189,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,Z7416,(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z4444,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1706,(R Z5371 u38 38),Z1706,Z1706⟩,⟨Z2504,Z6713,Z2504,Z2504⟩⟩,⟨⟨(R Z295 u78 78),Z3837,(R Z7646 u28 28),(R Z295 u78 78)⟩,⟨(R u7 Z1146 7),(R Z4650 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 Z1900 117),Z5481,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6863,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4115 u78 78),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1363 u28 28),(R Z4983 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z5633,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z7051,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z764 12),Z4315,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1564,(R Z5245 u22 22),Z1564,Z1564⟩,⟨Z2336,(R Z5826 u50 50),Z2336,Z2336⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R Z7450 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),(R (R Z4531 u38 38) u50 50),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1755,Z5392,Z1755,Z1755⟩,⟨Z2610,Z6751,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z325 71),Z3883,Z7720,(R u71 Z325 71)⟩,⟨Z1210,(R Z4691 u50 50),Z1210,Z1210⟩,⟨Z1972,Z5513,Z1972,Z1972⟩,⟨(R Z2876 u120 120),Z6892,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4212 u22 22) u38 38),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1388,(R (R Z5023 u50 50) u78 78),Z1388,Z1388⟩,⟨(R u108 Z2177 108),(R Z5718 u38 38),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3200 126),Z7080,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),(R Z4346 u50 50),(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1594,(R (R Z5279 u22 22) u50 50),Z1594,Z1594⟩,⟨Z2403,(R Z5990 u28 28),Z2403,Z2403⟩,⟨Z3422,Z7258,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,Z7480,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u22 22),Z4583,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u100 Z1794 100),(R Z5425 u50 50),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2646,Z6780,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z344 7),(R Z4059 u78 78),(R Z7756 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R Z4938 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2007 71),Z5557,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4248 u22 22),Z599,Z599⟩,⟨(R Z1443 u76 76),(R Z5193 u22 22),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2223 108),(R Z5755 u50 50),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3245,(R Z7135 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z854 65),Z4383,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1635,Z5313,Z1635,Z1635⟩,⟨Z2430,Z6150,Z2430,Z2430⟩,⟨Z3452,Z7294,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,Z7377,(R u1 Z10 1)⟩,⟨Z915,(R Z4427 u38 38),Z915,Z915⟩,⟨(R u1 Z1666 1),Z5342,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,(R Z6542 u28 28),Z2484,Z2484⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),Z4619,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5464,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u84 Z2696 84),(R Z6839 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4090 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R Z4966 u78 78),Z1336,Z1336⟩,⟨(R Z2080 u120 120),Z5609,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),Z7026,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4286,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5221 u22 22),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z5800,Z2295,Z2295⟩,⟨Z3319,Z7195,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3608,Z7428,(R u65 Z29 65)⟩,⟨Z969,Z4451,Z969,Z969⟩,⟨(R u100 Z1739 100),Z5375,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6732,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3859,Z7667,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z4666,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1909 117),(R Z5488 u50 50),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2825,Z6872,Z2825,Z2825⟩⟩,⟨⟨Z459,(R Z4120 u78 78),Z459,Z459⟩,⟨Z1368,(R Z4990 u78 78),Z1368,Z1368⟩,⟨(R u121 Z2126 121),(R Z5641 u50 50),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7062,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z770 12),Z4320,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1574,(R (R Z5261 u22 22) u38 38),Z1574,Z1574⟩,⟨(R Z2345 u125 125),Z5837,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,(R Z7238 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7455,(R u65 Z62 65)⟩,⟨(R u84 Z1012 84),(R Z4547 u38 38),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1763,Z5401,Z1763,Z1763⟩,⟨Z2616,Z6755,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z332 71),Z3911,Z7730,(R u71 Z332 71)⟩,⟨Z1222,Z4706,Z1222,Z1222⟩,⟨(R Z1976 u118 118),Z5520,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u56 Z2884 56),Z6896,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4218 u22 22),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1392,(R (R Z5030 u50 50) u78 78),Z1392,Z1392⟩,⟨Z2204,(R Z5727 u38 38),Z2204,Z2204⟩,⟨(R u126 Z3206 126),Z7101,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4351,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1603 u79 79),(R Z5285 u22 22),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2408,Z6030,Z2408,Z2408⟩,⟨Z3428,Z7266,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,Z7506,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),Z4590,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,(R Z5432 u38 38),Z1805,Z1805⟩,⟨Z2652,Z6786,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),(R Z4064 u78 78),(R Z7766 u28 28),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z4943 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2016 71),(R Z5566 u50 50),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6939,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z623,Z4255,Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5198 u22 22),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2230,Z5763,Z2230,Z2230⟩,⟨Z3256,Z7158,Z3256,Z3256⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z4391,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1640,Z5318,Z1640,Z1640⟩,⟨Z2439,Z6210,Z2439,Z2439⟩,⟨Z3469,Z7301,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7385,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z4434,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1675 1),Z5347,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2489,Z6622,Z2489,Z2489⟩⟩,⟨⟨(R Z269 u38 38),Z3821,Z7615,(R Z269 u38 38)⟩,⟨Z1129,(R Z4627 u50 50),Z1129,Z1129⟩,⟨(R u100 Z1863 100),Z5471,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u84 Z2707 84),(R Z6843 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z436,(R Z4094 u78 78),Z436,Z436⟩,⟨Z1340,(R Z4971 u78 78),Z1340,Z1340⟩,⟨(R u57 Z2091 57),Z5616,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3031 57),Z7041,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4294,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u78 78),(R Z5227 u22 22),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5806 u50 50),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7438,(R u65 Z33 65)⟩,⟨(R u84 Z1000 84),Z4467,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1744,Z5381,Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3863,Z7677,(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),Z4672,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1951,(R Z5497 u50 50),Z1951,Z1951⟩,⟨(R Z2851 u53 53),Z6884,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4194 u22 22),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1374,(R (R Z5011 u38 38) u78 78),Z1374,Z1374⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5652,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7071,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z775 12),Z4331,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1580,(R Z5268 u22 22),Z1580,Z1580⟩,⟨(R u126 Z2380 126),Z5845,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z7248 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7461,(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),Z4555,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1782,(R Z5407 u50 50),Z1782,Z1782⟩,⟨Z2621,Z6761,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z336 7),Z3939,(R Z7739 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),Z4732,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1986 7),(R Z5540 u38 38),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6901,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4224 u22 22),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1424,(R (R Z5036 u50 50) u78 78),Z1424,Z1424⟩,⟨(R Z2210 u44 44),(R Z5737 u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3230,(R Z7118 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z825 1),Z4364,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1614,(R Z5291 u22 22),Z1614,Z1614⟩,⟨Z2415,Z6114,Z2415,Z2415⟩,⟨Z3437,Z7276,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3735,Z7533,(R u12 Z152 12)⟩,⟨(R u117 Z1067 117),Z4595,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z1847 100),Z5436,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2658,Z6791,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z368 71),(R Z4070 u78 78),Z7782,(R u71 Z368 71)⟩,⟨Z1296,(R Z4947 u78 78),Z1296,Z1296⟩,⟨(R u71 Z2022 71),(R Z5575 u50 50),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6953,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4260,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1476,(R (R Z5202 u22 22) u50 50),Z1476,Z1476⟩,⟨Z2241,Z5773,Z2241,Z2241⟩,⟨(R Z3260 u125 125),Z7173,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u84 Z894 84),(R Z4399 u50 50),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1646,Z5322,Z1646,Z1646⟩,⟨(R Z2450 u79 79),Z6342,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3500,Z7326,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7402,(R u65 Z20 65)⟩,⟨Z943,Z4439,Z943,Z943⟩,⟨(R u65 Z1700 65),(R Z5364 u38 38),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2497 108),Z6666,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z286,Z3829,Z7622,Z286⟩,⟨(R u7 Z1139 7),Z4643,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5475 u50 50),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u117 Z2758 117),Z6851,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4100 u50 50) u78 78),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1358,(R Z4978 u78 78),Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z5625,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3045 121),Z7046,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4308,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,(R Z5238 u22 22),Z1556,Z1556⟩,⟨Z2323,Z5818,Z2323,Z2323⟩,⟨Z3335,(R Z7217 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7445 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R Z4519 u38 38),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1751 100),Z5388,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2590,Z6743,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z318 71),Z3875,Z7699,(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z4686 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1959,Z5508,Z1959,Z1959⟩,⟨(R u117 Z2865 117),Z6888,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z493,(R Z4200 u22 22),Z493,Z493⟩,⟨Z1378,(R Z5019 u78 78),Z1378,Z1378⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5711 u38 38) u50 50),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3107 108),Z7075,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z782,Z4339,Z782,Z782⟩,⟨Z1586,(R Z5275 u22 22),Z1586,Z1586⟩,⟨(R u126 Z2391 126),(R Z5862 u50 50),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7252 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,Z7474,(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),(R Z4567 u50 50),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1790 u36 36),Z5421,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2634,Z6767,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4054 u22 22) u78 78),(R Z7751 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),(R (R Z4929 u22 22) u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1993 7),Z5549,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6921,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z4232 u22 22) u50 50),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u84 Z1431 84),(R (R Z5045 u50 50) u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2217 108),(R Z5745 u38 38),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7130 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4370,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5301 u22 22) u50 50),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2426,(R Z6130 u28 28),Z2426,Z2426⟩,⟨Z3446,Z7281,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z194,Z3753,Z7569,Z194⟩,⟨Z1105,(R Z4600 u50 50),Z1105,Z1105⟩,⟨(R u100 Z1851 100),Z5442,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2662,(R Z6808 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z387,(R (R Z4079 u38 38) u78 78),Z7830,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4953 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5586,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6986,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z654,Z4274,Z654,Z654⟩,⟨Z1490,(R Z5209 u22 22),Z1490,Z1490⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5781,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u126 Z3293 126),Z7181,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u84 Z902 84),Z4404,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1653,(R Z5329 u38 38),Z1653,Z1653⟩,⟨Z2454,Z6422,Z2454,Z2454⟩,⟨Z3506,(R Z7343 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7359 u28 28),(R u1 Z5 1)⟩,⟨Z907,Z4419,Z907,Z907⟩,⟨Z1658,Z5338,Z1658,Z1658⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6494 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3759,(R Z7591 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,Z4615,Z1119,Z1119⟩,⟨(R u100 Z1856 100),(R Z5459 u38 38),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2671 56),Z6817,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4087 u78 78),Z7846,(R u65 Z421 65)⟩,⟨Z1326,(R (R Z4960 u50 50) u78 78),Z1326,Z1326⟩,⟨(R u100 Z2069 100),(R Z5606 u38 38),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4280,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R Z5215 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5794,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3315 u120 120),Z7191,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,Z7417,(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z4446 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1712,(R Z5372 u38 38),Z1712,Z1712⟩,⟨Z2507,Z6718,Z2507,Z2507⟩⟩,⟨⟨(R Z297 u78 78),Z3840,(R Z7649 u28 28),(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),(R Z4651 u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1902,(R Z5482 u50 50),Z1902,Z1902⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6866,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4116 u78 78),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1364 u28 28),(R Z4984 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2121 121),Z5636,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3056 121),Z7053,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u12 Z765 12),Z4316,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1566,(R Z5246 u22 22),Z1566,Z1566⟩,⟨Z2339,(R Z5827 u50 50),Z2339,Z2339⟩,⟨Z3352,Z7224,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7451 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1009 84),(R (R Z4532 u38 38) u50 50),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1756,Z5395,Z1756,Z1756⟩,⟨(R Z2611 u118 118),Z6752,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z326 71),Z3885,Z7721,(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),Z4702,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1973 u118 118),(R Z5515 u50 50),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6893,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4214 u22 22),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1389,(R Z5027 u78 78),Z1389,Z1389⟩,⟨Z2187,(R (R Z5719 u38 38) u50 50),Z2187,Z2187⟩,⟨(R u126 Z3202 126),Z7081,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4347 u50 50),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1597,(R Z5280 u22 22),Z1597,Z1597⟩,⟨Z2404,Z5998,Z2404,Z2404⟩,⟨Z3424,Z7259,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,Z7486,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),Z4584,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u100 Z1796 100),Z5426,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2647,Z6782,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z361 71),(R Z4060 u78 78),(R Z7757 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R Z4939 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2010 71),Z5558,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6930,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z609,(R Z4250 u22 22),Z609,Z609⟩,⟨Z1447,(R Z5194 u22 22),Z1447,Z1447⟩,⟨(R u108 Z2224 108),Z5759,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3246,Z7139,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z856 65),Z4386,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1637,Z5314,Z1637,Z1637⟩,⟨Z2433,Z6158,Z2433,Z2433⟩,⟨Z3454,Z7295,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7380,(R u1 Z12 1)⟩,⟨Z917,Z4430,Z917,Z917⟩,⟨(R u1 Z1669 1),Z5344,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u108 Z2485 108),(R Z6550 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨Z247,Z3764,Z7598,Z247⟩,⟨(R Z1126 u118 118),Z4622,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u100 Z1860 100),Z5465,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2700 100),(R Z6840 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4091 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,(R (R Z4968 u38 38) u78 78),Z1337,Z1337⟩,⟨Z2083,Z5610,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7037,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4290 u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),(R Z5222 u22 22),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2308,Z5801,Z2308,Z2308⟩,⟨Z3321,Z7196,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z7434 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z4462,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1740 100),(R Z5376 u50 50),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3860,Z7673,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z4667,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1911 117),Z5492,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2830 56),Z6873,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z476,(R Z4190 u22 22),Z476,Z476⟩,⟨Z1370,(R (R Z5002 u38 38) u78 78),Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R Z5642 u50 50),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z7068,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4326 u38 38),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1577,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1577,Z1577⟩,⟨(R Z2346 u125 125),(R Z5838 u50 50),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7456,(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),(R Z4550 u38 38),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨Z2617,Z6757,Z2617,Z2617⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3915,(R Z7734 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1225 84),Z4707,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1977,(R Z5532 u38 38),Z1977,Z1977⟩,⟨(R u56 Z2885 56),Z6898,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4219 u22 22),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1393,(R Z5031 u78 78),Z1393,Z1393⟩,⟨Z2206,(R Z5730 u38 38),Z2206,Z2206⟩,⟨(R u126 Z3209 126),Z7104,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z819 1),Z4352,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1604 u79 79),(R (R Z5286 u22 22) u50 50),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2409,Z6094,Z2409,Z2409⟩,⟨Z3430,Z7272,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,Z7516,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),Z4591,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,Z5433,Z1817,Z1817⟩,⟨Z2655,Z6787,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z365 71),(R Z4066 u78 78),(R Z7767 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R Z4944 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2018 71),Z5570,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z6940,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4256,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5199 u22 22),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2233,Z5766,Z2233,Z2233⟩,⟨Z3257,Z7160,Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z4392,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1641,Z5319,Z1641,Z1641⟩,⟨Z2441,Z6226,Z2441,Z2441⟩,⟨Z3488,Z7304,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z7386,(R u1 Z17 1)⟩,⟨(R Z940 u20 20),Z4435,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1689 65),Z5350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2491 108),Z6646,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3822,Z7618,(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1132 7),Z4630,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5472,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6845 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z440,(R Z4095 u78 78),Z440,Z440⟩,⟨Z1341,(R Z4972 u78 78),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z5617,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7042,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4295,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R (R Z5229 u22 22) u50 50),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),Z5809,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,Z7201,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7439,(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),Z4468,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1746,Z5382,Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6739,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R Z7691 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z4674 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1952,(R Z5498 u50 50),Z1952,Z1952⟩,⟨(R u117 Z2862 117),Z6885,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4195 u22 22),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1375,(R Z5013 u78 78),Z1375,Z1375⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5708 u38 38),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7072 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z776 12),Z4334,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1581,(R Z5269 u22 22),Z1581,Z1581⟩,⟨(R u126 Z2382 126),Z5852,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3378,(R Z7249 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z7465,(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z4556,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1787 u36 36),Z5410,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2623,Z6762,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z337 7),Z3947,(R Z7743 u28 28),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z4921 u22 22) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1987 7),Z5543,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6911,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4227 u22 22),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1425 84),(R Z5040 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2212 u44 44),(R (R Z5738 u38 38) u50 50),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3231,Z7122,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z827 1),Z4366,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5292 u22 22) u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2418,Z6118,Z2418,Z2418⟩,⟨Z3439,Z7277,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3737,Z7546,(R (R Z164 u20 20) u36 36)⟩,⟨Z1070,Z4596,Z1070,Z1070⟩,⟨(R u100 Z1848 100),(R Z5437 u50 50),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2659,Z6792,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z369 71),(R Z4071 u78 78),Z7784,(R u71 Z369 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4950 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2023 71),(R Z5576 u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6962,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4262,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1479,(R Z5206 u22 22),Z1479,Z1479⟩,⟨(R u108 Z2269 108),(R Z5774 u50 50),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3261 u125 125),Z7175,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z895,(R Z4400 u50 50),Z895,Z895⟩,⟨Z1649,Z5325,Z1649,Z1649⟩,⟨(R Z2451 u79 79),(R Z6362 u28 28),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3501,Z7329,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7405,(R u65 Z21 65)⟩,⟨(R u84 Z944 84),Z4441,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1701 65),(R Z5365 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2498 108),Z6682,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z289,Z3830,Z7630,Z289⟩,⟨(R u7 Z1141 7),Z4646,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5476,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u117 Z2761 117),Z6853,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z447,(R Z4102 u78 78),Z447,Z447⟩,⟨Z1360,(R (R Z4980 u38 38) u78 78),Z1360,Z1360⟩,⟨(R u121 Z2112 121),(R Z5626 u50 50),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7047,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4310,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,(R Z5239 u22 22),Z1557,Z1557⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨Z3337,Z7218,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z7446 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1005 84),(R Z4523 u38 38),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1752 100),Z5389,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2596,Z6745,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z3880,Z7712,(R u71 Z319 71)⟩,⟨Z1182,(R Z4687 u50 50),Z1182,Z1182⟩,⟨Z1963,(R Z5510 u38 38),Z1963,Z1963⟩,⟨(R u117 Z2866 117),Z6889,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4202 u22 22),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1384,(R Z5020 u78 78),Z1384,Z1384⟩,⟨(R u108 Z2166 108),(R Z5712 u38 38),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3116 108),Z7076,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z804,Z4340,Z804,Z804⟩,⟨Z1588,(R Z5276 u22 22),Z1588,Z1588⟩,⟨(R Z2396 u78 78),Z5868,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3386,(R Z7254 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z7476,Z87⟩,⟨(R u84 Z1021 84),Z4570,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1791,Z5422,Z1791,Z1791⟩,⟨Z2635,Z6772,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4055 u22 22) u78 78),(R Z7752 u28 28),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1995 7),Z5550,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z6922 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4235 u22 22),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1433,(R (R Z5046 u50 50) u78 78),Z1433,Z1433⟩,⟨(R u108 Z2220 108),(R Z5746 u38 38),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3242,(R Z7131 u28 28),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z845 65),Z4371,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5302 u22 22) u50 50),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2427,Z6134,Z2427,Z2427⟩,⟨Z3447,Z7282,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,Z7572,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,Z4602,Z1107,Z1107⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5454 u38 38),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2663,Z6809,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z392 1),(R Z4082 u78 78),Z7831,(R u1 Z392 1)⟩,⟨Z1317,(R Z4956 u78 78),Z1317,Z1317⟩,⟨(R u100 Z2057 100),(R Z5598 u38 38),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z657,Z4275,Z657,Z657⟩,⟨(R Z1495 u125 125),(R (R Z5211 u22 22) u38 38),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2274 108),Z5788,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3294 126),Z7182,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u84 Z903 84),Z4414,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1654,Z5330,Z1654,Z1654⟩,⟨Z2463,Z6426,Z2463,Z2463⟩,⟨Z3517,Z7347,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7360 u28 28),(R u1 Z6 1)⟩,⟨Z908,Z4420,Z908,Z908⟩,⟨Z1659,Z5339,Z1659,Z1659⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6526,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3760,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,Z4616,Z1123,Z1123⟩,⟨(R u100 Z1857 100),(R Z5462 u38 38),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2694,Z6823,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z422 65),(R Z4088 u78 78),Z7852,(R u65 Z422 65)⟩,⟨Z1328,(R Z4964 u78 78),Z1328,Z1328⟩,⟨Z2071,(R Z5607 u38 38),Z2071,Z2071⟩,⟨(R u57 Z3019 57),Z7024,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4282,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R (R Z5216 u22 22) u50 50),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5795,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3317,(R Z7192 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7420,(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R Z4447 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5373,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u57 Z2522 57),Z6725,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R Z7650 u28 28),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),Z4654,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u117 Z1903 117),Z5486,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6869,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4118 u78 78),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1365 u28 28),(R (R Z4985 u50 50) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2123 121),Z5637,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3057 121),(R Z7058 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z768,Z4318,Z768,Z768⟩,⟨Z1571,(R (R Z5258 u22 22) u38 38),Z1571,Z1571⟩,⟨(R Z2342 u125 125),Z5830,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3353,Z7225,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7452 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R Z4535 u38 38),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1757,Z5396,Z1757,Z1757⟩,⟨(R Z2612 u118 118),Z6753,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z328 71),Z3886,Z7722,(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),Z4703,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1974 u118 118),Z5516,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z6894,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z519,(R Z4215 u22 22),Z519,Z519⟩,⟨Z1390,(R Z5028 u78 78),Z1390,Z1390⟩,⟨Z2189,(R Z5725 u38 38),Z2189,Z2189⟩,⟨(R u126 Z3203 126),(R Z7085 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4348 u50 50),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1600 u79 79),(R Z5283 u22 22),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2406,Z6006,Z2406,Z2406⟩,⟨Z3425,Z7262,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,Z7492,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),Z4586,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u100 Z1797 100),Z5429,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2649,(R Z6783 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z362 71),(R Z4062 u78 78),(R Z7760 u28 28),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R (R Z4941 u38 38) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2012 71),(R Z5560 u50 50),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6931,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z620,(R Z4251 u22 22),Z620,Z620⟩,⟨Z1461,(R Z5195 u22 22),Z1461,Z1461⟩,⟨(R u108 Z2225 108),Z5760,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3254,Z7152,Z3254,Z3254⟩⟩,⟨⟨Z859,Z4387,Z859,Z859⟩,⟨Z1638,(R Z5316 u38 38),Z1638,Z1638⟩,⟨Z2435,Z6162,Z2435,Z2435⟩,⟨Z3456,(R Z7297 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z7382,(R u1 Z13 1)⟩,⟨Z932,Z4431,Z932,Z932⟩,⟨(R u1 Z1672 1),Z5345,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2486 108),(R Z6562 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨Z258,Z3784,Z7599,Z258⟩,⟨(R Z1127 u118 118),Z4623,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5466,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u84 Z2701 84),(R Z6841 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4092 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z4969 u78 78),Z1338,Z1338⟩,⟨(R u57 Z2086 57),(R Z5611 u50 50),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z7038,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4291 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R (R Z5224 u22 22) u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,(R Z5802 u50 50),Z2310,Z2310⟩,⟨Z3322,Z7197,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,Z7435,(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z4464,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1741 100),Z5377,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),Z6735,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3861,Z7675,(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z4670,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u117 Z1914 117),Z5493,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2831 56),Z6882,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z486,(R Z4191 u22 22),Z486,Z486⟩,⟨Z1372,(R (R (R Z5006 u38 38) u50 50) u78 78),Z1372,Z1372⟩,⟨Z2131,Z5645,Z2131,Z2131⟩,⟨Z3069,Z7069,Z3069,Z3069⟩⟩,⟨⟨Z773,(R Z4327 u38 38),Z773,Z773⟩,⟨Z1578,(R (R Z5263 u22 22) u38 38),Z1578,Z1578⟩,⟨(R Z2347 u125 125),(R Z5841 u50 50),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7242,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z7458,(R u65 Z65 65)⟩,⟨(R u84 Z1014 84),(R Z4551 u38 38),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1777,(R Z5403 u50 50),Z1777,Z1777⟩,⟨Z2619,Z6758,Z2619,Z2619⟩⟩,⟨⟨Z334,Z3919,(R Z7735 u28 28),Z334⟩,⟨(R Z1232 u120 120),Z4730,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1981 7),(R Z5535 u38 38),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2888 56),Z6899,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4220 u22 22),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1421,(R Z5034 u78 78),Z1421,Z1421⟩,⟨Z2207,(R (R Z5732 u38 38) u50 50),Z2207,Z2207⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7108 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u1 Z821 1),Z4362,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1605 u79 79),(R Z5287 u22 22),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2412,Z6102,Z2412,Z2412⟩,⟨Z3433,Z7273,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R Z7525 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),Z4592,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1845 100),Z5434,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2656,Z6788,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z366 71),(R Z4067 u78 78),(R Z7768 u28 28),(R u71 Z366 71)⟩,⟨Z1282,(R Z4945 u78 78),Z1282,Z1282⟩,⟨(R u71 Z2019 71),Z5571,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6943,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,Z4258,Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5200 u22 22),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2234,Z5767,Z2234,Z2234⟩,⟨(R Z3258 u125 125),Z7161,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u84 Z891 84),Z4394,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1642,Z5320,Z1642,Z1642⟩,⟨Z2444,Z6270,Z2444,Z2444⟩,⟨Z3491,Z7314,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7391,(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z4436,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1692 65),Z5351,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2493 108),Z6650,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3823,Z7620,(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1135 7),Z4631,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z1867 100),Z5473,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6846 u28 28),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z4098 u50 50) u78 78),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1352,(R (R Z4973 u50 50) u78 78),Z1352,Z1352⟩,⟨(R u57 Z2097 57),(R Z5619 u50 50),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),(R Z7043 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4306,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5233 u22 22),Z1554,Z1554⟩,⟨(R (R Z2320 u46 46) u61 61),Z5816,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3328,Z7209,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7441,Z35⟩,⟨(R u84 Z1002 84),(R Z4515 u38 38),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1749 100),Z5383,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6741,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R Z7694 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z4675 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨(R u117 Z2863 117),Z6886,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4196 u22 22),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1376,(R Z5014 u78 78),Z1376,Z1376⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5709 u38 38),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7073,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z777 12),Z4335,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1583,(R Z5270 u22 22),Z1583,Z1583⟩,⟨(R u126 Z2386 126),(R Z5855 u50 50),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,(R Z7250 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,Z7468,(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),Z4559,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1788 u36 36),Z5417,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2629,Z6763,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z338 7),Z3967,(R Z7748 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1990 7),Z5544,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2897 56),Z6919,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4228 u22 22),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1427,(R Z5041 u78 78),Z1427,Z1427⟩,⟨(R Z2213 u44 44),(R (R Z5741 u38 38) u50 50),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7128 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z830 1),Z4367,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5296 u22 22),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2420,Z6122,Z2420,Z2420⟩,⟨Z3443,Z7278,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3739,Z7552,(R u100 (R u84 Z183 84) 100)⟩,⟨Z1103,(R Z4598 u50 50),Z1103,Z1103⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5438,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2660,Z6800,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z370 71),(R Z4072 u78 78),Z7785,(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4951 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2024,Z5579,Z2024,Z2024⟩,⟨(R u121 Z2962 121),Z6965,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4263,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1485,(R Z5207 u22 22),Z1485,Z1485⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5777 u50 50),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3263 u125 125),Z7176,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z897,Z4402,Z897,Z897⟩,⟨Z1651,Z5326,Z1651,Z1651⟩,⟨(R Z2452 u79 79),Z6370,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3503,(R Z7333 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7408,(R u65 Z22 65)⟩,⟨(R u84 Z945 84),Z4442,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),(R Z5366 u38 38),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2499 108),Z6702,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z292,Z3833,Z7631,Z292⟩,⟨(R u7 Z1143 7),Z4647,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1897 u53 53),Z5479,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),Z6854,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4103 u78 78),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1361,(R Z4981 u78 78),Z1361,Z1361⟩,⟨(R u121 Z2115 121),Z5630,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z7048,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4311,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1559,(R Z5240 u22 22),Z1559,Z1559⟩,⟨Z2332,Z5822,Z2332,Z2332⟩,⟨Z3339,Z7219,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7447 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),(R Z4527 u38 38),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1753 100),Z5390,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2607 u118 118),Z6746,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z3881,Z7713,(R u71 Z321 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4688 u50 50),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z1965,Z5511,Z1965,Z1965⟩,⟨Z2868,Z6890,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z497 12),(R Z4203 u22 22),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1385,(R Z5021 u78 78),Z1385,Z1385⟩,⟨(R u108 Z2173 108),(R Z5715 u38 38),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3117 108),Z7077,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),Z4342,(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1590,(R Z5277 u22 22),Z1590,Z1590⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3388,(R Z7255 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7477,Z88⟩,⟨(R u84 Z1022 84),Z4571,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1792 100),Z5423,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2642,Z6773,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4056 u22 22) u78 78),(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R (R Z4935 u22 22) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1996 7),Z5551,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6923,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4246 u22 22),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R Z5049 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2221 108),(R Z5752 u38 38),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3243,(R Z7132 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z847 65),Z4372,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,(R Z5305 u22 22),Z1633,Z1633⟩,⟨Z2428,Z6138,Z2428,Z2428⟩,⟨Z3449,Z7290,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,Z7582,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,Z4603,Z1108,Z1108⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5455 u38 38),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2664,Z6812,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z398 1),(R Z4083 u78 78),Z7835,(R u1 Z398 1)⟩,⟨Z1319,(R Z4957 u78 78),Z1319,Z1319⟩,⟨Z2058,(R Z5601 u38 38),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6999 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,Z4276,Z663,Z663⟩,⟨(R Z1496 u125 125),(R Z5212 u22 22),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5789,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u126 Z3302 126),Z7187,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u84 Z904 84),Z4415,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1655,Z5332,Z1655,Z1655⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6442,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z7353 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7364,(R u1 Z7 1)⟩,⟨Z909,(R Z4426 u38 38),Z909,Z909⟩,⟨(R u1 Z1663 1),(R Z5341 u38 38),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2481 108),(R Z6538 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3762,(R Z7595 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),Z4618,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5463 u38 38),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2695 100),Z6833,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4089 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R Z4965 u78 78),Z1331,Z1331⟩,⟨(R u100 Z2074 100),Z5608,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3020 57),Z7025,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4283,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R Z5220 u22 22),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5796 u50 50),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3318,Z7193,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7421,(R u65 Z28 65)⟩,⟨Z958,Z4450,Z958,Z958⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z5374,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3858,Z7654,(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z4655,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1905 117),Z5487,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6871,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z458,(R Z4119 u78 78),Z458,Z458⟩,⟨(R Z1366 u28 28),(R Z4989 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2125 121),(R Z5638 u50 50),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7061,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z769 12),Z4319,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1572,(R (R Z5259 u22 22) u38 38),Z1572,Z1572⟩,⟨(R Z2344 u125 125),Z5831,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3355,Z7232,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7454,(R u1 Z45 1)⟩,⟨(R u84 Z1011 84),(R Z4546 u38 38),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1758,(R Z5397 u50 50),Z1758,Z1758⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),(R Z3899 u78 78),Z7724,(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z4704,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1975 u118 118),Z5519,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z6895,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z535,(R Z4216 u22 22),Z535,Z535⟩,⟨Z1391,(R Z5029 u78 78),Z1391,Z1391⟩,⟨Z2200,(R (R Z5726 u38 38) u50 50),Z2200,Z2200⟩,⟨(R u126 Z3205 126),(R Z7097 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4350,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1602 u79 79),(R Z5284 u22 22),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2407,Z6022,Z2407,Z2407⟩,⟨Z3427,Z7263,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,Z7495,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),Z4587,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1799 100),Z5430,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2651,Z6784,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),(R Z4063 u78 78),(R Z7761 u28 28),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z4942 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2013 71),Z5564,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),(R Z6936 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z621,Z4254,Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5197 u22 22) u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2226,(R Z5762 u50 50),Z2226,Z2226⟩,⟨Z3255,Z7155,Z3255,Z3255⟩⟩,⟨⟨Z864,Z4390,Z864,Z864⟩,⟨Z1639,Z5317,Z1639,Z1639⟩,⟨Z2438,Z6166,Z2438,Z2438⟩,⟨Z3458,Z7300,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,Z7383,(R u1 Z14 1)⟩,⟨Z935,Z4432,Z935,Z935⟩,⟨(R u1 Z1674 1),(R Z5346 u50 50),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2487 108),Z6594,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R Z268 u22 22),Z3789,Z7612,(R Z268 u22 22)⟩,⟨(R Z1128 u118 118),Z4624,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5467 u50 50),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6842 u28 28),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4093 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R Z4970 u78 78),Z1339,Z1339⟩,⟨(R u57 Z2089 57),Z5615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z7040,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4292 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),(R Z5225 u22 22),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5805 u50 50),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,Z7199,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7437,(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z4466,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1743,Z5380,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3862,Z7676,(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z4671,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1919,(R Z5494 u50 50),Z1919,Z1919⟩,⟨Z2842,Z6883,Z2842,Z2842⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4192 u22 22),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1373,(R (R Z5010 u38 38) u78 78),Z1373,Z1373⟩,⟨Z2136,Z5646,Z2136,Z2136⟩,⟨Z3071,Z7070,Z3071,Z3071⟩⟩,⟨⟨Z774,Z4330,Z774,Z774⟩,⟨Z1579,(R (R Z5266 u22 22) u38 38),Z1579,Z1579⟩,⟨(R u126 Z2377 126),(R Z5842 u50 50),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z7243,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7459,(R u65 Z66 65)⟩,⟨(R u84 Z1015 84),Z4554,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1779,(R Z5406 u50 50),Z1779,Z1779⟩,⟨Z2620,Z6759,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z335 7),Z3935,(R Z7738 u28 28),(R u7 Z335 7)⟩,⟨Z1235,Z4731,Z1235,Z1235⟩,⟨(R u7 Z1984 7),(R (R Z5536 u38 38) u50 50),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6900,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4223 u22 22),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u84 Z1422 84),(R Z5035 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2209,(R Z5736 u38 38),Z2209,Z2209⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),Z4363,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,(R Z5290 u22 22),Z1606,Z1606⟩,⟨Z2413,Z6110,Z2413,Z2413⟩,⟨Z3434,Z7275,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7528 u28 28),Z141⟩,⟨(R u117 Z1064 117),Z4594,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5435,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2657,Z6790,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z367 71),(R Z4068 u78 78),Z7776,(R u71 Z367 71)⟩,⟨Z1288,(R (R Z4946 u50 50) u78 78),Z1288,Z1288⟩,⟨(R u71 Z2021 71),(R Z5572 u50 50),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6947,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4259,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1473 u61 61),(R Z5201 u22 22),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2235,(R Z5768 u50 50),Z2235,Z2235⟩,⟨(R Z3259 u125 125),Z7162,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u84 Z892 84),Z4396,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1644,(R Z5321 u50 50),Z1644,Z1644⟩,⟨(R Z2449 u79 79),Z6326,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3498,Z7323,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7396,(R u65 Z19 65)⟩,⟨(R Z942 u20 20),Z4438,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5363 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6654,Z2495,Z2495⟩⟩,⟨⟨Z285,Z3824,Z7621,Z285⟩,⟨(R u7 Z1137 7),Z4642,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z5474,Z1871,Z1871⟩,⟨(R u117 Z2757 117),Z6850,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4099 u50 50) u78 78),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1355,(R Z4977 u78 78),Z1355,Z1355⟩,⟨(R u57 Z2099 57),Z5624,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z7044,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4307,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,(R Z5234 u22 22),Z1555,Z1555⟩,⟨(R Z2321 u61 61),(R Z5817 u50 50),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3333,Z7213,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7444 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),(R Z4518 u38 38),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1750 100),(R Z5384 u50 50),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6742,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R Z7695 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z4676 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,Z5502,Z1957,Z1957⟩,⟨(R u117 Z2864 117),Z6887,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R Z4199 u22 22),(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1377,(R (R Z5015 u50 50) u78 78),Z1377,Z1377⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5710 u38 38),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7074,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z778,Z4338,Z778,Z778⟩,⟨Z1584,(R (R Z5271 u22 22) u50 50),Z1584,Z1584⟩,⟨(R u126 Z2388 126),(R Z5856 u50 50),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R Z7251 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z7471,(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),Z4562,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1789 u36 36),Z5418,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2632,Z6766,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),Z3971,(R Z7749 u28 28),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z4927 u22 22) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),(R Z5545 u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6920,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4231 u22 22) u50 50),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u84 Z1429 84),(R (R Z5042 u50 50) u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2214 u44 44),(R (R Z5742 u38 38) u50 50),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7129 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4368,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5298 u22 22) u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2425,Z6126,Z2425,Z2425⟩,⟨Z3445,Z7280,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3741,Z7555,(R u100 (R u84 Z186 84) 100)⟩,⟨Z1104,(R Z4599 u50 50),Z1104,Z1104⟩,⟨(R u100 Z1850 100),Z5441,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2661,Z6806,Z2661,Z2661⟩⟩,⟨⟨Z386,(R (R Z4078 u38 38) u78 78),Z7818,Z386⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4952 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2030,Z5580,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6976,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R Z4271 u38 38),Z653,Z653⟩,⟨Z1487,(R Z5208 u22 22),Z1487,Z1487⟩,⟨(R u108 Z2271 108),(R Z5778 u50 50),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3291 126),(R Z7178 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u84 Z901 84),Z4403,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1652,Z5327,Z1652,Z1652⟩,⟨(R Z2453 u79 79),Z6394,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3505,Z7337,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7413 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z4443,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1704 65),(R (R Z5367 u38 38) u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z6710,Z2500,Z2500⟩⟩,⟨⟨(R Z294 u78 78),Z3835,Z7637,(R Z294 u78 78)⟩,⟨(R u7 Z1145 7),Z4648,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1899,Z5480,Z1899,Z1899⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6857,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4114 u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1362 u28 28),(R Z4982 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5632 u50 50),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7050,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z758,Z4314,Z758,Z758⟩,⟨Z1560,(R (R Z5241 u22 22) u50 50),Z1560,Z1560⟩,⟨Z2334,(R Z5823 u50 50),Z2334,Z2334⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7448 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R (R Z4530 u38 38) u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1754 100),(R Z5391 u50 50),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2608 u118 118),Z6749,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z3882,Z7718,(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R Z4690 u50 50),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1971 u118 118),Z5512,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2869,(R Z6891 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4211 u22 22) u38 38),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1386,(R Z5022 u78 78),Z1386,Z1386⟩,⟨(R u108 Z2175 108),(R Z5716 u38 38),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3119,Z7079,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z4343,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1592,(R Z5278 u22 22),Z1592,Z1592⟩,⟨Z2402,Z5974,Z2402,Z2402⟩,⟨Z3390,(R Z7256 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,Z7478,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4582,Z1023,Z1023⟩,⟨(R u100 Z1793 100),Z5424,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2645,Z6778,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z343 7),(R Z4058 u78 78),(R Z7754 u28 28),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z4937 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1997 7),(R Z5553 u50 50),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6925,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4247 u22 22),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u84 Z1438 84),(R Z5050 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2222 108),Z5753,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3244,(R Z7134 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z849 65),(R Z4379 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,(R Z5312 u22 22),Z1634,Z1634⟩,⟨Z2429,Z6142,Z2429,Z2429⟩,⟨Z3451,Z7292,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,(R Z7588 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z4604,Z1114,Z1114⟩,⟨(R u100 Z1854 100),(R Z5457 u38 38),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2665,Z6813,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),(R Z4084 u78 78),Z7836,(R u65 Z415 65)⟩,⟨Z1320,(R Z4958 u78 78),Z1320,Z1320⟩,⟨(R u100 Z2061 100),(R (R Z5602 u38 38) u50 50),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7003,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4278,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1497 u125 125),(R Z5213 u22 22),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5790 u50 50),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 Z3303 126),Z7188,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u84 Z905 84),Z4416,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1656,Z5333,Z1656,Z1656⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6446,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3521,(R Z7356 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41642 ok41642)
