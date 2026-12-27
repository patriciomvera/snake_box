import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s34366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 7674737355146901635140) (lf 90117)) (node (lf 56628540153895) (lf 774704902646890524) (lf 56628540153895) (lf 56628540153895)) (node (lf 43435608825923) (lf 7896161326730020814902) (lf 43435608825923) (lf 43435608825923)) (node (lf 15503777959) (lf 7453232284685629177876) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 85771235688476) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 819749693805658152) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 8634112159970596012096) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958065) (lf 7453277321781414592534) (lf 1958065) (lf 1958065))) (node (node (lf 116558702747780) (lf 116553870114827) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015777091751) (lf 1053959967663112232) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330785941) (lf 1103492969447112726) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227907) (lf 7969822190140798730272) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 117657073008712) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211743) (lf 864793387331960884) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 7453223273088327909388) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3359079) (lf 7969930299621600002122) (lf 1204359)) (node (lf 31339370061863) (lf 6863008536317934354460) (lf 31339370061863) (lf 31339370061863)) (node (lf 8486466157489704943750) (lf 8633941019886220738618) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 58830516477995) (lf 7305793440084505690132) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187979) (lf 94560953106443) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 117653515960360) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1026938369496236104) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 882787996645490710) (lf 2007251) (lf 2007251))) (node (node (lf 466967) (lf 100064886849590) (lf 466967) (lf 466967)) (node (lf 9076653868811560468630) (lf 1116987273641361452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 1103490773510832196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 7231871364596804927524) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 1053954470104891403) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 117653516124212) (lf 12819325087) (lf 12819325087)) (node (lf 14765719712) (lf 7453376395475658784780) (lf 14765719712) (lf 14765719712)) (node (lf 3473723) (lf 7969903260431649685546) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 8412580074508629049372) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 954868679756546112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 972858889681436692) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456909) (lf 119856096297000) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 102259413696552) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252525640) (lf 9150548943038434689100) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7986798679) (lf 7969714100451206758426) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897477251082) (lf 102263910105146) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 66524279119913) (lf 8412580083304722071596) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 7305577262904345001996) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 7453340379872779288612) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1035945568885194763) (lf 1335331) (lf 1335331)) (node (lf 106115624206496) (lf 1053959967663112244) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007331) (lf 7305586274501646270484) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7969885249331675054128) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 7896161312436369653788) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 8412670166292385923136) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 6493992586751244533782) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 963864884028997643) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 128649974579240) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916739) (lf 9150612001129799385178) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 7453376403172240179226) (lf 16711884985) (lf 16711884985))) (node (node (lf 18143888236557) (lf 105562444988480) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 9150548925446248644652) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 6789095450437302304780) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 7453277330577507614758) (lf 3260711) (lf 3260711))) (node (node (lf 55528357437477) (lf 1117021359509012586) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 8412580088802280210486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 7231844334202947633172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 7674755362948341383224) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 7674755369545411149892) (lf 155659)) (node (lf 10847144912192706764834) (lf 819740897712701468) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 56630687899719) (lf 9150539923744552026166) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 6789194534027151147028) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 918828887084204072) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 981896874993221704) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906513073) (lf 7453313350578433622038) (lf 15906513073) (lf 15906513073))) (node (node (lf 5838725143) (lf 119852807651339) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669463) (lf 1117018059967332392) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 1103492970118201376) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326211) (lf 7674728328156437577760) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489035404) (lf 125353654517832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11732412989545260630046) (lf 1053944574500094004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832803997) (lf 6789149493632830849036) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 909818390502785062) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 7822239228152575868956) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852103) (lf 981886979388538938) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 882786897133862932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695889) (lf 9328558120) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 136347495333928) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1026940568519524424) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 891795195900248086) (lf 2023603) (lf 2023603))) (node (node (lf 729109) (lf 963870385144250422) (lf 729109) (lf 729109)) (node (lf 3825655861) (lf 7822239236948668891180) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 134703462727750) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 6789167521225479897124) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 963886874261880843) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 128649974579252) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7969903243938975268876) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 7969822198936891752496) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 918820090991411228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1035933474257174592) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 7231817313704694988822) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027202705) (lf 128652189450280) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 918839882200645672) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 9150621000632472748108) (lf 14027448525) (lf 14027448525)) (node (lf 16712130775) (lf 6789149501329412243482) (lf 16712130775) (lf 16712130775))) (node (node (lf 102814874558611) (lf 963872584167505978) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 918828887084433452) (lf 8120705081) (lf 8120705081)) (node (lf 5973401673) (lf 666609716973174796) (lf 5973401673) (lf 5973401673)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 1035947767908483083) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 1117018059967332404) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 675621314274443284) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7969930285327948841008) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155211) (lf 85770966990876) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 8634031075386093895708) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495237412451287052) (lf 8043744292016778559552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943791) (lf 7453223278585886048278) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946329107) (lf 1035922479140667403) (lf 1946329107) (lf 1946329107)) (node (lf 34638441930791) (lf 1026932871938015272) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 9150639029324633423974) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 909811793433018394) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635348) (lf 954868683447631936) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 9150638997438796218412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 7969687071156861091852) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 7305739406784581795878) (lf 3195179) (lf 3195179))) (node (node (lf 88253503491431971867082756) (lf 85765396955164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 918834384642572342) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780391) (lf 720657310548230164) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342673) (lf 936849883871707192) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 7674755370644922777670) (lf 548883)) (node (lf 819750800901554310) (lf 918820090991247388) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504451858498) (lf 9150566945342316298294) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9076870067985174806694) (lf 7969786154746709934100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980976582794) (lf 981870490002604060) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 1053936877918584872) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 1117004865827602504) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974931) (lf 8781478923887937257494) (lf 974931) (lf 974931))) (node (node (lf 118209782210711) (lf 128649974415371) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 837764092583641132) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 1103490771497566246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 7674737335355692335136) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 128652189450312) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 963875879145439284) (lf 12953575611) (lf 12953575611)) (node (lf 1576312102422495262) (lf 7453277316283856453644) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3522869) (lf 7453313361573549899818) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 9150404801462079504412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973286981) (lf 1116994970222919738) (lf 5973286981) (lf 5973286981)) (node (lf 130307900137643) (lf 891794096388620308) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302663) (lf 102263909990440) (lf 1302663) (lf 1302663)) (node (lf 1369121227842879528) (lf 954863182198259752) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16040730831) (lf 1035953265466703944) (lf 16040730831) (lf 16040730831)) (node (lf 1108019663920054450) (lf 8781559988681230073878) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10330573028833030750228) (lf 1026920779927552054) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 66524816023607) (lf 8633895976193365557292) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 5903624713299868942348) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 7453277329477995986980) (lf 3162391) (lf 3162391))) (node (node (lf 1297071879269629980) (lf 1035944469373550603) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4362592305) (lf 1117004865827602484) (lf 4362592305) (lf 4362592305)) (node (lf 6913024067) (lf 5903633724897170210836) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 7453340386469849055280) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1026906483658915868) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 7896125303430559924288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941677) (lf 7969687076654419230742) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 819749699509993516) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1035933474257109032) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 9150566961834990714964) (lf 14027432081) (lf 14027432081)) (node (lf 2023607) (lf 7453250302382673575962) (lf 2023607) (lf 2023607))) (node (node (lf 120409073868947) (lf 1026922978950807610) (lf 120409073868947) (lf 120409073868947)) (node (lf 136352328261814) (lf 1026915279751938092) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 7231799293808627335180) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 8781559996377811468324) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 1117012562409111563) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 837769591081353270) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 7231817312605183361044) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 7453367412465659838520) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155085) (lf 85765396856843) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 9150548916650155622428) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 9150548936441364922432) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958063) (lf 7305658333195195957270) (lf 1958063) (lf 1958063))) (node (node (lf 46732801187861) (lf 1116987274916986924) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 981901273039798312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1103475377126588436) (lf 1744981) (lf 1744981)) (node (lf 16510730430) (lf 6789149504627947126816) (lf 16510730430) (lf 16510730430))) (node (node (lf 88521223397525) (lf 1053947873035026443) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 918834384642424884) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960977617050) (lf 7305631306099873546252) (lf 120960977617050) (lf 120960977617050)) (node (lf 3326251) (lf 828753597209968678) (lf 3326251) (lf 3326251))) (node (node (lf 1026915284114751620) (lf 85766739132444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 1026920777310076982) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 7305649324896429572116) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473749) (lf 7674728344649111994430) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 936857580453101638) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1026906483658752028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963883583311200390) (lf 9150639002936354357302) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2040037) (lf 7674674278363839266836) (lf 2040037) (lf 2040037))) (node (node (lf 385055) (lf 1053928081825431563) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 105557411659816) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 1035944469373550664) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7305793441184017317910) (lf 679987) (lf 679987))) (node (node (lf 963870386419851398) (lf 837769595577647158) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925158) (lf 954857684640104492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 1103490772168654896) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 909815091967901728) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 963882479772155980) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1053947873035026484) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832836769) (lf 7969822179145682452492) (lf 14832836769) (lf 14832836769)) (node (lf 3522871) (lf 7453367404769078444074) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3260783) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 864776895194464284) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 8043744288718243676218) (lf 50033081294923) (lf 50033081294923)) (node (lf 129207851638955) (lf 909808494898135060) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 112159246352424) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 1035927976698888232) (lf 12953460911) (lf 12953460911)) (node (lf 1071971074416656582) (lf 1117019159478976584) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023543) (lf 6789122479731647971354) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 1116992772206690358) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953542185) (lf 7527136367765052981292) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 6493920523659648335884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 7453313358275015016484) (lf 3326231) (lf 3326231))) (node (node (lf 10805813393) (lf 1117009265149542484) (lf 10805813393) (lf 10805813393)) (node (lf 106115691323553) (lf 1035944469373550644) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 6493929535256949604372) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 7674728336952530599984) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598021) (lf 3506553) (lf 598021) (lf 598021)) (node (lf 11068262641749675245580) (lf 7822338307344378200092) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 8633995066380284166208) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 6789122477532624715798) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 94567328710700) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 116553870278696) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7969822186842263846938) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 1053944576715079738) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16644571321) (lf 9150503889449974857772) (lf 16644571321) (lf 16644571321)) (node (lf 16711885015) (lf 7969669056758351577100) (lf 16711885015) (lf 16711885015)) (node (lf 3227941) (lf 7453250308979743342630) (lf 3227941) (lf 3227941))) (node (node (lf 15235113123) (lf 1053967664244621323) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 7527136373262611120182) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 7969687075554907602964) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 7453376419664914595896) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9887797112474035109892) (lf 837755296490422283) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1062946280693907596) (lf 9150611967044938924060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849485) (lf 9150566950839874437184) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 7305676347593705472022) (lf 1958125) (lf 1958125))) (node (node (lf 954848892909928580) (lf 105557411659787) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 1117009263874179112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1531270608053633044) (lf 1103492969312894996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991297) (lf 7969786161343779700768) (lf 991297) (lf 991297))) (node (node (lf 88521223348365) (lf 112159514787912) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816283967642) (lf 1026920777309929524) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810651) (lf 6272631652368769122316) (lf 1810651) (lf 1810651)) (node (lf 3506477) (lf 7453367402570055188518) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 1116978477548240924) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 7822338321638029361206) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 6494001592850987663380) (lf 16577847527) (lf 16577847527)) (node (lf 3408215) (lf 7969903271426765963326) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7969885260326791331908) (lf 155653)) (node (lf 56628540137507) (lf 7822194192156302082076) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 8043735279319965663286) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 7674593213570546450452) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 918820090991050763) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 837764092583575592) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301325) (lf 9150639008433912496192) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040730801) (lf 7969786155846221561878) (lf 16040730801) (lf 16040730801))) (node (node (lf 1237015) (lf 116557561364532) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1117010363385823272) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 1103500666028621846) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 7453340377673756033056) (lf 3252619) (lf 3252619))) (node (node (lf 990879889489084564) (lf 119855827861576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96111964126363120197550110) (lf 102259413696564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810637) (lf 7674584201973245181964) (lf 1810637) (lf 1810637)) (node (lf 3260721) (lf 7969885243834116915238) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335431) (lf 3408231) (lf 936859779476357194) (lf 1335431)) (node (lf 3288670247) (lf 7084369465202851627036) (lf 3288670247) (lf 3288670247)) (node (lf 44535120453701) (lf 918836583665827898) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 7453367392674450538516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187975) (lf 94567328481320) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 125351036878888) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1035945568885194824) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7453376400973216923670) (lf 2007219) (lf 2007219))) (node (node (lf 729111) (lf 918834388870463542) (lf 729111) (lf 729111)) (node (lf 1515577) (lf 6863008545114027376684) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1103500669115629636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221))) (node (node (lf 12819112095) (lf 1053954472319729740) (lf 12819112095) (lf 12819112095)) (node (lf 12819292335) (lf 119852807815220) (lf 12819292335) (lf 12819292335)) (node (lf 14765654176) (lf 7674737324360576057356) (lf 14765654176) (lf 14765654176)) (node (lf 3506491) (lf 909820589526040618) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8486367050803601473564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385855918090) (lf 963875879145504832) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 5903651740395191353366) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 125351036780555) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 954865381221548072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 184723389923404) (lf 9150566957436944203852) (lf 184723389923404) (lf 184723389923404)) (node (lf 7986798647) (lf 6272631660065350516762) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 918836587893719098) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 8486367059599694495788) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 7453151215494289850380) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 7305793448880598712356) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 1117010364392734806) (lf 2617548835) (lf 2617548835)) (node (lf 869299194036617376) (lf 1117010363385823284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442819) (lf 7453160227091591118868) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 7674755358550294872112) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 8043735265026314502172) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 8486457142587358347328) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943847) (lf 6789140491931134230550) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013756563) (lf 963864887586111532) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 136347495497768) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 9150639022727563657306) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 7969885237237047148570) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944730714125) (lf 918839882200645643) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 9150566939844758159404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 7231817308207136849932) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 7969786164642314584102) (lf 3309863) (lf 3309863))) (node (node (lf 55528894308389) (lf 1117021358502264843) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7305631310497920057364) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 7969903268128231079992) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 7969930296323065118788) (lf 286731)) (node (lf 10847144912193109426215) (lf 837755296490618908) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 56630151012419) (lf 8634040096878999814198) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941351) (lf 7305703368091958116372) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 6346382602072256233604) (lf 963856087935844363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 954857684640038952) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132676) (lf 1026932871938015304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1712305) (lf 7674674279463350894614) (lf 1712305) (lf 1712305))) (node (node (lf 5838921751) (lf 119856096297012) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841239) (lf 1117019159478976552) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 1103475378200330276) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 7969876233336327274528) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 126452897726536) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 105557948629044) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 7453232280287582666764) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 8781559997477323096102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 7896026204447548293148) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1026922976333332538) (lf 5436416071) (lf 5436416071)) (node (lf 13355938164155175485482) (lf 7453376399873705295892) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302667) (lf 100064618266664) (lf 1302667) (lf 1302667)) (node (lf 26941189365801) (lf 864791188308672552) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 1035947767908483144) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7674755344256643710998) (lf 1859795) (lf 1859795))) (node (node (lf 466977) (lf 981884780365135883) (lf 466977) (lf 466977)) (node (lf 66524279136309) (lf 7896026213243641315372) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 1103500669920936016) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 7453250307880231714852) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 981901273039798283) (lf 1318945) (lf 1318945)) (node (lf 35738356228145) (lf 136347495497780) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 909804096851623948) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 8781478938181588418608) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 954848888547246108) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 1053947873035092032) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726061) (lf 7305604289999667413014) (lf 15906726061) (lf 15906726061))) (node (node (lf 936845490254913676) (lf 136348502523944) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3959873587) (lf 954868679756480552) (lf 3959873587) (lf 3959873587)) (node (lf 1712335) (lf 9150639015030982262860) (lf 1712335) (lf 1712335)) (node (lf 16712130743) (lf 7453232287984164061210) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407060603027) (lf 981886979388424203) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639529) (lf 954857684640268332) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 8781316788803793485836) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 7969885242734605287460) (lf 3391773) (lf 3391773))) (node (node (lf 11476967587) (lf 1053962166686400523) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 1053968763756265524) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 6125012668180596998164) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490121) (lf 7453340390867895566392) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1269899) (lf 85771235426332) (lf 1269899) (lf 1269899)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 8412679173491640680512) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958119) (lf 7969732112650693017622) (lf 1958119) (lf 1958119))) (node (node (lf 3557007381) (lf 1053936877918584843) (lf 3557007381) (lf 3557007381)) (node (lf 34638441930775) (lf 1035940071326973992) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1103463281961631756) (lf 14698569923) (lf 14698569923)) (node (lf 16376496348) (lf 8781559990880253329434) (lf 16376496348) (lf 16376496348))) (node (node (lf 1279039888305635340) (lf 981890277923356683) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911276715) (lf 837769590141796404) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 693631314737446924) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 7453313359374526644262) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565667) (lf 819740897712603164) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 954863182198407222) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 6125057704176870785044) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 1071957873766678584) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 7969903275824812474438) (lf 548899)) (node (lf 1035923583015338118) (lf 954848888547082268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504854519879) (lf 8634103147273783115830) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1892581) (lf 7231952420594004721684) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 1026906483658555403) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 8707854107422429315212) (lf 963886874261880904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 7305766419586253045782) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 136348502523956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 864785690750517292) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002017000365523092) (lf 1103492970520854566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7969885240535582031904) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 136348502523976) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 981890277923356724) (lf 12953575607) (lf 12953575607)) (node (lf 1576312102422429726) (lf 7305739392490930634764) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3359031) (lf 8781478934883053535274) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973352521) (lf 9150503897146556252218) (lf 5973352521) (lf 5973352521)) (node (lf 131407411962059) (lf 8781541973183208931348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 105562176487464) (lf 1433735) (lf 1433735)) (node (lf 1369129474381430824) (lf 963870381587218472) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 13893198023) (lf 1053967664244621384) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 7969930271034297679894) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 1053942377423388726) (lf 1269787) (lf 1269787)) (node (lf 3825655849) (lf 9150404810258172526636) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270019068102) (lf 6051198665889813790732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227927) (lf 7969786163542802956324) (lf 3227927) (lf 3227927))) (node (node (lf 10805829789) (lf 1053958868151468043) (lf 10805829789) (lf 10805829789)) (node (lf 11806208975238511067168) (lf 963886874261880884) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 6913024035) (lf 6051207677487115059220) (lf 6913024035) (lf 6913024035)) (node (lf 3522881) (lf 7674701315354766327856) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1035913683047874588) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 8043699256020504772672) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906676941) (lf 693636812295585814) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 837764098019508268) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1053947873035026472) (lf 12282388643) (lf 12282388643)) (node (lf 1712273) (lf 8634103163766457532500) (lf 1712273) (lf 1712273)) (node (lf 16577781975) (lf 7453277323980437848090) (lf 16577781975) (lf 16577781975))) (node (node (lf 6862900449933387776138) (lf 1035930175722176523) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136352328261814) (lf 1035922479140896812) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901705) (lf 7305586270103599759372) (lf 8120901705) (lf 8120901705)) (node (lf 3522845) (lf 7969930278730879074340) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 1117012563684425818) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 7822257256844736544822) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 7305604288900155785236) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342667) (lf 7674728341350577111096) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42333143932933) (lf 85771235524636) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739076749) (lf 8486484144393913319452) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 8412697187890150195264) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943847) (lf 7453232285785140805654) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525670547) (lf 100064618266676) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855654) (lf 1026937269984591912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531272257522516036) (lf 1103483073708097556) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2015422) (lf 7453232291282698944544) (lf 2015422) (lf 2015422))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155454634) (lf 954863182198259764) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960977551514) (lf 7453205258689818394636) (lf 120960977551514) (lf 120960977551514)) (node (lf 3375405) (lf 8781478932684030279718) (lf 3375405) (lf 3375405))) (node (node (lf 125355399856260) (lf 954848888546983964) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026937276964839618) (lf 1035927976699035702) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911075) (lf 7453223277486374420500) (lf 16040911075) (lf 16040911075)) (node (lf 3490133) (lf 7453376422963449479230) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8781587036667273412678) (lf 1204357)) (node (lf 26940786663461) (lf 1035913683047710748) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035941177349128326) (lf 864793387868880954) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644882660) (lf 7305766418486741418004) (lf 16644882660) (lf 16644882660))) (node (node (lf 647199) (lf 1053928084040663068) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 4832264232) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1053958868151468104) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 7453367393773962166294) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 864791193073483830) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 963864884029063212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 1103492971191943216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 936836689732173856) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 981896878281670732) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 1116998268757737524) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832771233) (lf 8781478918390379118604) (lf 14832771233) (lf 14832771233)) (node (lf 3359035) (lf 7453376411968333201450) (lf 3359035) (lf 3359035)))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 129204361732267) (lf 7527136358968959959068) (lf 129204361732267) (lf 129204361732267)) (node (lf 50032947060803) (lf 9150611983537613340730) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071986469458690250) (lf 8781559987581718446100) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 112159514787880) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 1053942375476805672) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 1117021358502264904) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 7231844337501482516506) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 1116992772475125814) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543157) (lf 7822284272944942678060) (lf 4362543157) (lf 4362543157)) (node (lf 1108004270018969750) (lf 6789068428839538032652) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3408153) (lf 7674674287159932289060) (lf 3408153) (lf 3408153))) (node (node (lf 12953329821) (lf 981902372551442443) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 1053958868151468084) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 6789077440436839301140) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 7969876242132420296752) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598057) (lf 3539321) (lf 598057) (lf 598057)) (node (lf 1351106279510458380) (lf 8486421093999130017820) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 9150503900445091135552) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 7305631311597431685142) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 918828887084204043) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 117653516124200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107619411) (lf 9150639019429028773972) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264353848) (lf 828747000140202010) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 8043618172539877081226) (lf 1116994970222805003) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 8634031084182186917932) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 6051225687487578062860) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 6789194543922755797030) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 1117018059967332363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 7822284278442500816950) (lf 15235342531) (lf 15235342531)) (node (lf 15906676901) (lf 6051252713483388846100) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 7674737348549831868472) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9887797121270128132100) (lf 837755301926486044) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062944631225090188) (lf 8634112140179386712092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 8486529200181396406336) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960209) (lf 7453250300183650320406) (lf 16040960209) (lf 16040960209))) (node (node (lf 116558702747794) (lf 105562444922932) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015777091763) (lf 981902372551442472) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522401300) (lf 1103473178237517846) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162371) (lf 7231952427191074488352) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 116557292929096) (lf 121506840682645) (lf 121506840682645)) (node (lf 855786745484361882) (lf 1035927976698888244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 6493992581253686394892) (lf 14832853205) (lf 14832853205)) (node (lf 3522861) (lf 7674728331454972461094) (lf 3522861) (lf 3522861))) (node (node (lf 56627600613411) (lf 774704901304713244) (lf 56627600613411) (lf 56627600613411)) (node (lf 8412670172895966150788) (lf 8412634131997808754742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 6789149498030877360148) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 909831584642318398) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 891820484667686980) (lf 286725)) (node (lf 10846928735012546469922) (lf 8633850931400998748188) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 47834058006599) (lf 8486457137089800208438) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 7969741118750436147220) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 918820095219302428) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 864785690750451752) (lf 4228259887) (lf 4228259887)) (node (lf 130306155323533) (lf 954875276826345544) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941713) (lf 7231952421693516349462) (lf 1941713) (lf 1941713))) (node (node (lf 3691175955) (lf 117653515960331) (lf 3691175955) (lf 3691175955)) (node (lf 101717107859607) (lf 1053962166686400552) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237829) (lf 1103472078994309146) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 7305793446681575456800) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084556) (lf 119856096297032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732417495893935505438) (lf 954865381221548084) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810589) (lf 7969732107153134878732) (lf 1810589) (lf 1810589)) (node (lf 3309873) (lf 7674755353052736733222) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3424615) (lf 972888576495386698) (lf 1597575)) (node (lf 3825541159) (lf 819740898920677404) (lf 3825541159) (lf 3825541159)) (node (lf 48933166964805) (lf 954865381221662778) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 7674728321559367811092) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302673) (lf 9060122664) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 126450682724392) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 1053959967663112264) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7674737329858134196246) (lf 2023651) (lf 2023651))) (node (node (lf 270357) (lf 954863182198259723) (lf 270357) (lf 270357)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511405016791359471638) (lf 1103496271203270726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 7453232293481722200100) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1117004865827602443) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 125351037042740) (lf 12819292319) (lf 12819292319)) (node (lf 14497218720) (lf 7969885229540465754124) (lf 14497218720) (lf 14497218720)) (node (lf 3522875) (lf 8781559999676346351658) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695816810634) (lf 8633941003393546321948) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385788735498) (lf 981890277923422272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941739) (lf 6272586621870053474326) (lf 1941739) (lf 1941739))) (node (node (lf 11879587985) (lf 126453166161960) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 963872580610506792) (lf 1466419) (lf 1466419)) (node (lf 184723389923400) (lf 8486529206778466173004) (lf 184723389923400) (lf 184723389923400)) (node (lf 7986667575) (lf 6789140494130157486106) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008792731) (lf 954865381221548043) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 8633941012189639344172) (lf 4362543145) (lf 4362543145)) (node (lf 5973401685) (lf 7674512144379207122956) (lf 5973401685) (lf 5973401685)) (node (lf 3293467) (lf 7674728330355460833316) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 1117010363385823243) (lf 2885984291) (lf 2885984291)) (node (lf 106115221553312) (lf 1117012562409111604) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442787) (lf 7674521155976508391444) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 7969903263730184568880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 9060024331) (lf 352267) (lf 352267)) (node (lf 130304007577771) (lf 8412670146501176623132) (lf 130304007577771) (lf 130304007577771)) (node (lf 12248998395249496195084) (lf 8634031095177303195712) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958123) (lf 7231862349700968775702) (lf 1958123) (lf 1958123))) (node (node (lf 14161240211) (lf 981879286095626284) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 954875276826345512) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698602707) (lf 9150621013826612281444) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 7674755346455666966554) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 954868683179196480) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 8486529189186280128556) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 7305604284502109274124) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326247) (lf 7010591501604692099110) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 1117021359777448042) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8633941017687197483062) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365607) (lf 7453205263087864905748) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260753) (lf 909828286107435064) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3277151) (lf 936856480941473860) (lf 548875)) (node (lf 10847144912193109418018) (lf 864776894657495068) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027664488512367419458) (lf 9150548930943806783542) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407143297191) (lf 7453277320681902964756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 963856091493089308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 963864884028997672) (lf 7449468971) (lf 7449468971)) (node (lf 8117504253868195217548) (lf 1035940071326974024) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723101360) (lf 7969822184643240591382) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10256777044239291965458) (lf 125351036878859) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 100617327796375) (lf 1117021358502264872) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406084) (lf 1103483074781839396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 882793494203629600) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 126450682888203) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 918839882200645684) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909938767) (lf 6789167508031340363788) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473717) (lf 7969930279830390702118) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8486322014807327686684) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1035930175722291258) (lf 5973286983) (lf 5973286983)) (node (lf 131407546245347) (lf 7674737328758622568468) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433739) (lf 100059182333963) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 100060390408232) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448523) (lf 1053962166686400584) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7969903249436533407766) (lf 1859763) (lf 1859763))) (node (node (lf 729121) (lf 981884783653765174) (lf 729121) (lf 729121)) (node (lf 35737953558569) (lf 8043600165833586163756) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 5534689831825006821388) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 6789194542823244169252) (lf 3293455) (lf 3293455))) (node (node (lf 2214846493) (lf 981901276328181844) (lf 2214846493) (lf 2214846493)) (node (lf 35738356228129) (lf 1035940071326974004) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 8781559983183671934988) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 7231979457584931782704) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 963856087936204828) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314800843) (lf 1116998268757803072) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941733) (lf 7453178242589612261398) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 136347495235595) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 963875879145439272) (lf 3959840803) (lf 3959840803)) (node (lf 1712333) (lf 9150548947436481200212) (lf 1712333) (lf 1712333)) (node (lf 2023655) (lf 747682206847385626) (lf 2023655) (lf 2023655))) (node (node (lf 120409073885339) (lf 981886982677020730) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184567) (lf 963864884029227052) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 5682272791614206427148) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 7674755351953225105444) (lf 3440925) (lf 3440925))) (node (node (lf 12013838499) (lf 1053962168901124186) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1117019159478976564) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 6272586620770541846548) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162443) (lf 7969849224932702535736) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1400971) (lf 774704900767711243) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 8043744272225569259548) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 8486466149786613104704) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 6494001593950499291158) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704491029) (lf 1116987274648551468) (lf 5704491029) (lf 5704491029)) (node (lf 31339772698647) (lf 1117004865827602472) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1103475376589717516) (lf 14698569875) (lf 14698569875)) (node (lf 16577847487) (lf 7453223284083444187168) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279038238836817932) (lf 1026926274868150283) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 864791188308672564) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 6272613637970259607564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260715) (lf 7674674288259443916838) (lf 3260715) (lf 3260715))) (node (node (lf 94569074278532) (lf 837755296490520604) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926090784102505085681668) (lf 963870381587365942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 6493992585651732906004) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 7305793463174249873470) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375461) (lf 909835982688829510) (lf 9518817198302440800260)) (node (lf 1035927981061849222) (lf 963856087936040988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504854511682) (lf 9150611981338590085174) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16711999717) (lf 7305739396888977145876) (lf 16711999717) (lf 16711999717))) (node (node (lf 385035) (lf 1026906486276390940) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 100059182432296) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898083468) (lf 981901273039798344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 7453340372176197894166) (lf 811091) (lf 811091))) (node (node (lf 963857191810515078) (lf 136347495333899) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968320663) (lf 94562832252972) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834291348) (lf 1103500667102363686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293449) (lf 7674755349754201849888) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 136347495497739) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 1026926274868150324) (lf 12953575599) (lf 12953575599)) (node (lf 1576312102153994270) (lf 7453313345080875483148) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3408183) (lf 7453340383171314171946) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3539307) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 837755297430192156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12101460473106039095364) (lf 8634031091878768312378) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411962027) (lf 7674755343157132083220) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 105557411561483) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 981884780365135912) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 1117018059967332424) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 6125039693076896153626) (lf 2007269) (lf 2007269))) (node (node (lf 32437673631771) (lf 1053942375476805643) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136297) (lf 837764093523214380) (lf 66524279136297) (lf 66524279136297)) (node (lf 972895731106496662) (lf 6124985642184786214924) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277079) (lf 7231952429390097743908) (lf 3277079) (lf 3277079))) (node (node (lf 12953329823) (lf 1117009264881107028) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389105) (lf 981901273039798324) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 6124994653782087483412) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 855780692532379696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 1053928081825792028) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058123378647646346) (lf 8412634137495366893632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676909) (lf 6125039690877872898070) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 864785690750451723) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1116998268757737512) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7231952423892539605018) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 1035930178205564986) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16644513974) (lf 1053936877918814252) (lf 16644513974) (lf 16644513974)) (node (lf 14564384981) (lf 7453160222693544607756) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 6789167522324991524902) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 1035953265466703883) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8633913996089433210934) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 7453178241490100633620) (lf 15369789637) (lf 15369789637)) (node (lf 3391821) (lf 7969876246530466807864) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217805837) (lf 819740897712504843) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 9150566931048665137180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871749) (lf 8486484164185122619456) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 7969741119849947774998) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670533) (lf 100064886702132) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 1035944469373550632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522515988) (lf 1103489670777962516) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1949886) (lf 7453250305681208459296) (lf 1949886) (lf 1949886))) (node (node (lf 121506840682651) (lf 1116998268757737483) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466155454618) (lf 963870381587218484) (lf 104466155454618) (lf 104466155454618)) (node (lf 990912328639266970) (lf 7969714092754625363980) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440941) (lf 7453340380972290916390) (lf 3440941) (lf 3440941))) (node (node (lf 1026915284114751620) (lf 963856087935942684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 1053942375476953142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007367) (lf 7674584206371291693076) (lf 15504007367) (lf 15504007367)) (node (lf 3539285) (lf 7674737351848366751806) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 972886377472131142) (lf 1335429)) (node (lf 31338833174565) (lf 1053928081825628188) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 7822284280641524072506) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 7453340371076686266388) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 1116978477548142603) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 112155286732840) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1117009263874179144) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7674728322658879438870) (lf 2023669) (lf 2023669))) (node (node (lf 188437) (lf 864791188308672523) (lf 188437) (lf 188437)) (node (lf 9076626847213796245654) (lf 1026915279751774252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 1103492971728814136) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 6494001601647080685604) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 1026932871938015243) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 112155286896692) (lf 12819325111) (lf 12819325111)) (node (lf 14564335777) (lf 7453340366678639755276) (lf 14564335777) (lf 14564335777)) (node (lf 3391803) (lf 7674737340853250474026) (lf 3391803) (lf 3391803)))) (node (node (node (lf 565253) (lf 3309935) (lf 565253) (lf 565253)) (node (lf 129204227498147) (lf 7822284264148849655836) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 9150639005135377612858) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 7969930269934786052116) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 117656804573224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1116992771199516712) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 8634031101774372962380) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 864793387331960843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023605) (lf 7896071249239915102252) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108003719927611542) (lf 7010429357724455305228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162395) (lf 7969822192339821985828) (lf 3162395) (lf 3162395))) (node (node (lf 12953329809) (lf 981902375839809622) (lf 12953329809) (lf 12953329809)) (node (lf 106115624272048) (lf 1117009263874179124) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 7010438369321756573716) (lf 15772475619) (lf 15772475619)) (node (lf 3342661) (lf 7453376415266868084784) (lf 3342661) (lf 3342661)))) (node (node (node (lf 145140367032324) (lf 3187075) (lf 145140367032324) (lf 145140367032324)) (node (lf 1351104630041640972) (lf 8633995046589074866204) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 7896161332227578953792) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648378493627121710) (lf 7453205264187376533526) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10403111059) (lf 918828891312324652) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 119852807815208) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 9150566962934502342742) (lf 14430150867) (lf 14430150867)) (node (lf 16712130777) (lf 7453340374375221149722) (lf 16712130777) (lf 16712130777))) (node (node (lf 1286173) (lf 1116994971498381370) (lf 1286173) (lf 1286173)) (node (lf 34638576115755) (lf 9150539918246993887276) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354006221012) (lf 6125012663782550487052) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211559) (lf 7010555472807673069606) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 1053968763756265483) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 7896071254737473241142) (lf 14161633475) (lf 14161633475)) (node (lf 15369543845) (lf 6272613642368306118676) (lf 15369543845) (lf 15369543845)) (node (lf 3539277) (lf 891813887597920312) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95117487743109) (lf 864776894657298443) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693858444) (lf 9150638988642703196188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301381) (lf 8634103152771341254720) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960177) (lf 6789194535126662774806) (lf 16040960177) (lf 16040960177))) (node (node (lf 116558232961156) (lf 9060286516) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 1026938369496236072) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530437) (lf 1103489670912180246) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 7305739403486046912544) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 116557561364552) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 1053942375476805684) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 6789140486433576091660) (lf 14832853197) (lf 14832853197)) (node (lf 3178801) (lf 7969876236634862157862) (lf 3178801) (lf 3178801))) (node (node (lf 30239724216359) (lf 6715389547731715719196) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964839556) (lf 8633995060882726027318) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 7231871355800711905300) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 8781560010671462629438) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 8781541999571487998020) (lf 548869)) (node (lf 10847144907794660253730) (lf 9150359765465805717532) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 56630151028807) (lf 8634031089679745056822) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 7453250299084138692628) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 954848888546885643) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 94562832187432) (lf 7449485359) (lf 7449485359)) (node (lf 121509793800333) (lf 963882476215304264) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941681) (lf 7305739397988488773654) (lf 1941681) (lf 1941681))) (node (node (lf 3691241495) (lf 117657073008692) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 1117012562409111592) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237781) (lf 1103492969715548186) (lf 121510599237781) (lf 121510599237781)) (node (lf 3318163) (lf 7453367399271520305184) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 125353386082376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893667069982) (lf 963872580610506804) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832804045) (lf 8781388846397831544844) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 7969903258232626429990) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3457383) (lf 8781623067663315697738) (lf 1204363)) (node (lf 3288670245) (lf 7527091322972686172188) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 963872580610621498) (lf 4899528773) (lf 4899528773)) (node (lf 1630363545428901930) (lf 7969876226739257507860) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 3489988619) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 128649974415400) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1117010363385823304) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7969885235038023893014) (lf 2023635) (lf 2023635))) (node (node (lf 466965) (lf 954863185889493046) (lf 466965) (lf 466965)) (node (lf 31339772813353) (lf 819749695013699628) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748119) (lf 1103500669249847366) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 7969741127546529169444) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 1117004867103031372) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 126450682888244) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120960776274080) (lf 7674755338759085572108) (lf 120960776274080) (lf 120960776274080)) (node (lf 3162431) (lf 7453313364872084783152) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 9150449837458353291292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416455883) (lf 1026926274868215872) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726117) (lf 6789095455934860443670) (lf 15906726117) (lf 15906726117))) (node (node (lf 14027071633) (lf 128651921014824) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 105557948629032) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 9150611993433217990732) (lf 14027448525) (lf 14027448525)) (node (lf 2040055) (lf 7453223280784909303834) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 954865384912748602) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023593) (lf 9150449846254446313516) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 7453376408669798318116) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 1026940568519524363) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 1053967664244621364) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 7969669061156398088212) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 909823888060923952) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 126452897726475) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 8486457122796149047324) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 9150539929242110165056) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040943823) (lf 7305649325995941199894) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 963882476215304232) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 9150639028225121796196) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 7969903251635556663322) (lf 2007261) (lf 2007261))) (node (node (lf 10477894764999764770828) (lf 954868679756480523) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414164371814563866) (lf 9150611975841031946284) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 7453178237092054122508) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 7231952430489609371686) (lf 3162411) (lf 3162411))) (node (node (lf 55528894275589) (lf 774704900767809564) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 9150449851752004452406) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 7969714097152671875092) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293521) (lf 7969930289725995352120) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 972885277960503364) (lf 286739)) (node (lf 127005338427555) (lf 85766739230748) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736546106405347394) (lf 8634058111277509328950) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 135805189808295) (lf 7674638249566820237332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 981870486713761803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1035922479140667432) (lf 4228243495) (lf 4228243495)) (node (lf 8707800064226900869260) (lf 1053954470104891464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 828744801116946454) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 126450682724363) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 819749693805723692) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 1103483074916057126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 7453376406470775062560) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 128651921014856) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 954868679756480564) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913148743045081579550) (lf 7453250294686092181516) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506485) (lf 7453277332776530870314) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 8633895967397272535068) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416069) (lf 1053944574500208698) (lf 5436416069) (lf 5436416069)) (node (lf 131407546245323) (lf 7969885233938512265236) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695883) (lf 100064886702120) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681343016) (lf 918834384642424872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027448519) (lf 1117012562409111624) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 909809594409762838) (lf 1728691) (lf 1728691))) (node (node (lf 729145) (lf 1026920777309929483) (lf 729145) (lf 729145)) (node (lf 4362543159) (lf 8412535047308448284716) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 5682263784414951669772) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 4362346525) (lf 1026937269984591883) (lf 4362346525) (lf 4362346525)) (node (lf 35738356162593) (lf 1053954470104891444) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 5682272796012252938260) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 7305766433879904206896) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 981870486714122268) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 7822338327135587500096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 7674539171474529533974) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 94561490010123) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 1026926274868150312) (lf 3959840787) (lf 3959840787)) (node (lf 14027432081) (lf 8634058127770183745620) (lf 14027432081) (lf 14027432081)) (node (lf 2023639) (lf 6789167515727921758234) (lf 2023639) (lf 2023639))) (node (node (lf 120409073901723) (lf 1026922976333217803) (lf 120409073901723) (lf 120409073901723)) (node (lf 12886417590) (lf 981879282807144492) (lf 12886417590) (lf 12886417590)) (node (lf 5973385289) (lf 6789077436038792790028) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 7969903257133114802212) (lf 3473693) (lf 3473693))) (node (node (lf 15235063971) (lf 1117012563415990362) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1117021358502264884) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 6789095454835348815892) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 7305793459875714990136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1663115) (lf 774704907143184412) (lf 1663115) (lf 1663115)) (node (lf 130304007577765) (lf 8634040082585348653084) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 8634040102376557953088) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958095) (lf 6789149499130388987926) (lf 1958095) (lf 1958095))) (node (node (lf 5704687637) (lf 1116987273641295883) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 963886874261880872) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1103492968776024076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2015470) (lf 7969732118148251156512) (lf 2015470) (lf 2015470))) (node (node (lf 1279039888305586188) (lf 1035933474257109003) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 100060390408244) (lf 105015911211163) (lf 105015911211163)) (node (lf 120960977617098) (lf 7231844329804901122060) (lf 120960977617098) (lf 120960977617098)) (node (lf 3309867) (lf 7969822193439333613606) (lf 3309867) (lf 3309867))) (node (node (lf 125355869642914) (lf 864776894657396764) (lf 125355869642914) (lf 125355869642914)) (node (lf 97926681079912863791333380) (lf 981884780365283382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 7231862348601457147924) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424597) (lf 7453367415764194721854) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 7969930297422576746566) (lf 1106053)) (node (lf 1035927981531652230) (lf 981870486713958428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023044291) (lf 8634112154473037873206) (lf 127008023044291) (lf 127008023044291)) (node (lf 2040039) (lf 7453313349478921994260) (lf 2040039) (lf 2040039))) (node (node (lf 647179) (lf 1035913683047514123) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 102258474123304) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 1026937269984591944) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7969849206241004863510) (lf 811059) (lf 811059))) (node (node (lf 963870385950048390) (lf 136348770959412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 918828887084269612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1103492970789290026) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 7969903254934091546656) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 963882476215304203) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 1035933474257109044) (lf 12953575583) (lf 12953575583)) (node (lf 14832836817) (lf 7674674273965792755724) (lf 14832836817) (lf 14832836817)) (node (lf 3424567) (lf 7305793452179133595690) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3162479) (lf 106501) (lf 106501)) (node (lf 90068884532267569981440010) (lf 8043618171436002656284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 9150539925943575281722) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 7969903248337021779988) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 9060286504) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1026920777309929512) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 1053968763756265544) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 6272613645666841002010) (lf 2007253) (lf 2007253))) (node (node (lf 32437539397651) (lf 1053942377691824182) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120639543) (lf 864785691287486508) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068054) (lf 6272559594774731063308) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293463) (lf 7305739405685070168100) (lf 3293463) (lf 3293463))) (node (node (lf 106113677893777) (lf 1117009263874179083) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389089) (lf 1026937269984591924) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 6272568606372032331796) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 7305793455477668479024) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458404) (lf 1116978477548503068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478159274122) (lf 8486421113790339317824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906480301) (lf 6493974572352735019030) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 94567060275244) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 112155286896680) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 8634112170965712289876) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 7453313352777456877594) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618172539944263818) (lf 1053944574500093963) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136352328261814) (lf 1116987273641525292) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043093) (lf 7674521151578461880332) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277089) (lf 7231889380094826070054) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 1053967666190827620) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 864791188845625398) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 7674539170375017906196) (lf 15369789605) (lf 15369789605)) (node (lf 3440973) (lf 8781532985775163473976) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9887652997285959254020) (lf 819740903416971292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062946280693907620) (lf 8634103132980131954716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 8634058116775067467840) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 6789167513528898502678) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771907383428) (lf 105562176487476) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104703966975552176150) (lf 1053958868151468072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544182333624451366932) (lf 1103490770289606676) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16510730430) (lf 7453277327278972731424) (lf 16510730430) (lf 16510730430))) (node (node (lf 86322065875085) (lf 112159246352456) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155389082) (lf 981884780365135924) (lf 104466155389082) (lf 104466155389082)) (node (lf 120410617757850) (lf 6125057699778824273932) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))) (node (node (lf 125355869642884) (lf 1035913683047612444) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878448541828) (lf 1116992771199664182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007335) (lf 7969732111551181389844) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 7674755366246876266558) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 8781623065464292442182) (lf 1597573)) (node (lf 2751782949) (lf 1116978477548339228) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865442438) (lf 8412580091001303466042) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076604459) (lf 7969849205141493235732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1216014783430770698) (lf 1116978478823964700) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 12819226795) (lf 116553870114856) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 981902372551442504) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7969876227838769135638) (lf 2007267) (lf 2007267))) (node (node (lf 270359) (lf 100064618414134) (lf 270359) (lf 270359)) (node (lf 9076653869361651826838) (lf 1053936877918650412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907527) (lf 1103492972131467326) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260685) (lf 6789149506826970382372) (lf 3260685) (lf 3260685))) (node (node (lf 10805829787) (lf 1035940071326973963) (lf 10805829787) (lf 10805829787)) (node (lf 12819325103) (lf 116553870278708) (lf 12819325103) (lf 12819325103)) (node (lf 14765719760) (lf 7305793435686459179020) (lf 14765719760) (lf 14765719760)) (node (lf 3440955) (lf 7674755355251759988778) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 7896071240443822080028) (lf 129205167038635) (lf 129205167038635)) (node (lf 99739700883462732043010058) (lf 918839882200711232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 936830092662407188) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715085) (lf 119855827861544) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 864793387331960872) (lf 11879686289) (lf 11879686289)) (node (lf 1513254010252525640) (lf 9150539935839179931724) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8121147447) (lf 7453205266386399789082) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 102263641669690) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639465) (lf 8043645201829859950636) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 8781478931584518651940) (lf 3195163) (lf 3195163))) (node (node (lf 864779649745649808) (lf 1026938369496236043) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115624272032) (lf 981902372551442484) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 7231799298206673846292) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7674737344151785357360) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 1351106279510409228) (lf 9150503880653881835548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 8043735284817523802176) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 7969714098252183502870) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013723795) (lf 954857688331354156) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 125351037042728) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698586323) (lf 9150639020528540401750) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 7674728324857902694426) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143888236565) (lf 105562176553024) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8634040091381441675308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 7305703377987562766374) (lf 3227943) (lf 3227943))) (node (node (lf 29140078370853) (lf 1117019159478976523) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 6789122476433113088020) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 8781541992974418231352) (lf 3178833) (lf 3178833)))) (node (node (node (lf 112709673787525) (lf 85770967253020) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 94561490010152) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9150611986836148224064) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958097) (lf 7305703369191469744150) (lf 1958097) (lf 1958097))) (node (node (lf 954848892909928580) (lf 9328721972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 1035945568885194792) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530389) (lf 1103490770423824406) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195139) (lf 7453313356075991760928) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 117656804573256) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356244535) (lf 1116992771199516724) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 7305649320498383061004) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 7453376409769309945894) (lf 3211569) (lf 3211569))) (node (node (lf 56628003282983) (lf 7084324429206577840156) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7305658332095684329492) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 7453376426261984362564) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p34366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43b28d2d1ad234946ce0a191b1a26e08da8d2d1a5181e46be33286f4a35b46b476582ef1c9946b6031819523563d847ac8e731b160a141af80d3049e050c11a9137a26e1d0a8d5c063051e0bbc7408e7b1aaa088c1af81c7049e442c11b51a9901e1eba8d3cf8f07563e428d2c57723471a9c37942eba34239cc1758f6aa3430bbc1748e888fa71ec43e9473d90ba1cf28cfc06104a6010403b519d83920a948c8c0552321466e0d080bca22b445411b504180da4102893c09f224e20328ccc49d013d1cae395809ea32f057409e5195819212bc05e51938e1601ea8c8c5fd0425463e3df870ea1c3027c8708724a31b019c3839168a31705740df516380aa458a8c4c5ed230f21144115161879a45823b1c763013d461614490caa3071f043e7c85f0f9d460603682950179114e0378452a2ff027c392885d0e1e017400281f6a2fb0afc05e517b877606fa8bcc0070819115e0378456a2ef015414b80bca2eb10bc25f5171832a018c8b8517387620aba8b8c0d305de43ba8b7c03700f545b604f872d22d7203c41e865ea2d312641e691678856103a394c729013d4346868809e8e531ca48b2d10d00b9458e300841e8e5f1cbc04f51618c3e11128afc725013d453e04f83af229d457621584c483ef07dc1035153a2a6027a422c861108a1a6a8adc04d01ed456615e83c0a2af44343c05155875e0aca3b1c7630415454e39587ad90761eb28a8c09f229f1c9442e877d0565453612582c2a1b3005404f90d90dfd452e407876ea2930f041ac5147831e41428a0c19500c645023ddc84d0f7545160e58278a287035486647c98f621f228a0c383027a1ebc4078744a17342e488e470b8e16027a89fc1cb03d944f6393809ea1b70d7c04f90db0279414624e809f098a414439250e9839243a2861c0d500a6430a89dd10d0e3908c61af8230a2730194118478990c21e223cec8610f3944de41d876ca26b1b841ac51338fd21ec4391513180ee44be3b7880f0e4144b6060826d058544ae52286f914f944a603480c104da440a534c0eb01de29a2893c83b0e554496370835490032184400485390aa214a891c72d013d1fb643087eca2430b24170506985920d923b3c76720d20aba876c1c721da432a88fc1bb0781447616482dea23702fc8625119896202f288bc1392211433602981a9219944261649108a22b027c86c8768a22721743b35111838e17ac106510f909a1d7a886c84d0e2543be04f90ef0219442616f90af06c91e6e431879a8e37442438d510b8ed2442687a82b08f131e2416f510790be1c6a863d0c7056144162e690918d36424440a51038092022a880c065038e43f4876c2330eba43ae42f87688ec743b43af475b83760f12385c72510ba1c62383c7c9013e1c2c39746fd8eb61d8c37e87070e1e1f1c87547c38e52027a381c09f0e4a1ca437e87030e1e1f0c875d0eb00b943fe42687c2a1fb071c10350fb82f206fa87cc3cd0a42105287bc077055e1c6c87ac85f0efd43ce03784ad017943c64268732a1df1ccc876c84d0e511e163838784a1d7001c20750c580d205e4862473190ba1cc2874c2a300aa0c0410850e790761d0a869d0d30eb5439642e875aa1c7217c39f50e18dfa437e3ef84c08f7f21743df50dd813e436e39f90d990be1c9a868d0d10e59055e0358156a1af029416150d581aa044a39ac73510761d82869c85d0e1d42464318842a06340c4848882ea1a30814867c7070ec520b6430882ca19b0c0c08941f78ec6027c383872c83df07bc00e81f682b701ac0ad50cb838e08120adc0dd02b5432615790c7813e1df442e8724a18b011c04550c38352044a860c50901f942fe00f803103d942f6035815a8f3319ac378470d8e1a1e62857d0af0f3507560e981d50d6142ee09c8168a173214485bc8610f1142d636586b3069a1b8a859c1cf006542c602481f08f27218c3c950af90c61e1a856c4d909e942ae2be86eaa153042c17a4847908e1a6a853c4d10d1942963a687ef90aa1fba3ffc7ff10c61d22851c6c70de142861da83b70d1a1ba437085a6a13f201c40987a2a13b1fac84dc8630ffd426606282c2a12f1a7437550958376169a849c69b1006424642a8846a11f1fac3fbc8630fed42361ba837705ae090a845d0810d61422617090878e9a1e2e42a878aa10b0b0415c80bca10719e43755081805a00bc2e340838b16020c0dc8184a0ff0a7c120507d853a090a83dc5870ca60fc424545418a8241e626b84f2a0ef006c01783f4a0eb07340e58378a0e70dd41bc806d03960a7c121507187220dd2837c0d901ed14ee1eb853aa0db01bc25983d708ad41ae06a80f6a0d321743be47a790ba1e9a833c05708361b4c20c506590761cd2831c41b20c317d42ff86b0839f07340e786b0a0bf015c2598418a0bb160c248505b8d4a1aac29b480b90ba202a82cc0d501f1415e2c18494a0ab195c37550538d661b1c371505190ba1f7a29dc06f0966113a29ac53b0d4e14d2827c59b0dd5412603783d120914136257904b80ae0f3c20d504988d612b42275047895e1062822c6570d42410e2c586eaa0830a84122503f83a2090281ec43d0c4d40ee428881790c2205a81cc6a1206f195c81ac5830dd540ce21e8568a06316b434d502f81ca0552816c4e109c600ca815c2cb06fe0d8a814c1d1053a086221ac4090869) (ReplayFast.packedGroup 6 0x49c0948f911f4214ac2968f9b0d623e8c253809f0dc2175c392835703e221741d4824b0efa0aba201c223032a018c01c80d1050a04a47d0852b1f363e8c1c0c4a7013e07dc392872710ba217c38786ff00ba100c00a40e9a3a20684142805300ca102c6ea8ecb1ace00e40e38223049e08cc3b587690ede213442f880f0ebe1dfc39090cb055e01dc0748381022600bc8e4440ba3a206841428053032a0d7c8e98113050a01941af81c7046e1da442f87270ed621343af8701032a00bc06691b10446027c87e84970bc647540b18039002a102c20d8da0a3ab178c24b8d43006e0054205841b1c55474e0328d8b1c02093c0688163046a44dc09e51d18342435602990d48e7f1cb439f8ed31ec23e3c031819506be0a3c0e382370ed21dbc42f880f0e4e1d148608ef7013e455470680d500a6045c7e384a71f7a14ac8d3c12d1f89455603180d102be04f2860c0530342044c00d80cd01be03541bd8b888e7f1cb439f8ed11eb2018c0ca8223234e3bd409290c11c0d170e2e18032a183035402383af050a014c0898117014a04b47d09155007a43047cc51bb8c921baa8d3c1a11eb2014c089811901aa381c8dd83a9234e04a47d0855906ad46ee0d080530226035470380390036046405f8223032a018c1429155232f04a47d0515580d214ac7cd8fa3094e027c864872504962174047870f00ba10ac2138f9f09023e628a7c713109a1e0415947778f1a1d0e42087768e7f1cb43a180530e7e071c8aa8ebf044604946ea80d50226045c77480a501aa011c0c78065050a01a48cb817f2376217c3b482330496023c07e914f09ba341c24e84a71dca3b84240852b0a1946ee393809f094e04b4770852b1dcd465e02380f6a2ab071c032828500a606541af82370ed61da4426885f0e261d7c393877f232e455406a81170446027c87e85e323760ebc78c9199094e3c54787852b209a3c5c78391cb807a10c402e51bb850a0aca8cbc28500ca071c1af82370ed2217c393876b109a1d7c3898701032a03448d8815f044600e404f90fd002a017424b85e3078e100c20d8f0ea2ab0a1403281c706be08dc3b4885f0efe379411191548e7f019414280531d963bcc0ca835f075e049470080d5022602948dd885f0e7e1da411b9103001e465a3a1c72d0e86071c0d0828500a6044c016801b005e033406f80d506f62e246ea91cb239f067477451cb9a0e40dc0be80390446071c05f8065050a01a402991c90466092c126808f23963b1a8e6c485209d47260e380650ed61da4426885f0e021c4c3af8727002a017487e809f0806178c24b841b1dc12e2605f806906be46c40ae808d0116195c2c186eb0d6e1a7c67c864114d22e223a1c72d1d960d7c0ca81a1017e0a1402981130232033406a8e01239200e40d08065075206fc0ae813d0e821d0c426883b0e261db411a82ad00ba04a47c3852b0b3a3dfc2158f84a393033400d802d06be065468980bf00ca0a1403491c9044e3c9481b815d02fa04f43a1883b0eda08d4125808f239707c432986eaa393033400d835f032a344c0328285206e057409e873f10be1dfc1595037817e01a404690370115471e02981a10225471603180cd01aa04f40b18e0ca387195c13b51c1819a03548d891bfa37e05840af8d42a37f35cc0b18de4800701941af82370ede203c39091b1000601da8dec285075e0aba8c5c2330ed21dbc42f880f0efe1c8415780770752462a8d8c065032a0d7c8d8813ca1eb43d43b45131a26208d2862c65709151eae12581ec8e5b1cb43d58f751f623b747ca8e950506018c0e38193023e048c08e8f031ff2387405f90c4a37317741fb51b3806200bc0fa907b01fd46b63ef84c2a18b43141258ffb04661da442f8727233216747fb50ed80c646ca3d5c72d0f563d847ac8ecb1ce60a14032835f032a034c8d6813d21da3bcc1d7815f1c0246e43b4885f23771ea41c251b9808e01941428237046a07040e2824b03da3c92876c15d00ca0a1405f91031f121da442f872721d9440e0328069046e08d40e2824b22063c928d6c35f00ca0a143a1883b0eda08dc11a81c1038a092c792804903d94696069819506be019414291a502863e2439bc58d021a1cdc8a9d1a9071116362c6915307114696032874310761db411a811f023a092c779911b1c011eae396828f0f560bbc7268e7b00c606541af81c7046e1da442f8727234a3aba8d5c06302ba05e409e80d11b85469604f919909563aac33f8eb08f570a3c3d58ed31da239341118065038e047c8658ebf0ebe04744268dd50ed6446c12582328f570a3c03181950f5601a473d8d17023e3bd405f8123023a3e847038179008e446c04686570f5f1664375472da35a1cb43d78f611eb23b2c7398d8b050a01941af8195006e093c11a87690ede217c40787270e4201dc0b08ef31f1243b614291991f0a048c2ce8f868f5f0bbc8d58e4c8e5b46b487691ad234a018c0ca872d1ec23d646c5828506be093c39982348843015c210472d851e0654031872d0f570d7c0e382370e671da442f87a907111cb673d872d02423e4437986c706a51cb61d48fa301a60a3c0ca8063070e1eac3d7884d101e1ccc396810d0b1a027a8dbc17b236b141c08051ad9eea3ec476e8f951b3a0a0c03181c70446093c8858232a1db3b2c7698d671da20a3c1118061049e)) (q (ReplayFast.packedGroup 6 0x448c08684970a2e01743828405078e10647cd504781aa456a7d8cd91038e0a0c200800305ce3ec46b3824f04661dac111902fa21e46127d8c1c705063ec43b5910f044608127d8c23704660d7c1278d9c88033644001840105ce1cce7d88ed3032a3e3c1af828b0807071c39944019b22000c2018ed11f2a018c0ca84011dea049470382e7023e39ec0238f95075e088c68b828300d204b40958fa11f223e8c81782050382070c79590471f36129c864824b107940be1d787610f5a0e1a200c283044640bc7ca819500c6345c17384851c0e034420081c31e5604a48318fa0a0df417c3b150639a2e012405f905f0e5e1fa4863824b011e11648e684c31f3d417e2ce8fa3093a3e7a814c4970bc6101c7cd86ff8a56107a200cd17090a381c01c8223050608143ae90cf0e2a448c24b812900ba1bfc7d083c7080240a47cd502f9a2e39ec08e8e07090b011c24244039b220a0c00182e700ca071c201902f1dba3c0c111811f031a04948c28e951c3a1d7486790eb224608cc1268f41008e347c034812d1ff23fec2538ff3208e04ac7e5504781aa014c18482ff01fa13fc35881cf07b600ca817c223205d40fe11b90eb0f5140be0e3828305ce46143ae876121d61eb411b835f1d7e0ebc0c783869e631b5c18c4403838e019414182e71e623b7411191850eba433c88790eb0e2a08cc125911b1c3a034401c86ff00ba04740948e951ff240bc20187c2a05f0f1c24b84011fe640a629584189e630b9c11180bf038e019414191850eba443c875823704660d7c125824d1d8e01240478f31239e1f0a798cd07239a3b9424e8ee88e671ccc11b431f81a2215218bc3170d520c7a6c8c00305ce3b2c7ba8f591ec20d7c14581951b22362c1278733046936467658f75032a3d64145835f1ec2000c1738069234a39cc0298f311de60ebc1c181250f523804875804701aa08dc11a81c1001e0714125803322823c940ae91030126030c6c84f319d96469473981a1032a0d7c8148f3102f23802798cecb06be06548d28e7303423cc4814c0bf051606fc88183a90eda1eb41c14f319d9603440ca828b06be057409e91530e891cde0ce87368e030a043804d91803e46ca431c06121ed2186030919290bf015c831485d8942463242ac28b236108c60328230909b1274262484b80ce4582424c28f22e1211e25190f89087015c8ca48418936459a41fc06122dd20f602681ec90770134080413d80c604f203dc06100f508ce0328232827f018c09f414380c6050a03bc06100ed110603384408283018c0a0443f80ce10fa221c067088501e60308078846f019411b444580ce111211ac065046920de42a8846904b215441247fb90aa1fea3cbc8550f2d206642a88188fab21843ea474b90c21d2a3acc84d0eb1204e42e915e8df7217437d47cd90ba20da3dac85d0f991ece3da87b28f4b1ed43d247918f6a1e423bdc7b50ef51d4e3da8752900f204c40347fd90261ff23f9c8130fe51f6e40987da8f97204c3e5475190261d42418c8411061209e42088268fb321043ec481b9082206a384c8630e1120ae431882a9043218c41047b18f6220fa408c7b110211fa63d887e88f7b1ec43de480f901e20f2406c83b10191d5e41d87568dff217c37f47b990be1ee234dc84b0d351dfe424869a8e13210c34d40158e120052382c70500291bfe37f80148df71bec00a476f86be065414583828ed312bc8b1476780da41f23afc06d20fd1cfe026906e8e5b015c823444f80de113a049c0690125023e034808e84230154108445180de114222ac06f08a9086602a8218842b015410a421380aa084a10bc055042d09260368248848301b4120424380da090a122c06d04891c9e036903e848f01b4123450f8d6e143a20dc0570835044e02981128233014c08c411b80a6046a046c0690119022e034808a812301a4048411780a6045a08ac0530229178635a85e08a2b1adc28a45118d6e1442286c6b70a19144e35b85128dc71acc371472580d640ba0aac06b02a9054e035815282b301ac0ac441d80ae107220fc057083d106602b84188e430f5c82f471380aa40a2242c179206d03a624286ea813f0a9c88c40038e5a000c7ba8fb101d23c0c76e818d1f2a018c092809f1c391c063b38232813f035468f8053022e3fec04f824b049a3d0409687211ff1027e11181c7050608cc880876b0ed2178c426885f0e261c9c04f9199094e3fdc7f9904d0a563fbc8e58ff881d3474470e8edd1f6206847ca8053023203a4201c1971ff503a601c822301a2071c031828302523fe42958ff307023fea001c72d0e7e03a47698d1b1ec23e3c6c88063032a0a3c1af81c7046e1dbc4078745238a471c77b816122aa000c706824b04a23cc439091a681d30a1407484031d96359c7688ebf0446018412781c7046643d48de4403850a018c20187011a2e363c77a8223006e0ebc0b0812521ee381c12582531e5604b47d08721809a03540298113022e02ac29585270a5a03f40e7850903ea00cc2dc83e08e030654031828500a60d7c0e391c1046e045c3b4885f0e4e1dfc04f82230e02093c15847019ae636ac09684a71b52102e2958da08807018c1428f591de6362c1af8161006e093c89840e981d23b447ac8223032a018c68b91d11c0e0684142805302260464016801b01c2037c20181c31e56) (ReplayFast.packedGroup 6 0x459c6a18da700720474094805d1aaa36a421583030816046282cc1c721ca444c6d0c205046e0b9c1ad83a6870308d402280030702068c0e3828100ca3c5482c8d95025e04846d48d5523a203541738115230a14ac6d590cf22aa368282cc1c700ca450c6aa8193024636a42ce8da71b561274891872b219e2034102810b0b293c5e24e8daa870301140e3800303463c5411a83811a113c561408065049e00dc8c54d099a86049c6ca4cf9805a006c0f6438183460edc82c4235808a071c1408065000608d41c08de522be3bfc8a18d091cba030c0c981231e2a3c5c89282e7230a433c67c9122a2bf01940e383811bca04bc0908f171cba06a406a8113022a0b9c2958f19230a3c3c0cb9137a19e454a684c235000601941408045038e0e046f280471a1244dc0bf9197049609340478eed0dd6194c0f75137808e3424045808d04e6470a81bc6e106a50e060688039023a049c0948e5d1dfe3c5c18181a9023214ac7878f19032e0e027e8c13d226e08da7a3c35b027909ce024907b011a040413985870dd5347678a8cf9893a3c6211ac045038e019400181a3017e3d1c8af80bf0502019411a8127025234747f191931e72012481b817d0b3a3f847f286eb032e127413990f71026023c8ca8fd0846b02fc14080651c2e33e409782351c6e37cc024903702fa167471a8e390dd6065c24e827321ee204c0478e23232b1f7c22c91749e8f02fc0d1828100ca0edc0df858502f23d1c39991c5009246528e2c0bf007204740948d011d5a16747558eaf0dd6065c24e90f71d361f0c2179164a32b02fc67c8dc3024638dc2ce8e350dd6465422c8cf9032638e4375849d0912204c71187df22e947060c9913d1e9f127471c4f47834602fc1db81bf02f2071c1408f470e1e43948898205046608dc173824d06b637cc1d3811d02520a9c7348f4f023214b43774f47834602fc1db81bf02f2071c7a3859d238204a48c98f4e9e8f471401c811d025201748e49197085609347348f4f1e8e0c0c2958118a393464c7a651c5838e47068c68df2a36712dc82551b18e121e1a8d6c2e7069d469e0e3828100ca369c7f0824f0466469c3804235838e0a0412682350466469e197902fa05e1daa8d2c2a70ddd1cce1818732a333204c8d65197838e36428cac273011d464e0e3918d849a36428b9c3c9081d45c61db834ea2df34743754d739ae6459e1278d90a2c70b9c1025161896e02f28afd11b02f2092c38083a9037d36461408d90a2ab065c8a9c4a72245454668080e91d55453e2ee83f88ffb1ff43bf46df8dbe0d52022c0451de6000c8a7812b1ed5453e0928e012286047c7395131879e0fda87cc0c30902023a83dc047020203dc0458093005a030c83d81f4a1eb01040e2871b80ee44bc11943d58c9609e211ac065049a071438040458502000c0228d8b049e0f541158f6b076e08d48a18e7306b21b840918f86846b0edc6c58037034638040b180770e32444c11a835b0e360e9c0539059837e218e2c281868e370c0c08e8e7287ab362c12781a3050201941ea8e0102c600fc03b8719024e04740948f6b1ce63e1c18181190a563e247bf8197094e204a1eacd8b0e363dac01b90f51e4a013412781a31a26218c1d490f90142028c0638f85024239cc06a91d1022a0c4c1ea815d00ee1c74886805d025e10ac7c3852b1efd0f5606a804d0e7e416426e85810aaa073c358850d07aa00ca885c49d1f1143e601b81bf02ba01dc38e910d00ba04bc0908f871ce6167406a81151f0a14ac2158f7e90c700dc127828110c6057409781211f0e39cc06a90590aaa045238dcd8b21ea3c9412781a305020edc8a18e73006e43e405480c702463e1c38d8f851b16456c41d802f0b0214242aa8f79091a10647c4842f08c23dfc2908c86a1f300dc12782810e3606fa87ac24f050207146c8d10b0465011687a8d91008a000a1e9c3d507a61ac287bc04904e6432e244808e808b43dc7b590f91c0201148655103832e12743e15101832e204a87ccd13090943de6898303090a39cc08e8e00a1eb089c865cf25009202fc689903702fa1bac139907d8c9e023a6c8cd131b2241f40938f6aa0ff12243754d918006344c6c8907d890a38026c8c3b7034604747398733a19a046406f8379074e0a9c200c6cf0ddd0b7613986ea808b0a041268045038a0b7411981e90eb21daa001c00305ce3644200873288070a2c1af81950805418e375824b1f63176c0f74705809a1cfc8358320863f058c18f4401880236443828fb11f2a363c77a83af1da205848378f2b023e049473d8e0701aa0134831506f8506086c3b0506381ee40a607e858903091d86020825310c51c166c88223000636447d88ed108023e546c787610e091eae79881148ec300dc0ca806305061eac3ae90cf220e1c54891805d20523cac3b08079097a3e7c7d184ab0cfe3e92814d0e50efa0a0c12991728f570a0c1738205041607040e18f2b0ec20ec401b828310c6092c3d5883d1c0d1eae0ca80630506454401b8283229e017481491968ec305740b190471c0d1c167ca8e7b04460b9c03181950506048c7d0906f05ce0a0c0ca806301a604747038037080a070c795804d02463e840e087ab0bc600dc17387050e37057438d80768e0b456c41d802f20be155420e90ef1f4614847cd4405840a1d8486790650e2a))) (q (q (ReplayFast.packedGroup 6 0x4a47b58e731f0e0eec0d0917b02ba16747c28f89032e127486d87331ee9436e032828b21b54456032828b06be44528fec583091547de6ca822523ed47e61e983f4a183071c70e91f91c2d40be0e3835f218208dc173902ea3f712bc20d50fb834643ea8fbc1c706be47dc6ca421d9be6087470b51f986be47de174902f046d47d633786eea3e70a6406283b9058547c626c8564a3df411c02680d501fa16240d091d1022a0c2426e86eb039e09bc41e4f6181823d828f6c15d02c23bd4062917aa1a7434c10251eb8d163e7a6d6c5fb0835369e34586811b4e127c6d651e9893a204a8f3c0270225475e02981a901793d4610f80c10512071c032912d0586092c345868104663d348eb8f50a3cb00b407b51dd8d9e1bca8dfd1bf23ba35540b08e5ca3c71c5c3f484c4a3c31a1c37551dd82ba411c6c081611dd9465e8cb91d090c7218c8bd4d95a3ba36528bdc1a122f50c7e6aa831f1b85477e3248640a3bb0c7c70b51db8cea1bba8ecc4ab093a3bac3418ee4a3af43ac24f913ca3ab191437551d383520ed439951c3a38644f28cdd19b05851c063228700a39b06a414c83b506060e9a8e5c6452393199431f51c5831a064c72e4da18512071c03287c32246443c8a58da0a3870b0c875919b849608ca8cbc2e70711464e14d82c2a31b014c8cd5153832a064c74a5151832a06347815137816e06fa892c6890dd543d613786eaa0f71a248274fc78abe050a175c3a907761dbc17391d105d53d8689480491ec13b4e76982c28e7b0d7c145873d22263f1400782369f8b0d7c0ca813c9f7b0b441bc4fa78d163e127c7c38f01793d86136808f1def193c8214ed384e21baa740c3c90819383633380bc81d3145c08a40458c9e1baa001c00301d201147b08ed31f1e3e9c1448063044a04ac0978121024e3bdc7e28e811c1a068c8e880d505ce04548c28fc70a56433c0cb91531f7912163d8865a813f06a4029809e846b178c20d4221822a00bc20c404581d2000c0228283046a345c7688f9100c60884095812f0242049c77a8fa11cf6381c0d1848523a203546c782e706260c2c08a80370a4e14ac7d186b11f36065c25391231026433c387820500ba070c2138f2b1f3201342eb8509204f0f4c1fc47018b6e1902205c6450c8108d6022828301d201940e38235049e08cc3b5910f08163b5c1108701065e461211ac04501d2102c6b38ed70442409c0958234a04f341c24281271ba9102e205818d00ca011414180e90006088c092812d0256047c7f18e171d1206a406a8113022a0b9c2958fe5230a44dc7ec5009a012412c8084d91a04e12ac81240e9800603a47b08d9120f5418e12890f49b233e3c76983b720c638348a18e8102463642831c1a300c60a24094811d1f8a3a0418181190a2e14ac7e38fbd032e129c395880d0b29364689a8fc48e3700dc38d40e981d2000c02282831b2245447688d67038e418c0b2803f224945468a88125023e381c8a18e7aa2a30a0c0e3918d006e45428c6c1251a86450c08f8d54a2f3118403c51638b0e143a8a8c161224b093c38d4d91808a03a48928ed11ace071c12782231b214496022828301d2000c2058ef5076e088c78b8e7b0606450c7038129206e3e8278bc063032604740918e071f4216746c780371f3e3c5c409870f00ba10bc2158f991f36013c1e7850907ea440e1fc865320b9346e26b91b0808b3b2c0228f5881d3000c0748d1b20f73bdc092811f1c1a450c7404d1b9a3609cc2428e81023a38322efc6850dd503a600180e91a2e177c70391431cf6121408f8ef48bbf177c0928ef48bbf09cc08e8e7a84e70edc0d1873281d3440c11182730186440c89285df1a0e04946ea804701d2465a2efc2730186449425d91030006177c0239143023e465c125808b011e05fc8a845df831a030c0e3828100ca01a4092812d023e38dc6e18053060606a408c852b1c7238ac25381f70bd6027c71d4273a206088c13980bf000608d48bc8273017e08d48818003038e0a048c98047228604b408f8d011d563ab48c68e692386092c83d817f0bbe3a6c01e842f00ba1c3c37090e522c60d522efc50901fa00b40fa85df0dd5470e0e3828100ca08cc380876b0752443c8d3c2050dc246961738350a32b07d401883f6a3270634052828100ca464c092812d023e38dc6e18303023214ac28b8e2b093610ac8b3c8130e5e1c3c3e49166846b08d475f5193824a38d2139d1030446000c892827322f30494831cdd52286047c7264273a24a440c00181c700ca45e48a1812d023e340475686e1231a39a4139835902fe0ea48318700a3171b842ae5179831a0a040328125025a047c71a8e371b860c0c0d481191ae6145c29588130e5e38ac38787c90856459e8bc805ca2ab1acc3755125800608d46838ebf03460edc2428dd50e6604747265103808a3b2a82cc52102193c5e24e8fa29b571e9434d40e98496022c047817f01d135ce7a78e349a1346941d3440b808a088c11a4381879e108211ac045038e08d46b98235008a000c1c080a7018e071c140840b1a12469c8b380651b2a04846aa91d105ce46146d58da9a21e440a684c40b038e0a041db914322ce068c0e380651b4e35540c98d0906b60e9c1739185219e3c5c8914d0980ca08dc8758f172279102e0e3840b22ce3422205c1a3038e0a041db90590e1e) (ReplayFast.packedGroup 6 0x1b0c17a81170f2a145c295858f1fe615842f388448bd3016c2624403838e44542018d1d05ce04b408b85e90a561c6c24e84a720211c6e811849b202917a6810849d204917968a881c70bca44542f4811f0d022e22382c6030c121ac22f4c1c705120d7c11b876d0f5a215472e45e59e06047c74a42eb8d16071c2f482eb23a645442f291151ae6049468e45e98bd2049c0928efe8bd337940958e168bcb38740928f0285d70bac72e81251b850bae08e811f1bc900d63168289000600d41758dd50e0a179406280b70346068476e8e4d1dd247642f44705851201941dc83bb1dba3b5c112812f02420ba47738e4d230a03540d090cf022a3ba48e7852b2246129c77045e98512071c03281992385179668380c5037e05740bc817b04de359c8318ec685d70314093811d02523b5c7268ee7077606842ce8ee51dd20bac3998edc85d7127414481c700ca0674891872b2296203c406823704660d7412582eb23263baa175c19d0cc217ac2f285e90b26165426d87fd0a4900d6001868b000618b401a80c50512071c17582990772068c0df817902f61c1438d8d0100a603548e8811506160c4c377859f0a4e155407e801d0032007c02680bd23e609ec33a86770caa1b942e386b09a2719f43754d0183463a241128f751d5e065c6d0471b818a0ee40d181bf02ba0a640c980d302423f448b7835b074e1b4433e86ee8e0b00d406283b9034606fc0bd817902ba0a6414481c700ca450c68081932386068c1dc8299018a06fc01a817902ba0a240e3871a85d70bac0628289038e019438280b70316068468f8ff71a263fea6cad14b2335347e14481c706be445411b876d0f5a3dd442ac2ef07111c160628289037e05740bc817b10aa347c137870490ab031414481c706be065488a8855046e034c3b687ad1b2a0a6c38dc2c304961c6c6d34d019aaa3404831826f1cd13656144919717133aac24f8eb085d70a240e3806507760bac7fb8fcb044a048474a91d105ce3fec6d491848e6f031488d8179008e09c40468101063f161c10ec6b70dd500d606280350e6e39cc0d0821d077206fc2cd8ed2843b1cdc73981a1063e00d40628289038e3b2c1af8195222a08dc24b876d21ce2e2410e8ef323ed2e260e3828906be08dc3b687ad032a0ea45c4838305d2365239bc03507761cdc0d1859d0e6638dc08e81291d5938de6e181231c6d1cde1dd80c5038e1cdc0df8e3b0b3638e603481868e6f062c0d08737023a04a42ce8eac8e6f0a240e380651c3a370c39b8e389c77087406281bf108605742ce8e3b1c3a38e47158195094e445210ec0c5016e0a6c0df815d0b3a087471dc0d1025221547fc421d9c3a38ec71c81950956445201ac0c5006a08741dc81a3037e1614769c1871ce60a6403491d7092e3b4c0cb8fe5024e38e2769c2991ea23682739c31f1d12049c6e1421d806a0a240e38ecb23ee071c14480351d960d7c11b876d21ce065418f80c51712087405b81a11efe46ac894421d806a3b2c5c481c705120d7c11b876d21ce065488a8497063e03140df8ef302ba39cc42a804901a208748604b89838e0a241af82370eda1eb40ca83a907060ddc17382e92342385c0d0811301a2006c5c44ecb9f96049c70e431f8242047470b4035818a0eec01a81a3037e16140c380c5077600d40d18299037e1614139912d063e3404769431f8346064c08e8e351be6087c7a78da0806b031414481c7006a0c7c70e811d10c63a5218fc0c506be08dc8758ecb10c60c7a765c065023a470471a4035877603147c3801b006a01240258ecb1fee38747a08fef023a087c2178e9500ba0684089870f05ce43948c24ecb8512071c1af81951efe08dc05b876b0eda06fc88790e702ba3b2c09e91ab01a240bc10f8df29f0f0eec0628289038e39cc8968f7f1c3a347c08e8e9522f605f4375827120f93dfe14481c706be065488a8237092e1dac3b6910f21ce3b2c77981a11eeb3aac24e8eae9de701a40df80bd00a646aa765c11d05de37cc10f91849ce7031403280b7053606fc0be83771ce63fdc68f8ffd093e1bac7fd8271032e023c409845909121f7c8ba8fee9ce7065488a8b8901a238d424f8e3a9c031624375473786be034c177873721d9367636886ee84df1bac1378fb085d70d7c81f82ea9a2712748e147059b3a418c7a0462d8006344c765862d1de604ac092812d023e3dac7008f871ce603548a18f751f121c1424b84a71efe14ac08b841906130bfc1848f2587b60f6435847059de6063488a800f038a436c792815d225246fa316c00323fe38043828f6b025e04847c38e7301aa068408a852b1efe18b42158fa68c5b1c147b5812f1f0e0484739800323fe380406a8f89034204542958f7f094e3b2c0cb852723a21b5c28b80c51a26362c7ba83b9061606fc35885850ab21bac377862d19760d246254d8b80ca0a2c88a872f00261cf63e4840c8e0b000c7d380031d9647fc70092011b1600dc1dd80c51a261c1414c81a3037e16140ae86eb0e7a3c9413782c28e7b418c146867d1f151c169008d8b0776344c7ba910b1e4a01341a783590d961c140ae873d0e3201dc03c824b08c220f47bc802d039e140c07e510b832a07148859114a4030eec0628d13223605e487d827104da06fc7ba904f1e4a3e240c58f85038a127488a51ff818a3b2c0688127023a)) (q (ReplayFast.packedGroup 6 0x3ba62598ee89f0f069c1b7829f074d3dfe1b7875e9eeb09c4060808e9ec30e2c16883729eb316ac2e64f51904220527a7c8170b993d062d591049e5716043754f178b021432781c4e50ae13bfe06b815281f7040400d80fa9deb42940b64ef389be1432775c55b1da53ba61eb841a9dcf172c772c819105d3b8617186970ba10ff632586ea87e70fcc00f83fc9dbb1e4416f4ed38af6137c2874ed18fda205c2e5869509e53b2e26f85129d7f13742884e7b89ba143a734c82b0ee537561f885e09ad742bc89049df847e0de24eec7ef0f3d27262db863a938306ec1df49b18afa11242b7499f8afe25be0a6857091d3018c0338d9509b2200c3f784f4912f16ec2dc803290cf137c2b746278d4e15ba232c2b722f90d9e232836710121e9437786f50d8e25bc4ef446586ce2014418862686cf018c033836709aa11942b489c888cb0d9c35386ef0cca19bc33886f31cd2219c02f806300ce018403284eb09ca13b421089c108ca15cc22884cd0b46068c68e8d6b1aca148408a8d4c88cb13b435386ef0cde19c4379856d034e263405e815309a60dbc2d18d1d1b1d0d9e734886700be018c03388e91362119444b8d95139215c41b3814712a7263437a436786fa119444b8e6910ce017c03180650ae205340a38953131a1bbc34e8dd506cd2636338866f017a36a4233c4d30b45119647489b11cd2219c02f806700c239ec4e4857108ce12ec26584d3099a26344cf83e508ca1f5c3f7854113821b3c37986ef034e275633880bc88cf39a42d181ab13aa119c75f49d580c6018434e86b50dde2754332816b13ba1d3c4188e1c9d7f39a43754da9837206cc05e48e99cd223a24b7c6f912dd119e031806700c2193c6d4899f106a20cc3a987db08ce05ac25d890f8356168a474c6b700c20194375864d0ca236a44ea88e9106a1dec12e81e5121d37567348dd50f413abe68e85a29d5b03c40b64e958ef6097273dce6900c6019c6ca85691362135426d89c10d9e1554299859f209a1432734c06300ce15e42c089c91b2a26c24b7ce6912dd39ce11f863c9cd3018c032837d06ce0e444a94e5d847e0dca726c2bd0d1938ee16483689c6f072c1214e1d80ce01946d34e1790a620ba313c06700ca196433286269bab20c43758da980ce0194326864513aa27746d3c5ad0c51368632886ea8c4f189c4ee4d9589b215a26b9c7c721fe433c3e1800b040d347e03384a51025347603480bf0179345e1e784189a0f461c2f74d01809602321c4c35f07112e26229845707a2415a431c04d03e5215688387c08ffb103c3b6d18f00b91cde0b280768e671ad40f9471b8b7a18ea316c585031117a62f48fc108623eda2f4c427085a3eea2f3c0dd238d170e272856e8ac3069406e8152897b195c24944058d9e1bc2201c5270add0d860d2811284e713942bc856e84df035c0cf817102a509b6021846100f500d60a9815701ca15ba001c003006a3d6468b826f1dea04ac092812d023e3e447038fa11cf60354136821f1e5601348238f61205109b68a18f95051e3b440c6806304da363c01b91eb1f461274139872884db450c7ca828f1da2063403191eb008e03047d1849d0e5e204c3f4870f04e6017425f803b08b23cac136808e84e710ac2178f9b1f3214ac284918a84df3b44031826f1f2208940978121024e3e8473d8e07034203548e881150a2e1b5c29585271f463e6c0cb84a70e6e363c01b8273085647aa139cd1700ba1c3c3df8813081a0a3c1e383c91f2a3e64185804f0a121ac42ea83f884df345c1dd827304de087c79591ef06b239ec37081231f4109be13980c51da2345c2028d8f006e100c73d914322f647448f68f9502f60b9c147826f1e56070c10283610eba433c883871500f2017425e907b1f3d100e7688273080a363c01b83bb018a018c68b819301a6048c7d0856108063e540d18f17037e0a440bd8d131f49100e14784028ac3345c0e081c31e56013441e91b721e910161dd80c500c6446c0bc90fb04da45ec7ca8f2b1cf6454c14781c30076034c201c2ef080909ce0628d171c0e04740948e7b1f4209cc10f8f2b1ec2218a139ced1018a3e8c0cb859d1f3e45ec2c2905f1c0e00e40c380c51da2018c68b82731f2a1bac147827110261c3c02e842f1f32012c865436180c60a3c0ca90d08207132c8eb40358c5a0a240328003006a040c6838ebf02560494096811f1dae37547738e4d01aa450c76e8ee9031e0d8477284031dc2129c891880f0d063bac2f58660880714ac08b83090e590d860958ed7024a375408f8e4d22863b740c780d51dd20a24032849d2246204c39590cf0fbe20342f4918505ce045c28b8594820700d4001862d0d16040a175c5c50b85040e14481c700ca040c14c840305d602940c581a90ac2047c7448f7506c1158614c80651a3a3bfc1b0d123076a3652175c10308060bac14480650ac203548a181151fca3bfc7f083610322127429588131fb21f7c2f2c42b109915862018299051201948e28561023e3aac7448f751d5e0ed44098da10fbe016c426456185320a240e380651a3a3bfc89183b5229608dc1ad83a70d023672201c289044a04ac8af43619dfe04b47f1410385d60a240e3806522a2179408180d508063fdc7818ffb025604b424e8ff92246204c39590cf22961f7c406823706c217a48c290fd05ce) (q (ReplayFast.packedGroup 6 0x423a442c87307f6221405788f1113e3b648c380ad00de01a4036802900d6269c03a8d5d045e27948db89d30272353410c85bd0ce6190a6aec06900da01ac6af8139236e274a6abc5870d6e01126a8c37d0f331b343cc493b86fa1bc2498cf351cca0bb4790492d83c2174a494c06b00d2353475a8dcf05da24a46d7492780d201ac490899b12f2158c727842f1c91248e037806b0afe15ca490c9211aae116c6a8492188ba117c74e490b9db6394c1768ecc91a302b4460c029042122ee33c86ee87f7221449d80af230e242c1fd88778ab6414a1fdc87310ee04e4468806f00d200ac00c806d00d6249c45d8583124601d46af822f126e1c0449883fb239122ee493887310ee04e435988d1004e006403588bb01f203b40908dae914715648a14885914621cc44288771182242e8db892c918304e4034806d00d6363c49b822f1abe01d476c8922917701a4036806b1d9e35841178075126e46ec4914885a30e02bc4518885118122be26e86cf0a6d221643988af0b022212457c9030d6e21cc45786eb0b0e22ea457c9030c8a193c45748c1914621cc6ae8d8d015e461c47f890b1177363c457c8bb1d7222bc11788c0917701b403589211176268c1178ece9d7302b4034802900d601d41088d4c912301bc036870100d200ac00c88909b1b02bc44248918c9245f2442c90b11fe22144488d8d1136363e3228eb89b1b01bc036822f1b1d357605788a310e601bc03685790b0635741178d8d112222146c7c43d22a23e426c6c22f00da01ac46089211d9e22ee19a88ba918301bc034806d00ea363c6c6843d066a23026aec8730b0615e43748ed49a9b35846a682ed1ab947261f58d629dab3b5475c88ae9dab02bc75c89a31daa0cd446451c587d6470e3bf91c18fe613ca8dfc069004e006403580fd030d463e3f9877e9daf193437548dd8b16124246cc2011d91228e46880af11b2237419a88a291bb21cc4378ed911ba3b5409c91b711c93b560378069005600640358d611dae117c1fa8ed49db3160c48548d991a202bc8c3890311ca01ac19b887310de04e4723810b11c6155476c855311b1242e327890aa2fb0fe424951538b9a40a640d878c9dd701a403682bd22f9390e16380eb05c1377616382e09b9b16042aa8e7a9b9712948b64d6d901e448a494c1651c85248644281391335242e0378069099a1242483c1e122bd02be057835491ff01bc035857291eb01b46e688f502c2058c6ee48f59b9a01a40368d3702be35b2457d153113522a63f988590db502be0578873837640a2057c0af237e03ac454805b11fd02be47a8027003203dc01482db0d660c8c8c380af005601b403588af10ee21ec43982cb05c21e1c3c9855b120e223426e86c910be14e2483c2cb2385240e037806b0af6463a457c8af11ea009c00c80f7015a00a4108918700d201ac48188b10ab6160473d8949021636d46d68223077636e2481c8af11ea009c00c80f71dd6241a457c8af00b6248247ac027003203dc191918700d201b403589031b96246443b88f5124e0b24170878f0fe6242c8e0908f125201bc26c82731259242e4858dad076e36f2481d1c501da03ac48151c590e603bc44451c38d8a042c48582f49b97372c8dfc86b00b622026e5cdcb237e22c28e0c12309e946fe02d89409b97009c00c80f7236e241a6d6cdaf1a5a05846d84907a30e0c8c05680290422241c057802b0ab210046d68534920f0b2c036806b120e0b843c391bf1216042c17789bd0272372a485cdb706be36ba483c06b1216241c09c810b1b5d46fe16587930f360d9409c89bd21531b1485451b780de01ac8d6c5790ae5423e26b854509e9148e362810b0a8a03b4291908f09e946ae2d6822f234310f4314519b89ea465e17091938f221fd2814c069004e006403590290301463e26f8574a30f02ac8f345f38be61ac275ac06900d63ad46e581651ab91cce034801900da00a4375873304f545f63288278a2f720c43d0516f9036172a75bc1e11eb13736034806d00d6357c75b81651b99457e2d685cca2a704e44e64eb980de01b48e44dcf80d201ac75c8d6102ca373a8a8c33510d5450e36486e2a25f19943464d7582c635d2383c707081944b614e81d1042544a614b910495cb2bcc57283e715b1444e0eb81d90d61442e0328281224544160e48212a1f717ac20950f588a2115c2be8f02a1db019c2518812a1a30a3c0ce87c283d3087c0e181e8a1970c2c08950c18182098c047507d834e0dbc0a9507b818a3f9e0d180bc88eb160c23a86ea9fab3f542178fe6a0c712dc20f505f8c8a18ea823c1cb04813e9e0d18fa6a07f068c14c83b9074d3fde0298ff6a05f13944b750258b5a1742811cfa3017a01ac1bc502188ba116c69f501586ae1b242ac8ffd869e1b8a7fdc5ab0b5e304a7fccd47024634b27fbc0570a691db606380bf1a890be624d842b0eda104a178c2f10d260be27f9c3b723593fbe01b845d00f13f962b1843e9f97093c7e54fe1886610bc74f4fd9809a03f27e8c71900ed3f2e03b912f22713ec630682189f4f0a641d34d1f894a187c146845d00f21c6488987b50882110c0098d1f027608da7d2c61f0cb93e8e036829f0179033e06780d31a5d3e8607190bc9f3f01440194f9b8daa1ac27ccc2bb0cae3e5604282789f170a040e2824d04653e260d280dd0235) (ReplayFast.packedGroup 6 0x3fdc45e80571a4e177a691c4271a46177a45ec51b117934ae695868b00ae403c71784331c59403e2168ea1885638f26e4c521117934ae90e91e09a53349c2188d209a4b34942178d208a1737247508d29084e10b4695850b201d34ae6948ea11a5548c60e381f6a45f0794172922da052174a695c427085a348c2ef8d2a9a47488c6914d2b885a109c2158d2b2412402a87ec28921f934a66e48ea11a51488615482231ebd34a602b901d1a5210c42199005203248842ef450b804a005c285922b8b060fd2914c253218d489e14181c304a6218403d84070e3a48968878206a447009400b86b70d6a0fe2910c025002e11f428583f4a43f1bac90ec021002e1adc07e48f38da223ca90dc55501f93a866e480571d4210bc21392150d6e16042ef90189d433a846e44f099e0a10ac78452198a124852750c0250042005c750850907f20fd407c8f0d8d6a194c8214ea180ae014c750842b20093a86806859d1d42047c7864e3f80ae01547c18e3188663e026f4cf4b08663d226e4c0571c6210b421580531c8238fc6e4859d1bd1485e36d8709109d4856010801701f904161419123219e0414102514f8b0e39ea67ac025002e1adc35a83f919e911b623685de9fa73f6c75ec4271fa535c60128017229d35966b28ebd02c635c26b2c16502be359276bc6b51dad396e02b80531cb604746f152138dd6193c1fb5205816a00949025211879a10fa907c1e32239483640b920b83ca174a904c6eb240f009400b864f0bb20fda902c64f0c8a1142901c013000a1ff2900c5ab0b9547fe15e83c4a3ef10bc74c51f3885610bc7e751ef885610bc7104105820e041486c51ed90aa01e28f5c42b1fb9479e32a86eaa3b303bc27d4e5580aa014c091812d1ca93d7e02b80551e473c8c1138f5e9bbf1b246ef51d3a3620b7a8e7c1fd1eb13bbe735811f1ddd472611181291bd946ee02a8053024604a46da4e59858e078c2d58f590d8642426efc05700a6137429c47358e6a04ac08f81251b751cd639a8ddf024236c239ac11d024e3962086c20d0e6a04328cdc5070dd537a608e811f1bd1461e13082c2a2fb0e441e051658afe1baa8a8c0ef22421e3c3f9908ea207464c89048f380aa014c1ce82d1064122ae111821f1e5922968a8910311560ca419988a4915722ac19f88f2a2a34544459833b114945461a2833f11ed440e02a805307260c5a816c28303ed3f2e37e820683b71aac35781da9f23092416883749e730694773c52b02293b761e4842508193b560e18ecf8522081a766c0fd01ee16242864ec5897e3ae68b287e29d6b007c012802b006240b42884e77896e106a732c6012209398e23b8e5387a2113a727c6d10de1392614387c29c8b07541084dcf8116410c0474dcb8ac6050a6e1c2811f9536de0cd91229b5f02fc0b9808a9b5b0f7c3584d8f851208326c6c1771dfd35b60cc810c8b8715f422385c2890b08cc24287709ac335b432d4d4d868a0cec5544cc5837a133c2d14a65896a18cc1ef8450915f10048ee85551b9a1684457859f23a20c2c26e86b70a66143482686030d61274e26789cd9b5223d24dec8310c4526b6418880493472e2482e499b822a0c824ccc79110b61b6a4aac95501d603bc5324955943203b45db495180aa084c01480bc929b16b42d78cc4929301d443d49478cf2428a4a1c66b12531b3437749278dae1ac248cc3e9121716b42e548ff8d221a4c8cd48f58b0a168a472c6d111c70e4c37948df89ca15bc774853c91a70f9c2e548d183463e8a458c6e9113706140c18047011d22563ed881c911b16b47738622911316b4442c8151056188a440c657011209e243dc16f214a13e212fc1e1055a097a437c04b0125148e7b384271ed1102e2d683fb8b9a07f676e881e815f3bac001c0af00060fec4ae88d31232461c0568019005208444588335081607f410089550c2625440f881e11cc601ac762806f1e72255402f81930cd6372c79f440b91a601bc034801900da00a47aa8d891ed6093c1288f5b1e3e1a1c34581f10bba123c7b68f6708b6250a1fdc003123202bc8c3806f00d2009c00c806b10e6228c43d894907f6156c4a380f909ae03b408585231b5e370c6d685630b3215cc4a643fb815e414a001c0af230e0fec43988851146000c471905310de01bc0348027003201ac2ad80f911be135c076810b0a4636bc6e18dad0ac616642b988e4800702bc4518873230e000c446840b113608bc8298027003201b42ad80f9021636dc0938e768817228c446806f0056009c00c806d0e02102c44a86e30ab6222407c888107f2042c1f48dbf024e3a12001c0af11a2228c439918711ea157c09c905300d601a46a68075004e0064036855b01f224a42cc859d1216000c44889a3133208bc0858e44912301bc034802b0032440c2464003803201bc015806d00d61874380889100060fe44cc810b124d23d605788d1114621cc037806d00d6358447a822f0006273420586e30ab601bc0368701230e01a4015801907f223fc2c185790b2e26f44cd810b124123fe44888fe881701bc03686a5081523fe8c38069004e006407c88ff137a26b44cd807501da042c69649cd80de01ac8d689cc91eb009c00c89d30b021b1c371859901f223d26b0c37d1abb1b1c37949d391460b2c1b1879f0fde1b1c47f86e3137a156c4d6889f81da))))) (q (q (q (ReplayFast.packedGroup 6 0x387441788190b5a17340f088a69e47196478ac3931c9d3c1614b82169df700b400d81f29d9f0fe48a783f69d830bf410a4ea98dd2193c73d83f29d47072410a4e93902600342064e878d5e0c72742c3b7202939fe1dd8d2a9cf3030c0484e71a4063f2a6c7c1c71b1d399e36784e50a65398e02680fe9aeb0fac81247598eb235d47604e5b8b02143a725c37904c241ca71fc34906862e2a70dcba5192e03c45284e0b87d60fa456b4df5886613126f8c2611bd317740e581f09b9315e46d9c4df0ae117062e080329b470f3c3964d9f8796116c21f4d718bf639da3b3c1d10ecd13f6791822309f935a66ce83a69aa719441614d2b818a06fc1618d038b0a368267ec01f07a23b323a2c23f04ed11f6352869f0d56075414b821288eb012c045413d8bd63b3a082c475020a04f4029842d084e3a7c23e85a1085a014c2158eb3084e3a7c9038d03209d11d6082813d0e8a109c23a8053244633f23a2c105027a34ac903813d020a1d14695c053084e10ac74e4d298b0e144a692c1730119344626c84f28e8b488c3a248bf83da178245cd1392296442a3b0c2e71f0d041608e81048eb305940af8d688e8b11f4375450788e61baa0f4c5970dd504f6082805300ae04f408e8e86827b04f4082811d03d114162ee81f283d3015c02981291d4d04f645f9223020a344445c803900ae014c2ce86e10a0a141c08e8ea51cfe399c6928e9303d2354c695813d02e6034472541e980a6015c02a811d1ce200e403082530e8a03ac0f48ea90eb21274868474583860a0c3b08d2907521c7488791a5040904f6029805700aa39c414192230b3a3a9405180171a5605cc09e8e4b0e8a439c03181950f0a1cac24c82b11d46092c23b808e9a57028c00b808d0b3241fa09ec05300ae02cc011815d02e6392c0ca8fc5027a39e41ad824104d61eba692c05300ae015473885051cce070c14186e1244602c40518025002e0edc69281bf05ce0574102875d220e34a46a987af0bb212241fb4d2984a601da282d223004a005c6b885dd0a0a484a692c3b706a5231e8ee855c917f344408288bf023a015c02991f71d4922fe02b88bf0d0a413a45fc59d1a5122e602b86871172488c3458d249173039c81a86810d1622e42cc91e0917302d402b8025002e38fc69383e307ea0fdc76985dd0c2617542278de90c76087c46388b9117e10f480484332025349e693843308624002693d003085e405a690c017004607b2688c1051a22039c72d4d11824a041267bc5850dd533d62be84908bd3120c2ef4507a442015c7af84fd843e3cba261c16500f111f601280170b0248aa082c5e900ae015423e84c3085e04146ff8f811a22141c2ef410588fa17a427e81050b2e015c90f8cf70dd5041627e84c3085e11f408285e900ae38b46928cf48a0f008400b85070b0a03e267ac021002e466c07e44fd898610bc23e80570046348427e81c703861a147ce8cf51e91348602b86851c5913f6261842f08fa015c34386851f7e348411184fc9a431ba42d1450b84a601ea27ec0b30162028c02b801700461a14322864f0ca219e49028243011e404480d8f9d09fa368a261c47d020a17a402b8d2109863c142cc86eb00ae01547bb86871f6e088c2854cf584d220f2285c05700aa3ddc05980b10146005c01186870c8a193c3288679240a3edc121808f200e3ffc7cb8d9f038e13f630f8f148987015c029811f1d3111f62f48105084e10ac261847d09fa1b842ae8507243a014c28585df1d39142e02d847d1b92142a27ec42b084e04142f4805700a63f4c742811f0b3a3bea23ec42b084e04142f4847d098733d423a8e2488fb17a40108017243511d62cb85de820b17a400b8025020a0fdc2ec83f50a0a488c37541058bd248642f4850b08ea11f426185210336160c253922300aa478427e8d27090211dc7018e0f1c6a019c1e681049a4f3514691c59d1a33047c69844fda446129c22c85830986066c8f084cd09fa383a261c459094e014c6e284810b3a34b46d8819109861a2c6dc44c380a600dc02a8db5002e008c1118283244e21842618db28407121c83f41058506088c3e1805921fe041420a800f040643ba27ec03700aa380c00b802304460a0c91388611bea130e12585dd03e111f6215847588fa17a428580571a32348c71680571a561b840298dc10336127402a8dff004a005c23a8d270f861cbc88787e909fa0fdc22c84c289fb17746f8821f0386047c1028de305ce0bbc1a983b71c3511d602b80531b8211d408f8de288eb157c02b8d2b0dc2014c6e0819b093a488c70587c30e5e443c408858f0a2e15742c084fd0ade11d402b80531b8201546ff8025002e46e402d810b1be238ce0e182049c17028c02b801700c2019c0318d411c56374c0b98477011934ae02a80571bfe0a0c1488e0b0d0238ca693c0b500ae01840338d411cc638aa691d2190bd134662f485972446482223ed22308fa482267fc7f50f220b9245ece150856386223ec5e900ae141423e92151c2911f601280170bd214141fa858b08fa008421580ff1c3117a62f480250042005c2c185850b020fd467f80f9117933fe010801701f2015c21684311c4122f602b8e2f084e389a2f4c59f0bd210b469145e980ae01542f48d110bbd17a602b80530bd233fc2ef45e99a56015c45e85e91a32482245ec2230a16) (ReplayFast.packedGroup 6 0x2f6459c91b903ca454a942c0f117c22d0462a8c7b058e1afc8dc80750b5e49b63c3878f0e121d449424895a4ce250c21b8895163f2ebc58f8bc717960fac03a85ab24d9225621b929525324a6c1f5929d00ea225294ed27716414a6e93b8bb0a53349dc5e4529790621bbc32c8622a52b1be45c68b9516264a4e03a83eb112b11a444a890aa52349d4228528f8092024a946c5ad03ca0b1c19583faa51707941639289865607f46ba5287858e0cac16f50098afe40226d6d27719cd1f761ee8dac8faf03c423487d70fba1fbc3a984f9250b3ab426a81330ae14a0e40d85cca50330541928c7e917f00c400f88bea4eb02ec0549274a4ff01d4234526d88d249b43eb527d83ca0b1c171527b85a20e2c1ba52798d4e15c293bc57922a949d616190fa917f0f7c1e888bea4e30fd42f04f95820a21fa757c0490119025e7ca9213012e49c47e983a11d5d49ce40e881f0f221fcc93782e2a29f0cf48a74eaf80de15e49138451004a02f423284d31d5e09e2938c0a701760adc2288279003e0232937c69909f141fe1938ad4812f15e4935907f0d42025a936c8190b9549ae2bc86eaa1f712b487d526989da05442b85267872241fc379856b20e31aa48385265895a1142931c39d24b71b44379525587d641e2924c3d709661142909c57f200f05349094f958afa132480480878992021c05a8fd30742496c9244087899215f437586b50d460dcc0439007029e111c037839f1f2a028c92a847124c306fc2d1525f91ee497637c8912a4b701bc25a82a71f2949668fa86a906f13f4e7e986f2a4af0dcc0d38154a4ab005c01181f304f53e66153868c810f15f4223806f0dd60af47cc86a10d4609dc13c857106e6021c0a7838d017a008c0f94f9588ca3e5405e509f8cfe1bba3ffc7ff1b2925be037803301ee25ba137c26f0b4141164c98939064a0412264d0450991134684f836889931324268869d2069134611c80b523ea1bcc22b836b07420f741ef83d10d62408c373808509a21252929cbcf0df22e62928c02f003e03f2927c01f03e549368c984f2a4970cf41958be0816b009405a8456a49340d4923c69d0ddd49162c19154a4871564920c6c90a6548fe3f9881c899348f437a829f049200c422b80b9099239346b4523d896a0a84124803108ad48ee18d9239834a03740aa5093858e16bc849523790a242dc3f682e10d3213d291ac13306e948ce01982d909d21ac2915c6c723e9427626c8d95213a13ca913d09723e9488e1d0907ea4430ce419e8b0ca43b1e2c40147ff8ffe3ab287dc4b50d19411682290fa93a70a7c4e98fa2a08b0224223806f243a48842be9044a443051c9108249053e42be15086f49c7738ec857911ca443008c0e5846504f948762be814d208b41142b8521b906e20bc314521587d2150287dd0fb242946962cf849507c6469290cc4091c5d48562be92138ae2482635086eaa3ef0c946ee51b9865637728d2c53f14d213ea8cdc7a506d13b9677285cca29f0cac5f2511199fe13ea87dd111222a43ea89cc1d1053a092288ac0a7014a09240168152a1f7111c2be90faa22315f41b7907ea1f701bc87d907fa0fe1baa87dc29f20fa069c01080bca1b71ad4375507f8d3a1bca83dc051237141ce0ca90daa05f065488a4ea98c9a3aa280dc0611c911d1624e859487130a2c1c4450b8c961d12020c0410a1522ae11288aa914b0c8c45248918b0622426e5c1971b9535361a48d4ca02f12a487d5015853241ea39bc03f0e6d08c61458230909712844255011851a44427d8c57f202136ce2bd8db29d83074c7604df180a237c26cfc4991b3d130e01f84c29e73068408a48af8d9e22ba776c0dd1e7137ce1528fb09bbf15fc817436181ba0d824e4c647139111f62fb847c9af7155c6ef4727853a1c9a450c63108f609ac7ff8d7b011d02563228df3012a018403386510c9a244445081ef1b01228632686511141360e229845109be25be1e8851291b740044a7424788a6114401883dd12de091a04ac0951be6018403289110ca219340f788a11af10256488865111b6116437486e51af6177c04a4d7b803a007c12180bb08a1356e37486ef0dea1a9c04bc36f0ae10256488865111b6116404a80311ab6114405d8244812b244432887670c9a37cc46d8459012e0254030824303ea02ec150829508a20f5c4508d831afe361c6bb8d7b085617ac1118e709ab724443288df311b6116403180610062072c22884b51dda356c1b786f49ddb193445089109d8717ac7384df392223b0c6f980c30dd202fc2d14df38ca2236c3268459011e011c02480911142018c0338ec71be605cc0928eeca02305342b94ec39222236c22c90110152030c2288031003e19447ff891111b61164049864d03ea3b0a808c8db08b21944048808f003a007c0248451017612b41218ec2a01f1ba4804c14d200f15c435783789d871ba403180650c9a228476181730b45228645081e303be239a800c06300ca38ea7ffc0a70152090c01884509143230c0f288a09fa71aa41b94fcb83ca09727e2c1bb11e936ce0a68db29d2b072410848db8c9a236c327899c91b7193c46d49a19c3a079474a883491b71944030806511b619140f289a104ba39a470e4f2f9e5e1dd27cec2d106313e5e077908e9ebf078c4504f2f90321732488c651119e193448686451222)) (q (ReplayFast.packedGroup 6 0x1fc427944c9810e13244404d1b87d613cc3f8881b0fb220c46ba84691b4e0774038822d04f52fee0188242965713342294b1fa4ea49142294b1d917e49d422b4b17815202ec1614a47817e022a4a6c5831109025e04b86e50dd21944326864f129a498c5db8b1d18fe0e444a189ff146233646048b5d19aa2cac6334a318df22cec6308c6317b607941638a1d8656473a4ffcbbd0df22e3a4ebc5211a91253604b864f0c9a194437486e5086e250c5db8b1d18fe0e44123894d13ae44ac7338ccb19ce4a745b449d7963e28724a6c0970ca2193c12386e9176e31fc1c886e5163a498c326894d162e275c4ff8a7914be28c452381e51aea2d1e814900893ff1be46d68a40848f1ba48078247096a356a4ebd2050ca201bc4ff89d7140d27fe32886f913ae27fa58bc6e9176e31fc1c886e50c9e2c74902806f13ae287c37c8a0c93af1ba45db900f131a356a4a6c0970dd22edc63f83910dca193c58e926312864924934864d0ca210dc58b80f113ae2d1c4a685ad03ca4a7494b92a0929b03c44a6807517f52d1e07886f9250a16b494e929893af03c44eb8b6716b22ccc5a383eb253647da4ebc6f913ae139436781130a792c5e327864d0ca22c5c94a8bb125262f2263fc64f240a194403786f51fa612d43388fff01792c5e58b8b20963b1b1c6ae922b0dde114453283dd0ae20db43584b17963a2c5c1f5929512160e4440a8fd310562d0e1168da6967b465c27d4a7b81e249cc8124a1987d6242a429c6cb069a0c620fec3eb0b95025e0fe857d21b607f42be8a1924ce214c92f8659012e10dc53d8c6118ca2cf459d4a7b83fa286442992631286025c53d8b5b19a6335c60381e520121e3440d8eb715ed29ee2be925f0cb2455421b8b4314f52ede0a783a1234615c25a1cb3d0df2335259ec5ad03ca3b9253dc6f916b929de37c8c089433214c0fe857d24be19644a18097086e2c645dd8bb90b5e188c41788191432436c5db4a1992862ee475b8a9e90a707f42be90db10a5275e0788b4716862c9459e91b90d7e16bc1638d1a90a707f42be900724ce498c4a1809710a6275c50e8a0514ee291453d8b2b145d275e2be925f0cb2401c933843713ae28642d68623105e20649538919140128668038a410df2455453c49d7928610dc50c89fb143616b4311882f10323adc4f4485383fa15f492f8671200e499c9318943088e025c21b885301e231fc4eb9111168a32045f281e5058e0b8c3c6881b1eb14446931857d22aa1be460c8b69099a167c2d1832503ca14fc0d5911093af03c49318c7d13ae304c37c91f719ce1e3c6ae84cd0b461fcc1d08d1d234931fe2be925f0cb2498c8aa8c7ea4db0b1c361870898ff03c44a192a318fe16b4311882f0f1620649368b4724fa2f9a936c0f123724a9c5924c7f98fe31ec5f085af24da46e2951c0f112861be495185ad0c4620bc3c5881923ee2ccc953c1e522bd4a8e6729281182a16bc9368ddca4bf425c37748538afa499c429915524a517b61ff85ec90a715f48aa92670afa498c4a1844700de10dc266859f0b4614fc92f8b9b172a23dc5cb8b6d0b5a4aa435d86590c4620bc42983370db5497e933894300de10dc95186f924be2f245e685ad25521964311882f10324a9a954c6f5202a1a32953ceb715514a9635d8b7aa5471be4590497b820a25ea948c2c705bd4a2e81482e4a5071b5418e511181e20b94888878f07c61d4424a807102dd49de8cb8f969dcb3b943114b65826605a244ac4cd0b452216266859e8faf1b1c37741fd812e499c3eb81fd24c6250c442889516b6335c6038cd318ca2cae0f285ab22a6402244ad26724c622546308b3b17b607941638b650f1a0b7c1938aca912b498c37c8895165607945b2878d201249dc6045009858e0c9416f4b658b5a4a0a595d27716b92976163832503ca0b7a44ad27719a9221604b92670fae07f45c786f924ee2ef23ebc8bf252107f604b889524ce498c4a187d716ca221452e8a0514f628bc53b8a4507d607942d582c7064a07f42e84885912a499c931843720122cac5208a4713fe28ec2d686c703ca1bbc6ba865911092cae9319267112a402494580ef16554a2e44a927714f1402637c8a4113fe36b651d928b14452d9644a9267141a1be493b8a1e912b15fc8049227048d1f5e04b889516ca10dc9338e671b5a4a8c1f592a500ea15e43eb52a5a4ee2da2951d2771995399e73386f918b22d142bc929d87d601d43eb4e678df231f25b2c097112a03c49339263249210dc94e8b6516564a841f5929f0f1a1fc427d84f90a7e1a6426b8e6705c6079459e52a18b5a316c5ec8b390d8e0b1c0f286ef05c61964936c9bd0f192cae931924924da0fac94f878d0fe213ec27c853f0d32135c73382e105c60c940f28b2aa53f206c485526d8b5a499c9318943086e49b40f292970d6649d436384510dde0f741ef86590d62188c162882f0f160b8a94bcbff19920b1c19286c305be1e343c388310e12188c26b865908023302936d27716b12d9621b894324c6499c04b889501e24a744a68b6500ea49dc5fdc0f12502339460a85af0d860b1c6ee857924d92d965b38b65253e1b1c2d79296929b25346638bfb0d8e4a5e94b878ca53f2cbc8fb8b4097f72fec8fb8c54a53b03c44a186f90af24a142d6929907d61f5c03a8b2523724a6e814890aa533) (q (ReplayFast.packedGroup 6 0x4a7e08e8e82a01b0cec806529d8b5a189294dc1e504ba1ddc17252998ef6207a94bc6b31ded4a561f48d10a5270794205473ba16e1cea942c2010bdd4a06223857289df00c4277527d887a118a93bcb3917b20ca493ac1e5252100564088014968710f41f58d11213a1fc4099883116860de2934c3eb1a22499e91f85d2a4c3060c0c29259808e03f2924c0e1022d490627386b0a45703f49024b2b858e077c59552278c46488e32c87d6931f04144c7522181de49da725c3911c9548361f285409c9b196437747b78396393237dc6fb0f6e0fba902c183030e02fc04751c189b240ca8d2c01d00620fd27cdc6b50b6a3e6a1a3c337152a0d1c5b64c058d7e1aec6024e3f9c7e2eac19d8c4ca32f041447e515380d600a458e4ed186860cec768512b9d1a047c78051119f12046c05b908ca1b712d43eb50938d7e1af45ba50898346060a83fc37506ee01b480c507180d601b41bb503b82922c7258fcc7b029231ec58f81450229406616b82d9006538e60358e38a01b0ca419f8aaaa0131afc35e8bdc9c970ddc1ba806d0d52392a7ffd0711a353c861c883be9da341fc5f34e4d852a090a725c391211a0ddc6e7c2a10de10f861f08032963f0b441ce86d1163e0c8268dc3910de533a61e8845099cb162476b4cd7836e0f02669c64d22a932f60ef82de99031354286499b896e10623b3c37306ea1d9c0a28149133531fe0998c7b85a20e741ba4c7385a20e741b9408789ba021a4b7d00d084e406245fd20d10a102d63279154810f155c9204025810e1adc01280b50b02274c2d18d5708a61154018802f003e0f741e8896f0a2605c43758651117d2fee5b18c7914ba30425ddc69705c52d1e017801f01ed2c7e3b38372963b0de41ba829f04852bde35f899905bd22fe05d824324b1009604386b709be15ec2b8814f004a22fc3754a77858e03ac194908902d924c681d86da917f0e4463f4025810e15ec35b8045010e137c2bd8db324d215c40a788bf08a200c4012801f12dd22fe05484ad24c11dfe8a982e4812f0b441cc8372811715ec10e4087810e193c04b808a85eb1be46324087812e115417a8087065b193445f4087865a021c65e82f516b62eec04b845507a20f7c1ee801f0062114c05d8cd303ea079453b8cdb0efe185c6038cd70432326c57b83e7126129de043832d0df22fec63242f5812e0cb40438453096a12b43288e4d18ca1be49158cda810f2fec0438a7705ea025c3278b1e810f29dc32782f50d66021c3754a7785ea025c4ffd22b08a524c61008f208eff1acc16886cb0d610bd65fd82f48acb19342298455095a12d472688be8993194472642f5865a025c498894324c627fc6338c6317b60cac2d782c70aca2c7426482f48acb0cb49318bdb058e250c63185af0656025c17a84c914610bd635f8c5f086e114c25a91f50dea1b3c1be8c5d09b61dfc34d8709100e1c34427856505ea146c36d49ff812e31ec4989263065a025c4ff84c914ee1be466a8b5d03ca2d1c8af49ffa4c610dc22991f50d521ae436786f919a233546048ccd0b5a0b1c26d877f106e201c41785691da2369a498c9ff065b025c5fd8c7b18e6025c196864f011713244e985830b46489c045432d865a2fec9318943012e114c22a80bb017212b48fa8031005e1aa434e86b90d9e24c412190090b3e14fc9298ce50df2453c5a28c7d190231dc5f281e50b56136416391d299cb337c6748c1919ce332c26b85ab058e4712498c45301721154017811b017600c410c83d1003e1944375835103e6161407f925319ca31f45698be518b2078c4984ce58df248846738ccb14fa0fac0788e12865b2fec04b8c73065a31ee35a864d163a1324375845308aa161405c91f521f600bc1ef83d10d52055472585e098e7025c5fd922b08a6193c2648b1e97f7025c1c88bfb0dea13247ff432d812e274c196864f0b0613242d1927501152b261f4891923822072196c09713a6498c4a1843708a6115405d80b923ea00c4017801f07a21aa435c832d03ea090c56490090b46167c29f8379026605540b88ce518e616b454285cd1b9e20541f5909b1b2a314a639cc7b18e6424c5f04ce58df2339468d83eb1b9e42740f28b6299cb33846728c15212713648498d94a0131614804500f89ae337268dc5ad0df24a5c0f28b58959347d43548ac90dd2167c1bc853f0266403c37c8d1aa01f2f245e28ee517612b268fa86a901722b24804c15506f1346e5ca8b931dca2e32564c585244d0cb604b8453096a498c4a180bb08aa00c410c91f50d3a1aa420083d1003e00bc05c84370ca21bac2c2815501fe0d441bc822d065a402437c8d1b0b5a369c4178819121617341f581e31591346e63d8be1159e29049258d1aa01340242d68da7105e206448585cd07d6078c576500999ca305453c92811612346e07882011bf50cb61a8832d17362e545c88b8d09ae150c68d432d8df22f245e68b7f17622aa419683eb04023d9a58ec64d16393ffe25a8452950b07940f18a8497f70e4437a8fd3096a19c45fd84568993193c04b80b500de021c2649223244e1192772c3eb2139373e0778dee92630fac4984daf81de13d2595c32705bd021e2c5808693a712b4595408b816a01bc22b8b89003e02fc6e78daf01161a8c1bc83750366274a768c133045a0de2733c3eb1da136b61f58d5ba53e) (ReplayFast.packedGroup 6 0x60a4b4c95307420b5c35492c7048606e435b855b0b0a22bc58f8ed106a6244c375835b01ea14240fa815d12864114377821900d223c448b867d03ca26e24a9c1b90ab616144578b1f1226454c47689690b0a254a4b4c8ed22a606e42ad8585115e2c7c489839f132625a447a839f0b0a22bc5f38da90d4e1b3437680250972144c518c3cf083925a62ad8585115e2c7c48988ed073e264c4b488f493733c7c7968d7d1e523cd40e380431b85264e26584d3204525a61cf915317ce05c42ce8da90d9a1bb458e802509722596018841c923716b431147b5887a330216cc105132506e60dc82478376161412386a30d520b64375424790e606ec1c8824706e60f0434e82b919ae008c12142f589ae2bea123c1bb0b0a0e441e091251f8906e60dc824705a2246c12382d10d460b140dc85ad05ea1be477b8c1112ca25a426c8b59164a2f640f287b492d32cfc5ef8c5303ca4a224b2cb9316da2e3426c86bf23890bd62d6824705a21abc0dc86f912d22e3c4cf8a3112ca0e843cc424783721d9c17a824712371be45cc8b4517ca07948a782c715ed091e37c8767048e246c5898b3f164a13645ac491b8ece23b41239153166613645a188f716b2246c4dc8bd896b316b48ca48f7971a23dc4dc4b3397264a345ef49e1858e4a4a17ac1b913c20bd23b3c6d1073a47743b349e18372454c12388ed0b5a1be44b249b99dee1a748224965971e317c59d896503ca26e462e86bd09b6474c58f8bda93731b3c82249b590a21b6a178c4d909ae31a20dcc58505e21a8c35489e10dd606e40dd82d8864b0fac94042d987220f0433e86f08373161435186eb1dee0b4416c86a9058a1abc4cf92c7136a26e41928b330802477433d83a111ea06e45b1432596d2332c6718c1919060fac1924b338b5a2fec26c8bcf16c22d646ef8b32979f13642d681e512e60fac5ff8c5b255633024dccbb1179e2dfc5e283eb0b5a13648e186c312862f324dac9b513722ef475890af23b92d8e2c28b63022614f4489916097f7337426b8bfa9d6333345ae8cdb1812319c66884db259127864f0858522aa0b64758926106da251a758c58505b22d8c3548be71aba005c1b6922a9bbf0fac95f4c118d5e267a5f3c1b320892d8e00c80fd1c7127863518ef693872f9c8ee432594ba464c68842f1a2a60bc44e1832513c22d8a4e7c39123b90c961788325138630446ef9153080223b44e784d916862b2464849cf8b0a273c4c64c1185e2270c8a989b516c7161420088ed1319270e2c291550cf21002192c32505e125ce9598d10864b454c47691dd0d9e498c5f3832513c24112192d15311da1b3c80384010cb247741c8926317ce3ac46ef83251226133c47a84d913862b245ab491392e6244a4e1cb6302e6270a5b1d03b0b0a2c741bc801d045a03f494e8187105e20d403887ef0ef63f2c91f432596c62f146088caf03ca0c9416383e922813ac64da904497cf16142ac88a31d0a16824e1c64f099a22ee012905c8ff71f3c3f042f191da40ec8a9858505e206ec1c883c106e60a54121801d00461fec86080fd03111fee2678fc485e322ec36386d1255a270c7d882f1249a33345ae8cdb18ce4b2460442f18d8e4ab44e18be705e11e5e75b929904bd0bc63638fb10da240ec476811b0d9a33345ae8cdb18ce32fc6048cd9087a0cbc17881332066200c40c8eb715f10bc636686c719b21b446048cdb0d72091c1ba8b1d06f20df43768031045a11546d3882f02161e5c3fd85251d6217ac17849c38d8e270a6d6c4d71b594ab634e8ef691db0e840a28374917723b445d89c31f624ab49618b1f249b4b2c5b48c83199630641f5924d14b94b2e2d68b4318b62d6466092ab17fd4b0e6668b5d19b6319c2d692ab163e3022956c8ed1176270c5f38bbca5030fa46484be797622d0c92949c3848e338c6688b6319ba330c2d684d707d613cc3f8881b0ba20784583493987d224b245dc58511764552476d153252e4ab47d892c317ce4a040a28b1f208a2784476893913864b262d692aaa58f0e7c33886f0a5571b149558a5ca503454c58e802325012f9e8a992ad1f624b0c6338c8318e216b458f8be70d8a0b1c8e183e918994b0e48992b5a502051482252ad848e338c6688cdd0b5a135c5e28b1f17f730449568bfaa5030dd4857c3a1208b16144c686eea00f0e7c857837292e741144b94fb189b2136c6664dcf873e373c1b944cf899e131c05e4247a2a616140a68375163a2edc7d89007073e008c1238083250202f24d6c9ad206542c60e590b0a52b1a6465e4cd78722392c378814519ad450695a82de8b8303448a043c5a10a0f122dfc6d30d6216fc2e051958d7e4b0a640c3e3190131e60289194864b31e41928c109da33b445cdcd4d173548fe94a8baa99af19bc66b4d75a26612fa3dac3eb1aea48fc68847198f6a1c62347c68f0b9922e614088b8a58b0a1c86352c3858e0cac90b52c1909e1b6a8e9c2c70656474a95fc6c523854af621b8da6a577464c27c4cd78ce2421466b80bca5730b1c1949220a56f48fc6ba52b5a05240921fdc6c70dc60c8c1fd52b3a47e4092958cbd918a22e3436284db058e46c493b4d5b87c6356a8c7d18f09f14abe395880d0b1d40ee016903aa55b1b14955c2c723614aa61638329254f03bc17052a3858e1b1441b52a19f12045c01682d91639)))) (q (q (ReplayFast.packedGroup 6 0x49342ac8c0b0ab6301c26b8bf50a7e48b41d985790b0a160c7cc8c0f145e2ff44ff87f501da06bc1f2875302d205bc78c85631bca3c1c78dc04f20ee03e278ccf1b08ba3c62926d22d07661692920c5810b0a301c5178545035e48aa91fc6c70dde0a9c6ae522d8cfe1f5c60c86f509a6132c49b893320de3ea288cc6830de93fee07891209f33160c27983e517f92d961e283230db520ee06391188f6742ec843912087673e646038b65107606ac49b89330dde1bcc8fa82a706fa068c6098da9017a2f9451780c70b3e0ecc1a28aba876703b437c8c190d6615646d08c0b1662423c3fa87b307660ab455d4f9996ca20ec49b89330dde1bcc8fa82a70346304c05e8be5018e167c2ad922c982706f48374b658d8e30647d48b65036a06f449b89330dea275633789d4907720ec6098f990cde1bd27cccb6510772f947cc883b23ea1b1c9164f9997ca3574916483b8dd2166c2c08c0718262f947cc89371266068c80a8d1d0d1a1bb441d854f17e920ee37485810b0a16642c18bfd1ff6302c6038a2f01da15e460784d9035613d43fa875302de01d4598827d107648b637c8c18907716046038579181e13642c28a2f01da13d43fa87b306fa16640d5883b11453fee6038a2f01da0df40d58545211e1fd43d9875302de1be403a8c1916621b8c13e883b864643a441d83b31c0a088c55d4f99982e0a647cc4c178ce21bd2609c585145e16046038579181e06ac49b8933037a06d483780bd23ba1bd41508c0b1fa615149158bd496cb06ec51781ab07222f5491686a70d3a1ae436686cf0d8e305c6058c190a96304c60380ed2456423c60787f50af215c43a98b64982716043758bf50a96193c76b865117fa304c7fd8b3107ce172c03a881d10361d4442b816f024e1b6a916c933126e06f48fa906ea457136407684f5214a42ea837c397072a02f27d4c6f917c93cf67b0838b04c20f02393c63d0e4e18426cccfa91e7a36648378f6e892701a40378492a38b01ac0378574a387043c18e51798df20b628b0c54b0aa626028a9c60b0d61453e0dd862c9fb3136427c4fcd8312061406b8fd89def013c07e45bb8b763f326a6c6d724810ade13d827d056e092256acad51a9a3bda8a0c66921ae1a3212bc22f04ad44ae5c683e51715449632686b519ed4026331863c9f9b19347e64b6980de4022493ccd7124d052e0a58b68a2230a54122492789ca249a87cc32d08a1435e14a829b0c79430614a8240a15f069408a503b816e435a817c04322f12dfe199833f16fd408e32685b70d0218f2807c1a7217933761178e3a8f6b33743da8cdea0130f44019500787a243ec2274fe388aa16e41e885e09f9b007401892709cbf397c6f3811f1b8d3efe15e827c9cbf04740928e5e9f630d548ff4f8f857a09dc1e08f2d853e0922119c61f04653ca61ee844e86330c7418c81a90229170614585c09e030a8c1094ef786860d2c54c45c186be17023d5c7ab062d3b467dc84271f7d3ac67d8900f19a13a760a385709c3f43ec2294c69820a22ac45b4b9b98d2387a455cb9b11563c7a74cc31d1d2f03843584e8d8c8219a41204cd785a6335a744c04b21f138e617f86b09bbf02e420d4dc38a5a35f629386b097f713945fd4b9b844e2e6a66bc2d50065320e08288b698e30a94109496991ee25a246ec08911b931a608e8e9698cf3f347d483af1e012e6e4558f5a95ab2e6c6a6833f15a931668068a95065e2a62629c58522a9304606c80db0d612ffe16a8318897b162c25e4bfb8afe15ba5f3c1c7205d2f3e040818496d313b42b84b63868e3b425acc4db0ad12d1632585b7047e2d0e332863c868f0d0c1a34b3f8d6a4592599c38d1f1d2c7e3258cf695ef020415d827893c32bdc2a789e095ef31742a48c4092d325a463348f78aa223da4f0c545188526e62758450917f22fc2a78545194d25a62a28c70910b060c29f8585110924c62a885531935244e37c8c4291ef31042a38c5c917f33342a48c9c8ecf48b416f42479d3a10ac74c41b9867e2af20c1c24703721adc2c287670d52060c4a986ea83071d9c16886af030606e435b855525423bdc4cf88f706861be4804891318962d1462c83e7117e1b6a489c6f920124a8436c83530b5a00944b489b925623a244988c4302162f5a47bc3470db20d4c37c925317262db45c889b9004a042c7444767922623dc0dc86b71dee36cc81d81830db2161445788ed0ece046c1a183531d1a1be44f0802512d226e47f149e197ca042c63749b98b5a10f495849319262234a489c1b90aaa23dc35b8ef703061d9c1a186f920121b6c4288817216e49dc4898c4b168a0f9c90549138b5a234c489496996662cfa489cb3713c22f5a47bc1b90306454c47687670b0a22bc84986d9068e1b6c42888170df2494c47b8b8b0b5a234a33dc10511ad0dde1168376873f05342ba4377886e18a216bc1e503c62a4a0c1c1b90d6e16143758183073e25a435786a905ae143c96386f1048619ec489837692d3161435b86eb073e251c457915320760dd43b391110de61a9c287817106a63b44895439f8d6e1614375839f0d52254a1cfc58512d2143c1cf81710b410e7e1d0839f0b0a2c7401189930b3d25a62c286b70dd61a9c4a9c59f0cf61bba489c1710b4d060e4a986a90de6254c35481b90ab616144578b1f12260db44b48e3917ce) (ReplayFast.packedGroup 6 0x179e0cd8197032234b469785e71a611c4e3899345861e0c049a1cd2d024234ea389c5fd0e254d0630e8248a67f019414587c2a67b1db424d8499093e35046a18d4b0bf647e27cfc229043e34ec1828d3487a70f4c7cf533b8756066469d83051a594ce669c8227050e44b4158824d1a6d4cde3b6842b044e00ec02e411b823634b299ac4a71a9145760d18d2a8ad70a8425a863708a2114c018856b1b42090a3e6c7cd0fbe12a48ae47718c3e3e2c3b887b1264112161468484a463019491853339f0e34ba920c2910446431e2158ec2963b11ac920436b850607dc89190c70382071c407824b1a6e196c7bf875f0c3a0dac58e51bd833a3522834c3611a5e062c0c68195023234c47428d3c90730a4c24f84190836145c2f18d49033a197c3a2880d10711e0e6b590688bf346f41d7818f0f0517ce2fc85f2a01702040c448b18c9e22c262dc4270856402a1a4c34906860cec62d4349971a0d245d84db1824604a40968db0a66314c435849fba662280c07789faa66303ac0768b189d3b15fc74e532f8b16122a75cd0211c4938d675c8e3508be351275cc46108b6350a739ceb91ce54cae1e5932aa48f1a04923532d808e03fa995c45b1ce6187c3f087cf088140461739010a653013c07f4e7388b639ca373c6e70b3d4c9e62393258df232d2991d12d225209ea990c28d1f494c7e008840ca63b299c0778a1aa637038c0a9531995322a1456753179d6e2b1a8e9c5ad21b31afc8e94ddb89ae150c27a4dd989b203b427a47598eb23762014c019005207ca6e9c657208504de0d780eb1bb504d609a813721b135966b28dd2a62b02b40558003074d3ef6036806b1f794c4e28483f8a62341c4057530f806200bc16d530d8ca24552985c26305320de40d380bca613111c2b7530780da01bc3805305847e142c981c27b2603030404652ff866a2a9a97ec33513d14bee19f8af8a5f3057497642098386087c10446978d2e0b7a3c4c7890f2920a63868828a5ef053493d52f580620fe2979c1bb0b41424684885ca90774774200859f0b420e541cb883aa5e3004c103448189023402977c5ab24d94bb65fe845d23d94bae0e58dd6a5d303c452b52e78df223da972ca6b01de287a971c2c925c308bc1b452858d864a1296fc2c70d8608041938cbd0bde20843c34e018d6e380296ec1e3064e0b1c20552db87220ef296cc42d1e914b5e0238092a5ab011c01980f301253eee2178fba87e3161c1f8850ca5a7139479442f384020b2c17952d185021caa967c6d31c8b149c72252cd8af216140aa52cb809e41aa964cdcd0b021554961c04f0a194afe02780f68acf16f42b340db81ae036c2b851fd899a47f238dc6630e353b0e2548ec2a5670a8412452b1895e107a75dd06f0de5379e2c385149adf167c06385a09ac7358c0b1815f1add358e6b181651d75374e6e98d409bb3351c6ec81611bcd374e6f181611ba54ab65848aa903ca2a4a955c1df03c22f22597d2ab16f2077c59752ab83c6078458749918c3e2642460c8c101794a861118e748f0706c43ab8782a51b04b408f8e82843b160410e528980560fda940d113048149de0d3836f0069455e8ab82aea4c317dc358525387ee00bc07b524d8d7e1af45f65241895a33a291ec01b24790d96165836495d72bac03a8a8e9abf01940318d5ea47b00bc1fb50c980ca0a0412690c88f7b1ef4391522d83a20a7410850af81ba42ba8fcc4b307ae10828e4c00d002607da855c47d225217825eac64717a942762558660a0b3194413b50098af215c27ccc0d5022d3c8615282169e3306a408c4ef39de62f6419e8b709de70cc41958b8c9dbf03c46ee4edd858e0cac9104e73893213026f2c64922a9199e87d86670c75375e0288b689bab014c83f80dd0065362e0cf81528cfb05dc0aa448f8c6e0094247867d0d421b9c2b8467d8cfa0a8431b84b5091e092401890ab08a133f60ea8214981f18048254c0b894e3b725fec4a1079a10320ecc2450482076431d4be5833641625eac5b70c792d963dd83ee933f1a9c4cf4b318c6e114249ac6cf00ae014c272853c92670b2438448af8c9639ca306c60d18e1216614382b2871306541c445678c8a402225ec08909790e7e2bf839e891f18dc91e448d8ca6375221dc5791e05052e2bf814a887315ec77943dd81aa3ce21d9c581115d0b3e1ee8cfc859b06546c542b5843e47220d6c48f0dd212320abc2bb056a02f200ac3b3245a24dc6078157183200540d685810b0a301c517855109b203b427a87f310b21be45f289cf1e42302c19186bd0db506b61d9922d0b4500561d9922d002a301c2c085a280e72664890401597aa0ecc9168937181e055c60c89350aa213644998c0b23ba0df42d188f50b0628bc5fe80ed245606b409c8bf509ea0f943f587f5213a426c3cd8753087210ec2b3836502da165416782cd00e6005249bc5790b4524ce5ea84d702ae306435e8551245a0ecc49b89330b4623d42c19241145e2ff45f280ed027213d43fa87f30ea621640b680751662132433782bd16ca0e5c1e04157a45a0ecc35986c7249a14fc2ad855917ea301c60584d71bca2f942d188f51a3635742bc85831f3228bc5ea837d072e303c5fe87eb0fea03b409c815707ca426c3cd87531b2a05b41b2845d058a375c76f804f23f13c1e3f8881b1259379691683b30b46)) (q (ReplayFast.packedGroup 6 0x3504298936897cf34bc5f3901788ae11442be857097cf187431b8be71a6d24ee6758d49094e128c6a08d430edf4da486893308e0b181406e8d2f032a018c07080df013a00bc3958d4919d6129c6a087051ced1b4e30e83ad1a6d181e40685928c0b352c06e8d2f032a0c5469a8063013a18149ac872b0f86203487f86070a2e1b4c6a085eb202e1054009805b03ed1b4e28b80dd1a5e06540178d490e8a47ec6a2460781ba34bc031809d032a0c5469a93592246203c867802f1a92181c2f5841d1a81181e1be83151a6a037c06e809d005a033c84e861d075a34dc6c782e702311816067893b0da61b5408c43ad86ea092218ac0dd1a5e018c07080df013a033c67592f105ce0c5418783050d6234f469d81950c0e350498f86050b7a352c8c89139095234dc89191a90ede0ea41d583ad1a7234ac6984607a5e2037c0708ceb062a1ac401686070425183e303860f0d614d06222926186b64d028a9cceb019e04643699260813b02748a98d4aa63f00b4109409d813a09fc0168211052634f49a2809ca5e300b4108519185aa03741878374a2a7027413f802d232118163029152813b09fc0108027005a033c69a8283051234e469b931f013a1194121475f99d617ca04ecd491a6a0a2469b82911a9618dc6a1861d051e34f43af836f1a5e0d6c04e8099019a00bc2b18dcb0e8e1f4c40884450b1e0f3428b899b1a811d7e69a82831a72033c013827f263e0a3c69e8021202a34c405e82891a6e0a446a5802d19d609243af82bb074e0b5497880e103a54c7e69a82911a9612d46a18d49051234dc1478d3d013a026413f80cd005a19d4124835b06de34bc2b18dcb0e8e20442c952f18dda18d435852cf8dde1a9431d43578fae0d5a868c4b50c6643d2832c19d20d20c0c69e5051819e0452808c1151a59259620089649f8f06448284843893e12a42528d451a82350c03788429f3f127c14987c29cff46f469e4c0b80ca08941749185221e43446a447c584460172212c4251f8e34d2212c3c9095210942f1840f21fe14fc3e28d39044e34cc7fc90e9060a34f49169069267e34da3e2c12d1a62033c67582971cfd0f661ec819d032234f469882330532033c6758d2a87b310ac254828d00ca1cac409872f20ca1c3c3e483d90f8a17ac69a91291e0a34cc173803b00ba4d846968521263e2f923e2c065051a12a41ec9123219e1cbc3e4842b019e1c0c9b984131a5a145c9b08d35202204621ecc72f0f9210ac06785e30e064dcc2098d2d0a2e045408c82d501c23e7c7cd8efb1a6508ce1dc83b51a6204ac69d418b851a08ca067c0cf259e35149788d41017210bc69f904b0bf61f12067d2cf1a8a4d349bd8d31019e018c69781a503a5033e0678d3507b2352c0c5828326b9062e1ec8d4b1816033c69a818b22fe088c9ae537b9816033c69a818b033e068c6978d3d00c60a3c8bf822307b234e49bcc6811a95302e2f192f11a824b3c6a2818b0172302c20d8ee9079e350c033902121c1302e0678d35051e302a9bbd04b1a7d4bc69678d45019e34d40c592f11a5a06a40d28d3d1a5e35241478063085641429b8c03d1a7d4d8e2118e80a5e334649678d450936033c69a819f034634bc6a48d3d0a422122605cc0b1a794b3e1ec916d8cfe352a7e3c2231c8b1a2c69c4c0b834606a40e98d308c17444c12444e18492115c1ad8fc6819f033c0d08d31016e33ac1ec84e10256352c69d8305042e4d8c3058e449507180410940cf819e1f161ec8d4a819f302c06781d3823e34b2067c1c903a234dc0e980cf1a62067c0d18d2f06f634f41af86810c1b34dc6998d3904ea093454140cf819e34b40d08d31016e0f640958d4b1a761f141828e94819f02dc8b682e707b2047c02d8d4b1a621f140cf81c9220a033c6a4860d0bc635045f28521094e1ce43e48412a2db02dc10881c907b21f146a54d2980c645b2605c0b723211f16699822726b91bfe28c8c0b0b2a20343e243d987b213866a38ff9025a068469843d987b24dc469843d9816e33ac08f812b1a5a34ec1ec8d35060a085c967936287b302e49ac811f1a5a04ac69d86e107b235040c581a91a7a0a4c0d28d2f00c61cac4069123101e1f0c88790ff1a921bfc84e861d1a52145c2704d29a02e105402d92f089c33524697818b017215746e485930ac6350c22b845307a2138469443d98a56345c20c855d07b24dd62c085128dff178c2f586ff1a814dc69ac81a1033e068c6968d2f1a9234f49b88d350526018c0c580b90e5e21243d885170a42197c6a085e3083d4dc608f93711a614dce2908412a6e3068c69e82931a9212ac0cf8d2f00c6062c05b872b0e5e1eb43d8865f0bc6085c89682e7071234da9b7c00d1a6e10542f1912ca6db48b40328d36a6d70b9c1085369896e10829b3d34f1a714d963458d44a6c708440168116a6c30a5c89482171f3e34ca8c6c0c52319110624c83cb08814d7e00e8212a6bb1a0469c48398bc60a7469b82971a720a946a5827f1071105e6a580bb082d20e68b5910a841b0664177810d0f8643bc887800f04190436004800b0219105e20b8838a6b701940e3822320594d662558d48a6af09d41268227150d4d566969353861e34f274bc0df1d2d07160e28289043e081a9a8c0c9269a35129a7c0c51a314d3624e8d48a697047c9a4c1131a594d1e28b85210235) (q (ReplayFast.packedGroup 6 0x43c6968521032616521bdc209266a3502159cbe51a9108260878d2d041208de0cd8d488413043c6968209084234d41768d3b05de34f41bd82370bc60b9c04e802f0036008401380cf19d611141598d39076a0e9c36690190bea17ec3588d4b01ca34a469742b3821e34b410482ed1a760bbc69e82b3076e3462159c2370566180c30484b7013a0dec2f1810f1a5a08241778d3d088a0b9c017801b0042009c01680cf19d60e9c9198418856702741bd82370bc6088c9188d37021e34b410482ef1a7a0b9c6a5836b0566018c1d4933285670dac159800b244a1e02222c299053e34e469b822324611086300823686f7125c11b820905ce043c696802f00360084013802d019e33ac090811f26b234ec6988d4b1be618243018d3505de34f415383b7017a0e9c919933c862b34f47d18d36846f00bc20d820905ce043c696802f005a02ec10c8d3505de0bb469e8d3b083a3a1468c4209821e34b404e80cd005e08dc24b84b31a92350c0cd806721de145c20e82371a92043c69684970336033404e84b31a86019c877851b1a8e145c89190cf0bc6048408f8d3b1a6218043708d350aba363c10582090b32138c69b82231a66144c6f88d38846f08dc6a2810f1a5a348c017841909d2419c0878536846f3524017841b0bc610642748517021e34b404e80cd19d6066c24e90ef00c604346978d3501c6183a0a1c14300b9063611187c502870014102410f813a03340178ceb01ba037c0708d2f00c6063418a810f1a960a9c1508d3d1a6e0d7c22281431a8235243b78d431b96128c86e4143831a043c6a582a11a6e027406e8d2f054e34f41af831500c6033411b814321ce4cd43954237831a043c6a582a51a6a0a6c69c8223054234dc21081c7013a081c18a80dd1a5e018c2af82370e2244f4250849b080e350c6a287c520924dc211bc55f031a043c6a5829b054e037c06e82a106f634bc69e8d3706be006c69c82a51a6a088c30681c7013a02ec017802d21d61ee41188237049618740f884570b9217746a18d3f079a10f4213803d07dd10860c6810f1a960a9469a80dd1a5e0a9c69e82a11a6e0d7c0e383150176018c04e80cd005e1d7488790eb21c61f0c11b8143094218742104445821e352c07080df0ebd043e08780dd1a5e0c54031809d26b244f2087c0dd1a5e06340878d39053234f414a8d3706be0a5c69a81c7062a02ec04e80cd005e43ac87182370286187430f84218abe115c6a1410f831a02ec07080df005e00b467584451a6a13846a0860f0842043c10a44e181ba34bc0c684451a6a0a8c69e829d1a6e0d7c18a8063013a12a439587ad09c234ec1d5838489c3037c070802d060a454c10a444584463524255831501ba34bc031809d0f8643fc89190cf019e11146a085eb027a1d8c00982e7082a145c08c4445831a02ec07080df005e33ac42f4443a2fe1ca42f1803d26ed0c5606e82358a0e34ba0c6c0dd1a5e141c0138021019e110c05e818d1a621db42228d4b231a34e424f85770a6234f418a8d3501ba34bc031823506d506362228d4b26b20374697818d046a164c6a184451a9615dc22183151a6a018c04e80cd005e00b4395912321ce203c91886611a6e187427042358be63504221802f046917ce2c98d43088a352c2bb80270042033c22180bd062a34d406e8d2f00c6038404e802f0bd612a42f98d31031a448c4078635202d164e2228d4b0aee009c01080cf088602f418a8d3501ba34bc031809d019a00b425285931a8217ac2f98d31031a1cac891923121ce203c6a48d371b96498433045f3a18e1db22c9c44301c2037c0178ceb0b2641842104593888a352c25280dd1a5e018c04e85171a92065c2b192ae8aef110c07080df005e33ac2bb885f1a8115de0138021019e110c05e85311a7a0c5469a80dd1a5e018c04e80cd005e11146a585eb044612a469c9015019234c46a28225031a34ec395912310ba4734873880f1a860d6c0a1855f0cc2187422b4445805e037406f80e1088633ac2f9893b0a6234f46978063013a1bb43588d49032e1cac40684451a8618cc80b4445832e158c2c944438a6234f418a8d3501ba037c2228443044634e41128d3b06f24732221c4451a6e037469780e10c0a350425984b71a9215dc6a18d4b032e158c30f84431609181618a8d35088a34dc24b80dd1a5e018c04e86051a9612d46a48d43032e158c303872a8c0b125c06e8d2f013a35242f581972461111606e8d2f088a141e0cb8d48888b125c18a8d3501ba34bc031809d19d61cac89187c30e5e439c40790ff0fa618146a58445096612b46a08d450bd621041e48d3f0a0e18d630e865a8a0f0334017802d0492090c1ad81430abe115432b8506888b03746978063013a125c39590e70e5e1f4c30280cd005a350c221824906b6372c6a444439a86125c031809d0e5e1f4c30e89c90886158c6a44443892e00bc00d844508860f2c22c83f71a7d181624b80cd005a12dc25a8d411a92350c2b18dcb079a4d02298c0dd1a5e018c06f809d019a00b41be81950c0a1c148738531092e12dc25a872f1a8235246a187d30ac6372c1e6835f0da61112298c60501c2037c67585f30c0a03746978063013a065418a8d35005e037c070893b0e5e1f4c38290e706fa03340168ceb1a922f9c6a185631b960d7c69b83ad0c6a18743588445079a) (ReplayFast.packedGroup 6 0x62c09ec1c5029234dc0e3813d044a34ec69c813b00ae0ae4067809b1cfe0a641da80bd0d020b0c0378d4b0496350c30f8484838b052469b8289027a089469d8d3902760ae424b84b3096e35246a18d4b031641940cd8d2c8317187c0328d60829304f41128d3b043e34cc7228d451a7204ec02b80cf2302074c6f884b3096e0eec1da8d3f1a92350c6a58d311a7a10bc0338291228d04f669c813b00ae0ae4067813d1a76062c8c08149092e12cc25b8d331a92350c6a581c300ce3b5414890cf046607da0c5c13d1a7639146a28d390276015c15c80cf1a6e019414490fd221e433c0c581c5017a125c8918d49046741946db8d2c838b34dc03788c5038a350a0c5cd3700ca0a6c14c8d4b1a7a39fc7cf413d9c8a351469c813b00ae0ae4067813d1a66052469b90fd0eba43ac0c582331a8601bc05e829b0532352c69e849f181508ce09e8d33029234dc69c82b921fa1d74875818b1c8a351409d8057019e10dc24c8c0b1a7a0a6405e88c5038b17d42fd86431a96187c464418b838e34e409d80bb092e12cc25b8c0b1a86352c69e818b046645320a4ce451a8a34e409d8057019e46046f884b31a7e350c01e842f1ce504f67228d451a7204ec02b82b9019e04f438790e5038a3b5469b8d4b096e460209ec03b013a033c02e843302420e146a3413b8d1604f46a082b9019e3514215849b0292350c8b490ff0fc604ec69b806d22ee34d434084c11a96408414890c71be2087c699413b9a820ae46a281491a8645a43e390cf0c4204ec69a82891b1e43f41ec885d05ce08946968209a0d234ea09dc621045a350415c8d450292350c8b487c10f9e04f4067805508fa0a5c460820922ee190c7b08d4b00d60a3430f884b1a5e217409d89588c4308b40a48d431a823514215813d019e188469a847d041245dc32189911a95188615c91690f8243ac0e3828910ba1a046a58e7f03160a648a6411b85ce0bbc08d43d9893610ac1448e71044a34ec1da8d3d1cfe0bbc99f910f1b1d052609e80cf00de45dc69a8d451a821a046a58291218e087c6998149057a348484241498d02352c6a28291218e087c699814903a70a548c3413d9a821884374813d0d021a2c6a58d4503a634d4494932285f31f8c26241d38522431c10f8d3304c205261ec8d36827b0ae424b86811a961a2c6a2842b03a61bf4901813d1a6a196c699803b05f205246a441d38d16351458b809d019e198469a865b1a6608a469d83bb1a62074c9a546618856125c1488d49109a45ac3f3465ba252184c0f7462199d647820a4c521029234b2252c42b00b90e167738d2c85734d9415c86811a96188469a85eb1a82178c7748d43094a019c148809d019e33ac1c282951aa60b0c1308d491a661bac10f81c3007618e46a3865b0f86443c1028d2b05ce19769a58d308cb706442cc8d308c7310cc31ad1e300b90e163408d4b0c4234d42f58d410bc63ba46a18d3706b634fc1e7840108390d6e252842f26550ae63108d350bc61a0415c82bd1a960a442f58d41019e210c1d48ee91a86352403382331a7a0674395872f0f5a1ec41c2865d26420d6c30e91111a6d18869b285e3225a34dc3408d4b0c4235041ecc3d91a91188614b86048c1f075410942b1849a0ac2306c09d20a1147e87f80e90819108e24d842322e5050e6a08d350506125c04e80cf2482352c25a8d431a92019c1e6842b0a3e448c40987c3219e1c3c87f840d268e0b9c0a1451f813a033c0cd8d2d02922ff43e387c9219e1c5c28d81428a3b0644698435d9a9612d46a18d4908560f3403381c1092e027406781f9039207446998d37050209342f391230f8622e48a590ff1f1610342078621268e147c28e85211a0e34b41ae93528bcf179c304c19b033a4d52302c605096e181e4b28a828c0b180c06789508c07027406780c50be734c49a58593825634ec0e9c30503a515de8828d328a630a0c04e80cf221a443c0c68ff90a370b9c08945139a8e0a1c21684571a6a088c76144579d460c147fc4445885a10c46a0904d1a7d0dee2db85e086af045408985270a5a38e2188c3cf1ae1082615285fd12a1052604e80cf01d1043e0c890ec813b08246a09335013a3522072c65f1a95027601681491a6a0d5c151936b029234d41ab82a3021e34b40cd82091a8214841bd8d2f01ca038c04e80cd005a33ac5f287390f9243bc0328067001a34dc6a1841506de178c89c82190c720c4435843579a7a08246a080cd021e34b41ab8be50e721f2487881491a6a066c290809d21de4cfc9b74357829234d4173810f1a5a066c0168215107208420a4c10f1a5a052417783571a7905261048d410292352c2f5810f1a5a066c290809d019a04348774357888a34e40a4810f1a5a0b9c1768d3b076a0d5a0a4c4451a72043c696819b04123504290837b1a5e027406680cf0536115c877851305ce0bbc6988d3d077203141d38149037d115e1bd8d2f005e00b403280671a6e115c6a14513821e074a283c637256513862f58223084111160878d2d033608246a0852106f634bc04e802f005a088c21085eb1a96111403280671a6e350c1508457896a18dc124815108ad11160878d2d013a066c0908d3b0412350429080cd21de047c7fc82e705de34c469e83b7206d10866b991c908290dee0878d2d03260274031837b0e5e20446a482091a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34c40c8810f1a8616542c884ab0abe352c774867320d9004e69c813b1a6a0a0c111860d0a2e04f438787bf21ca03a40a181c5040e004c20841438c1a145c09e870f0f7e03a469c813b1a6a0a0c11190e5013a033c6a2849b081a004c28d820481d304f43878d39027634d4141860d0a2e10ac6a281c501d104f604e80cf022634e409d8d350c1a145c1738d490506088c04d84a7027a0644698876d085612940c680070e7a1d9209ec421038a050c6a2413b9a72183428b809b013a033c089830f060a34f469d8285045604ec6a0813d0e1e164c6a48d31094e18243b681438856459c00084a4827b04f469c40e981d2352209ec7a7019e027408983051a760c3c69e83ab050a0b9c6a48609070d04ee067809d02260c1469d860d0a5604bc6a340e9894e1efc04d8413082a10ac006876d0a3a204a04dc18b023618340c5811b02863514074809b1a8204f469a813b0a56351c219853105f1062e0a18d4501d2026c6a08057027604f469a82830446027406781d31a6e062c69f803d085e071c394870f00ce002c8728d43040a12cc1738fa303ed062e04d8d41079e074c69b806d0286351404d8d4100ae033c0c5841b1f4602f420c8d3d0542105a0c5c0e90136350409d813d1a6a088c25b84b31a96350c0338209083a178c0c5836b1a79082628b813b027a34d414180e9013635042598d4300ce1cbc40881431a8a1d146a441d382863514074809b1a8204ec09e8d350506088c032923122161f0c2f1880f221a071c69f83cf1dd239dc6a18fa51a95071e01e842f00b9050e33f814319d61a146a48191209e34c20a1c1431a86019c04d8d41095e03a402b813b027a34d41418223019e071c918818b0629071e09d813d1a6a0a0c0a18d4300ce03a404d8d41095e088c22185e3256211146a3852b1a4634b20c5c0e9027604f469a828304460274067876305ce074a0a1c09b1a82050c1eb84af20ce1bda0a1c09b1a820f5c25780e900ae04ec09e8d350446033c7d18d370e5a3ba42f1828921fa4d6c69f90e5007a1c3c3e284311a8e14ac08dc2371a5903a604d8d4100ae033c9ac8d4b1a9212742518d451a8643cc3368ee881cb17ec831409b813a033c072809b01d1039604e80cf01ca0b9c9a482370285041e173809d019e041c9a440e5827a34d408d8d45038a04ec111828304161d943d8867f01c9050e04e80cf01d3050c074818a838b17ac8b6418ba66a046c6a2813b027a34d414184e122d9050e08d8d4522da04ec09e8d351a5a0a0c25489d709c1046e1ff813b027a34d41418223019e49040a1842b0936352c08d8d3700da0a8405e80531a5a08dc43281498f861ca48b3910f000a042c102411b827a34d409d82232482352c1ff8143023634f41538149046e34b48eb806b0469052609e8d35038e019424d842b02760a0c111809d019e1f0c8b3910f0a2e08140859010823704f469a81c700ca126c215813b0506088c04e80cf02921f0c8b3910f0a2e046c1024149893610ac09d813d1a6a0a0c111809d019e06646968149040a1d94872870f0f8a001c08a85170e7905260cc8d2d027a34d417382e9041104f609e827f054a352c0e28d45093e08cc6a087cd0292178c32f4149827604f413f82a51a960a7469b82a31a7a07146a282331a8210ac0a48d33055201940c58ea31a7e00f4107822b1a76115c370861b0c9a1a32107c42b093e083a119c1c51a8a04f414e8d37054a352c05d8c0f0c0234fc774835b1a85083e25287290e2a4cec3c28858829300ec113805d0e2a1e140a441c5827a0a7469b82a51a9604ec67581c51a8218043b491fb1dd20f6c6a186430c3e083c7518d4d1d820c349a1420f9a6e0aa46998275044e08ca0e2c13d053a34dc03282a31a7a0a946a5827f027612a40e2820f1a862c741e8846b0c3a2f541fb91bd00a2448c699914b1f15083e09e829d1a6e0a946a581c5095204ec0c587711a65062e0e4818a838b34fc21381c5027a0a7469b813b0552083c75193571a65083e69f8427007a071409e82a51a9612a414e8d3700ca0a8c69e827f0276164c698820f044e08ac6998d3b0b3a144a107c72926763c5456341c5827a0a946a584a9053a34dc03282a31a7a09fc09d85e30bee083c1268d43051234fc01e83c9084e07143fe42898ace2c72126cd4b1a6e019415484370c3e0f3432181c515c2109c69f818b1a6609d4119c24d152107162f184a9013a033c6758227045634cc69d818b1a7e109c212840f1a8e43fc1ab87c3033234b20c5c0510a0904f602a813b019e062c6a290f31a86019c09e8d41038a1284113822b0cfe34cc69d8d4b220a43a474a8305050e178c69e8d2d03321f0c87f88471a9107166a4818b1a8a07142168d47013a033c2ce85f2838b1284033818b1a8a04ec33f8d4b050e179c38187290bc600ec2bb418b827604f46a0849b0316178c2fe8d4b050e1f3432f418b827a350409d82a9019e4414699803b044e129438a87852672084c1ae895082930a04158413d8c02181c30080cf096e254209dcd39027604f469a82970c02181209ece451a8a34e409d8057019e071409e849f0932352c6a1829b00de02f209ecd3926f234e415c81491a6e0a2409e80650f86443c6c782e7038a04ec02b809d019e062c6a1806f017a0a640fbcd3d03a70bbc9a4418b9a720ae40a48d370512) (ReplayFast.packedGroup 6 0x4c200447d9752016c55344718996134c837867f0de910d65d4864d178e193c5d783e70dd2250c5e585ab11a620743e584710b3e254c25d86cf1782151c21a44718c9a2f1c3278baf1752250c5e585ab11a6206c42b86bb0a7e1b6c37c8b9911ca4bfc5be446b8b06225222bd16f0fe1111607884fa888701440fad2f503e910fe0788168884b0fcc1fc804b20b9108e2e69029075510867c98d9b049e3eaa20bc7ab022510568ed8eba88231b4418c43e18aa6152c2a88c928573142415c43d9809e4c4a1e9ccf91cc50ef69878f2487570b2417142ed85da085c15190a2870f3bc408f8e6e870b0a8c10c4381887a26b4311437b89ba39ec286804f07ee0f3c299436b8c92410a1aec64706f50d6e165884486af010c1f687bd00f10c865dd85cc862b079440b90b70d2e1732187c1ef03e619448a2430d9f863d3410d8f84860f319c6cc40f581ea14241f0430581d603bc51e43018b561b0434d42fd85921d9a177d06f23b90bb62fe8f2085d31b3433b86ee852f248474d429185220a5c57442b9809e49441fc42b39e4a1062158c0a7226d0a765d28b9d07d62e7a14bcae505220f9456f42919c162b92144d31d01da03ac5dc4269817e024212ac6651e29093668486f2846f12b4227423589463f92119c04d0092061a108c2f310524a12107c62522f60d8a106c6510115082e06b81548413035c103c19f02a9081605f81f9808e0232098c0eb065204c439d8ddc83ef078c3bf41d39c2e1b6a0c5c1e303160b920e8c44923950726327866508924b3a0e2c6511161070e325823f04f5070696686ea8333193c81a418f8cca1bc20c6c6691c19062e81485ce8293195c13e4143828637140938e8a828704740908e18827f1a9c357831a827b1ad48f3413b857a0ef2095c6b30d9642d4429831b077a11f46be90ae823709543bb82de821b150c92a4107858e4882074c64b047e1902067c44923bd027632b88dc813712740ce881280270a9c7f3400b81f61cd2004c0d70cf9001e24e845d0ac604fc3a390e70fa61c7c21f800700f1001623880908003004c6968d190002026c0628d39050a34f41408d37050e352c14187131a69000600080131a5a026c9a6813c8003001469a8001002634b4090811f1a7634c41809170800b004c69680051a66070c004809d0e1e439410282ed1a76000408f81071a62204c1db800a813b001469981c30076002400080131a5a026c0548121023e34ec698876d018a071c2528d391a7e35040678d172096145c2f1902d1fe60432002c009002634b404d80a3013a047c698876d01d21c3c0e38d3f000a433c08d806500ce34dc9758d428237004c6968db71a910016004809b002634b408f8d310eda03a438781c71a7e01440028001024234ec1db91a71ff100160e38d3f0136028c050809d0382001401984a5079e3502074c001002634b40908d3b023e34c41db8009013a33ac872800b1026041c0c98205230a34bc0e08d3720fa3dfc0ba82690dd5002e0328063001634dc69787610409033e009811a8013004c696809b04464d9a000c0131a5a026c9b380010012089c111812b1a66072469a40098136004c6968d3d033200243e1910f21e2204c3878001015203a469f80cf1a6a0bbc3b1818d0292050c2f18059001e12946b68d410a2e0e02067c001002634b469e819901360024409870f01d234fc053809d019e4d2c6988e95027634ca004c0011a7a004c696809b014e028c04e806500ce002c69b8d43001234cc0e58dd71a7e04ac074870f21ca052474a8d3482930bbc102412b8136029c11182111a6903a604d809d019e071c3b6865c801300040098d2d1a7a089c0048d3505de22b2004d36d0003004c6968d3d0136000469a80e9025634fc09e809d00ca34dc0e880671a86026c0518dd71a66002417380131a5a02a425d81491a72032c09d870f0e6235b428b8d170566350209dc09b015204ea0a4c0131a5a4d3c04d412b802634b404d936701d2018c69780671a86019469b80131a5a026c09e812b0f7e074404d80a7225a2a0c0a4412b885e026c0548ceb0e1e1f7c0e3822b225a34ec2fb86d505fa1ac4260856d08b23ca2074c0131a5a066404d80a710261f0c38790ff028603a40958d391a7e071c1138d331cca44140a4cd410bc6108a0a1c0131a5a026c09ec76d1a3104ae0098d2d0332026c409870f0152028c050809d19d612ec0748d390196048469d82fd060e04ac699813ba66e303c6a0412b83920f4a074c6030135000617380131a5a34f40cc809b0152047c698876d018a34e411180e9025634fc68b8d4108560524000800b21a61f12095c03d038e10bc394870f0016439410240e9802634b40fc8d3d013a033c28b86d7109208341908d2f0bc60b440a990bd0afe237a009c09b013a033c3068517002603240628d451a6203a43df813b269604ac09685931a76351c69a83030a5634f46a0818f051e10ac749413b81364d4400940e98fbe026c00980c51a6203a40968d4681d3026c00980c91a8a18342958d410bca3522009c60d002635042958d471a9203a43ef813b1a8a12746fa413b8136031c0968d3081d318340098d410a56351c09d843301d2351209dc60d002635046a4852b1a7204ec69a85310fc603a44268d4481d3202c30680131a82352469c813b1a6a0a0c28b809b018e)) (q (ReplayFast.packedGroup 6 0x497a2bdca0f03ca2942175c2eb0d6115ae363857b0ab614f2175c01705d514f600b91b70ec514e69748c9c8383346c34e86a707221bd47e98fff02a2053c2bc856f0382193c2b544398aba1b3c781836111bd0fb63398928867b193c82b42f3833e05c40df42d987724572161c0d50229071674b8114820f109c7bd410587920fb2051c5810ab9015e2bc8ed680a737e410f8dec804703b46da4021884e3c4200bc8a50046028c0108017020a041c16c805312fe465c2a582c305e625ec2c08057243e03dc32886450c9a06ec33d898f130e07140f281830266337449f42f3820a3b748a8891f11e624fa02bc1050d6e015c43f80a3002e08740cc865112ee023442c867a80af008c051801700ad0b0e01180a3002e039c07780eb12f63e5435b8057a29e340c0cc808e80a7041c16c81050046015c02989431fee24d44e786cf23ba10041d9898b0a7e260c49f837d07261964332853d12f61aec26c891f131e1a8416585af041e1c2434d822f0fd61c3446b8dd905e6340c434410791820b0c0828023069a0cf44bf897b123e041c8cb433d80a61b2402b82c30ab214e426a80170046008407e834d020a25ec48f919719060b1c07782e10f1e1fcc30b84f5131608048dd42c3820a008c2ad90b5123e185c4c582c3190618644c38e59232d0b0e6bd86b3020a25fc26d89830af61bac903855b0871008e19e913500450ab62bc91d4816715ec76540b1a53e384202ac129024636e2011c33d0646041405980b10146008400b82ad0046491c3458d031a5621fc2d385830b024b3404680f911fa1d62011c2ad11ba0cf40108023058616c408e805512a638448ad886311920d6202ac2ad11ba0154010822704463c9c68a8e050ca233dc8ad45b180aa014c9508e8285870ab446e80b10146015402981230586088c72a8cfb0ca22312161c123025a04a419e80530046254c6dc8e5710c624841ac42ad91ba0cf419185b10166028c02982c30cf60ab4946893b1cae048c77c493b927625424a9c8dd00aa254c0918f33043e3d8a4a9c05500a6398410f8e6c92a323742d8833d064619ec15680a301660b0c0828053002e008c0f8898703c239840918f32927702c405181bf0b0a0cf46698358924302c405188c9037d23f60298db091bb0cf41918c8291a703bc465d26f05c107f640d81fc829302240a448c98caa314a45bc0ef23ed0cf62d888b722f216c445b925d0b6222dc19c833d119522de2d888d311fa22dc19c88c191a623f402a88d3116e015c00b80230c2e18644c581f3130e23240f186811181234e45281049193015463448c599ee06fa460cf371e3e17ac79f48bf87d6115a45cc5810b3d22ce09990088b63257c02d88b28a2b039c28a45918b6216420dbc1b7179d22c626f8724915b1ac41b89280912b1b146534885896a1bba433c6bb0d7e2ae2432cf191ab9217e1d291dc90bb117441f485980ea000239ec44501e21cf242ac06100ce359a3d4c49908ba12fc899807a8713160428a4141832a0e241af87a921c60502429c4db18bd212e27684eb0065212619a8331159d0a5e49082971aaa1184755449f893e13123b2c57909ca1b243b28536908f15642cf48459cc64ca42f04487890e3402421c0e9096a22ba2e2c4d30d1908f632585c5047a18f2420c23f07a920e625a8b3090531c1442a826c901f018c880410f8932043c86f47fd834e0db498d47e7a1721b6a3e9c0250ced062624f90e0830306040c4857f201d1f3603282810f851286250918317f911d6248847509151f2e07884d707d6463a3e4c4db02720e023e3c0a9017206fa3e2c5ab11a50fc61f886ab09191efe19c920e8f73464c85647b19726283409c8b808f5b006494447858b5e4a12126c1a304991e060918dbc8eff01a413a465f81f6197c07b40ff805e007c07f47658b4206843b247718aa631023b7c139087f3fec843843e8edb2dac51080f117a51d9e22e87668ed3137478b4767893221823b2cd6f037e16823b1c6ef0ec31bcc2cf80130b411d7e88190ac8ebb4b9407680eb17791d1e1bf83648e774c6c8458152851f1cec5ca833f159d0a2e147828b1ea91d16532856e8e7b464c17147398e72237a39dc34506762a8a39cc5611e051cc633284008e5741c48464013818e004a38fc06525a11c5624f84c08ccf191433347138b9222120c1c5c90305128625092108e1f116c220451d8b021472382c49b26c51c0e13390b08dfb15e498446fb8c9e47f237bc2bd20b11b4e01b805c8d2f19145a146858ca23efa33ec583198919de2bd8866840b05e4102420982e20822336c6cf23e919a6322871a8cc301846af465f89ba4b220adc1a502b5120606184808cbb19447c7465b8b0a2632321c2d51d3119063228e8c856f194415b4621893e4b12306c64d24e1182632291408c0f0f8445f4605817e3402301c0bf1a49180602690b28bef160c2d345f580960f4423b83f68be70a8431b8e368bcf1a9c74345e59a4e10b462d45cfa3e63f6a2abc5810ab6167a22bc5ab0a86115a1bdc55706f516ce3288e008b270dfc29845918b5616cc37d45778d860bca187c651057a0c3c7df445788ae41e2298c2cb215114762ad850e8a37156c08a80d501c2396a289c6d118f60b441ce923a8a0b161484a44e18b0a4bca257c5ab2509004e2588012892f153c7134485a3ba) (q (ReplayFast.packedGroup 6 0x250c39d9009108a13ac276864f099a11ac29c8f390346347437084950bce4d7c1fc473b834e054c276873a908b40244dc85728e7b0bbc34481c905de005c2bf86c723ea46dc41d86f3208a48fc46981a71d3a273429c857309d6499239cc7f31bb511c64a1873883930bbc0e484710afa250c4a687390ab911c617781c9118215744a641c985de0724452801712fa11c20e4c01703920bbc8db84718af2250c238873c8f9739e404880c10d19184638d85bd0e421842344c0170afe46dc7e288c70dd61a2426984cb20de447a107c665235e1bbc35386a50da215c47c3869683930bbc107857912861ce40e49327108a0b243e586f9117e30fa3e5cc91194e32e452b86c10b561f2a39cc6cf0e71189e31386ee841f211c0e482ef236e250c99388c71a06230410788d3802e1b4437983a52089230600b91b709ca1b3c46048c7802e46dc350869d11833a74822420f9102083c61f8c4d117f310c45f8c48841f1be46538bf71976135c1bf820e91032cdc37c8b56908f0bbc41dc6650dde18cc8d786a70da21a5c7c3900886070c0c78c479f806a15ca107c5ad045e083a39ec8e50872167a22bce6713690726615845705de1cf46118c25002e15f436391f5099a14f491f8d5d039211ac423853f185e068c6138d1d09ae356c19e473d984a1b1c2bc87d70a7a199429f8559185e36b461345ed8cae45522d3c0170afa1b1c91f8d5d0cfa0e5c75d84cf21b646b47e2803488af0bbc34884570afa250c47284391299115e1778c2b0d22308c00b8c2507d630c44a08579128623946168457184e10e441d43218d660662177c3210d66066417745398d8e3574126846a86430bbc3cf8881064232546128c97193a2d2c44a8a4b173e04e40f2853906822b6229cc2c9239e44246a88c9886431e7c1778321002e14fc2c18ed91076181a1d5c5a9045a1a5a190c2ef0f3e220446088d3099a0c846548b4f149e2e8c0f280f105921cf41d583e30f1e0cf43a8836580e205bc0d5846a86431e7c17788d3110223041908cb516ae2eac29c81e50bd90c8626c879f05de220446088d311ae0d944728321232a0cac2d5875f01e2250c5294321964e0c8451243658b06133450788e516de48ac1b281ab06fa231c2d348d7974a386c3af834115bd234e17788950f3d23066158c29166a225451a8b83064307940788321215922562668fc491030bbc3cf84cd099219ac30d479f8f3e22920a4cdd30d3a491c0a488810396225412492b3053e1bc244acdd30d3a20de33286ee904b19a430d479f8d220bbc4128837264e1e7c44a88c08f3f160c266879e912b160c26687b9099a193c46986f91716312c44a8b3691a72eac5ab8cbb112b0794117897307c6415c9978071086e3f2c7348da690ff37640768ef4906f160c266864f0cca1a3433285a3235e1bbc3688fa6904b0bbc2c184cd0d2202743cfc7bf0f3e2302410ccbb0df2312a3dfc583099a1ee629f859e8f3f1c9c3a380f1215a1fd43a9890f21751d1e3868a568e4f2eac37c8b8a813b13343278dd30112027492390fb225e2e22348c87f1861187e2c58de48bdb1ee41d544d581de0ca43af4365827237644ee836486431fc43fa881b0f220c8221fc7210e4d083e1658363041e1e7c32c8837080222521c0c657011209ea177c8c50d8e0e0448f82ef191e32246118c85191610fc4718be8887f13642f688f30b5a10fc36188df0cb2428c1be88fc85df23141c0891f05de325c64d88e515b22fac96e8b9e85df23141c0891f13fe1b1c1f9869111c6005c4948747195a16b43638add130a0fac3598bef0c2e32ac46b82012402135426b881519fa327c4108f790cda0bbc94280a70c3e182c7ab474787d621a4570874717ea0d3485a83930a7e04ec93481e116a91d1e26c88d712691a466548c2b1966136421e894311ca32c45f8843f8b5e234a1c0c8c5070232246118c85191630fc48f843f191d17b630b8c8c887f16b426c86b30fae35744a1865906fa32342f68be9002e2b5c6ae83a50fae25e432d8a49027206bc1a2843f173917b616586c30d36083c3d2822f0e8e2d24681813914910e0646287bf192a325c48f8c9b124230941c084db19261a4426a843d0b5a1f5c32c891b105e20942f6924287030e04490c61719310e062d6843d11a62fac00b85ad12fa1f5c6ae8659074a0e0409c865b1495234e16586c3106e20bc91347bf918a248448f892911a6311465683eb15ba242c40f87910f7e2e8a469c3eb10d2312c46989358c2e32da469cae1068a480440e881f0fe61e44469847c925330a44348c2e9243185c6158c4719521364658891f196616bc3eb8017087a262435986590702188c09c88351aba29443d28d030cb62d441d2822f20562fc248fc6650fad23f62d688370f3e237c30f836291e70b245ce48df906e1c244178815253a457c116822f03ba1bdc5a448dd85961afc41b48d78b560b2c36190909193250c65848c59286186a460ccaf0df23112446c43d1119229664e86f91881218e367886290ff1be460d486987d610f4911888c90c710f41f58e4d111913be01684ee90b31a9c8ed8f28908b2eac5cf8ba7053a2e9422b8ba08e1b1be451c467b81e221140004093812621bc024835c819f15f422480cf24ee15ca192cc9d064a32d2319c5790d561a942b786330ddd16c62bc86650c8a) (ReplayFast.packedGroup 6 0x7944a188e5185a2f444b282c7239d10d61c9833886b7027435b81830b0236841d98531112a1a2470091d511ca164c21a82c906b62d3c64f8bef03ca0d0c93a91cf0f0e32ac3c9869a86b70b24926835b03ca1a441959275239e1e343c388310f261c9c2d691ab21b2136c6434727994a32dc34dcd5121511a465f68be917ea136c81891aa86b70b249268b4d16922d54593834309b616b421e92a306b6486c40187950ad20d7c854443597422c545ce8ba3086a2dbc26d91ab0b5a23744174593984e2cd46148b83185e2f4426d81e523a514c65d28c2b0a62294404e83b319421af4494834300e514c604e83b319421af42c08c2b174a0b240c186b7112a1a242d98c8b19522d448ea84db196608bc21e921b0b5e2322268c43d09b604e4268856886031af416485ab060114566a88ca2876320ec3e94365a57a19da0c1c09d076616040c186b7264e38fc6d083b1189a2d5c4528bab035e03ac172878f0ea205bc03a8c910a2a0d921d8c6f918862cdc5c5854b0d7a0794075899905c90d8e2a586bd00e703ac039432f935a46aa12bd19b0d35060e12b8747013a0ecc35b932703061adc681832f076624d416389130a9631345ab8a5d0f0e1e4c2c990a918620df46d98799124e257c65c41839a060cbc0c1869112261c9c440927503ca1e1c3c985930a6231341be879912f50cbe19b832f1899095e3a3809d07661adc993825703060d8c7de88d286c72fdc2a58bec84af2564993809d0d6e340c368883710421e6434883631c7e220439381e5223a1e343a1897b189a32ec1d8825692f70b2437c91cf189120861be83638d2238fc44087270592079488e87870f360d8c117882092b325645eb442381d6108a4bbc13302723724657471b8e361b3421f497386862dba4b2c3431705258640a882b2539257e26d92ee92b31be45fb47618ec21bba137c58109be3b4c137900886ff30c4626837f17ed244e4898ca692a7068408c495185924a4a250c5630941250619f833316dd24fe1c9931511bd24864908a9a927742f40c249359756152c5d04929996a152c6504927995e152c64f451587c648ba180c30121221e441f18515224124860f28a8692371b1c3b087d6914b22945d542b3a61e0aca452c1e516ad212e1298a868c5b246c2d380bd018618b20e4c1a72111027604e81c907223574425429d85820a72425c1c9013a14e61c883398f32186a14ec8d10de9027642581c90a72027456c8b9f0d66325c0e4891f193616b414e85790fae250c9318da10cb232645f592df16950a7604e891f193632540e4809d192e32145cf8c410c2e326456c833903c60a74205881525ba1a6484d8beb18fe40ca425c09d11490a769008f5903c60a7200bc01710951d8600b87608c03005c3004485802e1212009c0170025105600b841481eb005c07a491b802e27322dfc0170b7d063600b818c921f005c87948fd802e375a479c0172615225e00b889691c7005c96a4157802e055a46fc01720dd235e00b8c1291a3005c4ea48c7802e2da2460c017124d22fe00b8b329177005c82244cf802e133a434c01713251d9600b8cd6878b005c1e24763802e41fa39ec01711a11cee00b91808e27005c80a4465802e119232dc0171a39169e00b8da886d7005c32d41fd802e421205ec017017900ce00b8032813b072404e81fd188e1c4c2ac840106d61cf43b286650b4e30fa389c1fd1886135c623809d0d6607244f08183147203b427a87f110361c4c2c190550c2e2cdc98b8c488e2707f40e48c47013a1acc4f08183147203b462184d709ea1fc440d8c3f07d6480430b8c4883fb02740e48763013a07240fe8539802e133432786c723ea4b1c3eb873b1ab90d962668365067907f643480ed039202740fe80fb0e260fcc45d8b9d190e14e40f18ad691770fac93180ed0d8e3ff429f84fb0fea1e443eb894320c622ec5d091f717d922ee6ae8f191c4238a42908dbe90d31c4c0e4809d03fa1d8c5268a0f01de14e40f189f08e27072404e81fd1c362e940fe8a51067606bc3b1871319411d8e363855924c63ff2389d08f24421fd416282c70ea62fc40b4839d246907f636386b319ee07f40c1853f128e0e747fe41fd86d61b1c4c48ca1174a005c19d9221058a4ad204ec1c90e26311c626809d147207f45c580f10e7a310c6ed87f50f2246e49318bd68e7b005c266864f0d9e19b48ee8401258e1cee23583a10cca347445d41fd987e0fac2a880ed09f61fc440d89432402312204ec961013a2e2c39e8c4509b230fc62689430aa236bc62487f10b5607f20c1c5851a0647540c1471383921c4c07d86f914ae1d740d7873b1c7e1d8a39dce3f03920fcc1928e130e760d4c423c39d23b91d8e0cc8cf324c60d4a389d325039216148df89430e7a027437c8bab197232bc19280ef0b56136427c87eb24da234c5fb409d802e1cf40cc809d0d461a7434f871311da4b1c8fa818f0d2e02f41b780828e7b005c2c2899f176e411239dc0ed194e15743038f0b1c4e0f7474f810b0bcf498c5fb45a7989621a462245399f2e0cec67f449589b24aea238c0170d8e15643b1436ba4c6270a177d05506d61c4a0e4c2ef0af20724238873d05de46dc3eb86650d8e47d435985a70de6250c39d884488e30bbc2bc873d05de11c439e82ef0392211c00b86c723ea1acc29e86f3247e)))) (q (q (ReplayFast.packedGroup 6 0x2226444915e820f041c217842b1eed041e0838f8093c310bc2138ea48b9f173c8f98ebc863f194c18f49dd8a423f7a4ebd0630fad27560858b02939b2bb421e8b0693872ac40858aee908b15e442249bd845e2d724dcd1eb1fd126d61f49267242926b6780831c8a731b4429c4991932231824c9c54b18a126462a18c6a930f1a24368857924c61bbc3cf84b508a22114499c02f02a5214e35d86bd18d918e624e86388a8f30042a38bea9093212442742a5854a1bc2424c5af12651dc62bc85a088af150c22b470980da01a413d45cb8caa2cfa1bbca6114ce1024525433790aa1ac2178c2f110a50b7e2d685cb19021c2202bc6f905be1dc402b42df8df2015c2a9854b0766310a04ec6f90ee1015e02b8fa90df2027419b86bf0db6214485b8057148a13fc23e409d8df2015c19b86bf0db6214485b809d18fa339423e898318c9027602b8ad3066e1afc36d8851216e11f40f1929080af1be402b82df06ee288c555834b164a2db404e80eb03be0b943c8861310b62f8c35d86da86ef015c1a39125013b1be45558b6d013a2f8216fc6f900ae0b7c5b68aab069602745f086b5144603ac1bb8bdb11fe1b6c4288da10fda15e46ec8bde86ef2aac1a5809d17c2195410e42df8df2015c555834b05be0ddc5f042df95562db404ec1e322be207c40d879110ae0b7c34986da80af261c04e83370df21afc36d88510fda42dc4248a0d131e2e3c6ec80571725263e326821c9093193410e8848930f449404e49199e0a3c8434643778d6a340a04ec6f90d7e0d1c36d8851216e205c1bb8987013a21245c789191715027635f86db10a2205c85b809d131d21261828ddc86ef0d1c1bb884918c20d1c35f86db10a2205c85b85b3131d0dde35f86db10a2205c85b898f0ca220b42d6915f121607741f18377043a0a440f1807312322e3a4c7c98f159e2d045958b94931f457c542931903c22c4a4c6c9bd0fe1262e627843d18bd262660e822f1675212635f88490db6214485b89831729261e5ca84ff1481261607680ef141d0ac6158865a93070b1c95349138af2244a12bc64f04ad25f63678760927f0e4449f42ef8b160bba440c49d12f92156354888089ff0ca4721433d899a0cf21a6c06310a903d627f80f4826b018c09a412b869a04aa108c6c304210b3e01782ce86f71b241bd41f7868207da0c4c287031123ce03488f292ff06448f4497d8322165237fc4a70dfd001e0cb800691c7192c98244bd80d2238a0d8c19103610e068388dd486ef0e041bb84bc92f71be45c647718aa21dc2440c6af110240224bbc0612451214e4298c5c849b09343794973837616148a780d7030925a616592e089c7045c7cc84e31cb5259688c83c092bf12c437749598df225a22bac14f0ae9251e0128572926b1afc952492786860cdc54a4913836a168a3a2c5790e891a46348827691bb03c459e48c98df22e5a3a2c6a50e8922ce37c8c62914b02fc13c48958cae0c7a440c7fd0de520860618eae90071ad432990348fa7477433e88de8f2b01d43b4c0f100011ce67fd80f10e721e3a198d24b16f20cc45ca47458d561d14377474797aa1c0433a844e8e4f304407c43a3874619c4727471b8db22b52081c4d302051a6e8968c710c79145685785148d233abc13c46898da20e9437941f18062007c0f846798036023a09fc13f0c1d18fe2728e9c83b3076431f46698d5615ba2fbc6b709be1ac21cdc3a301790e661cc839b017916f62be8cf50ade01fc00b4467817a4b34233459389a615ee26580bc8aaf4b0c287453d8aa2152c5d945398af214f2298c56f0dfa3f14225844d24c9145606a875889a3035418e443f8c860c6221ac4d9257644821b2c1ab06c90da62aa876886cb13342fb435b886e09ca180c0890b160612137c6b70b02156c82991550bbe19e485089468307191418f409d8d6e16046d04073813a01cc3eb867f0aad01ce0c1853900e5095e16090a680e701cc6188cb50306027435b8581086a36845fb8b570596095c52b89770766329c2c086b7033247546488cbb045e13441b48caf0f4220c41b2425780e630c40c1843517ee0b2c04e83b3194e1b1435b85811b4232d43448caf23aa2eac45284db065232ec88e85ad236101ce0c185390a62060c1ad859304ae10d404e807304de0b2c180843f0596079419582df239e1e1c3cd8943196e32ac97184df116510fe23e869b17450eae32286650d9a16f421f86688603160435b91d484df0ecc9268b6f17de0794137853f12e61f9a039c3b3249a1adc2c08da1162a28045a78b27065609bc29f807284af060c21a853106b6164c04e86b70b0236841d9924d06021c9c1d585150272095c26d8ba1194a07941958cdc84af04e4165894304ae11f465b81e5143914565078a4d0af6295426d91d28757164c298809d07660d6c2c086b71b420c0439382cb249a1c6c09c83ab09b62e840f2832b239e145488443ab827202741d98943066e0b2c34881e521b20eac71d4691926a1a445d3471b8c8a19945078a4d0af60cac26d90d9239e16a438d8a528e4f49345b78bed0592079426d89431e822fca180d24d162a2d3459384db0656250c5a985ab060249b429f92c08d3708bc26f90090cee04cc21b836922f6369a12bc5ad045e095a348c5ab242d0cbe26d832e8b27027435b81830b0236842988b351706) (ReplayFast.packedGroup 6 0x1024715454786961b6456a864d01261ad41a5926b1fc616ec11d809d01f61be41d188470486151c18286f718ca262c4c48e068a8f2e3c5068b13171a2e4c3d8887e8a8313cc27a912b01e228e41f28a3a831f1b440c7430790b218ea049c093060e0e7411d430786ba46942a04093869608ec36c835d20ee469478d80930b6e191c1ac869b15aa150418b82d11f3a1eac36b903b034206942ae86070eb20c1a2a0c5b70c8e1ad45a98641055a401a29ec6d713c10d6e33c835a89ff06ec2c2889a86b706ec2c2897312750d2e472823ba24a08ec493834b0477263c11d86130b7608541ad8c0509fe2dcc5588bf90a7a151c2a082bd027a19742cc821e8a8f14fc5d285468a832ca40ef8c070db61f9c4288bd3216e200472581c1197a04cc6018699206513fe27f853d0a7e263c2dd8ba9047513fe4c7835b0b7617c427f8613047619d44f944ff8a82184c4c7835b180a13fa33ac2bd042a1b645c445f18a82184c4c7835b180a1b6c42890b709fe280c4f944ff8db6214485b84fe8a8314f4309898f06b6301436d8857104e2a7c5dc847d040216bc3c285f10cb210045d98409173d0d6e1ad85430a9a1a4c4c786750b7608ec29f8ba517d90d6e1ad898f0cea184c2dd821504761b642a082bd0f2a2e244f5479581e21bda2a0c35b0cea184c2a086f701e2289c1f28a248def23fc91b86da8d270d6c4c786750c2608ec1ae83e31e36260c43785410a9a28945f48795164d15062a088510db61a4c35d88dd1459150685b87ed088a13cc4f5929513f90d6e33a835b0a9a2dba1adc67516e214f423e8a090476184c5bd86bb0db6214441685af0c9a1ad41ad8b0f0dee49ac11691a116ed0d6e3098b7b0d761b6c42887ed0faa2dbc1f285411a2249fc5ba835b16ed14f64c785bb0a7a08ea33ac98f0cea16ec11d8bad142214f44f4861314361afc11d847d17061b6c42888570fda209c3c28a0f0cb20f942a0840114292eb64c785bb047614f44c786750d7e16ec11d8b830db621443f68bad153a2a6c1f28bae975b08ec33a898f0b762e0c35f86db10a21fb442b882708fa184c32686b5175a1e1432c8bb709923bac269904f09962a125d6cbad174e0f9414484fa976f19343c28659175e0f8c2f086a50de247d449f82c10b892ebe07684fa970714fc2a68543174a2e824c1c2bd0d0a12045a446758476263c2dd89830a7b16dc3268665170614f431d82bd21820cb42d883910ce9260e35f898f0b762ebc36d8851216e260a5d7c23b0a7e2ea636c8607174b273c2008671174a092437b4ba5a3ba10044e7866d00062dac49f84d30b492e8e2d790d8973303c495d8ede97130d544554b838cca2f525bec34b124d2de65df813914292dae0da8a4c831b06f40c6453d8b6e199c32393070cca171446f91ae88e714fc8db857912fa14f211dc05706ba11cc11d42a591c6012c0e1423b80ae20ec5b5805706ba0a9411f805716d60d74152805704762cd63328b3507a2272259ac665166a27225b5c05706ba11cc5b54a039426280c5958a2888e71ad433289c908e647525b5c05706ba199441d89c90c8e2da43468b171ca52da633f904913912d562a68d1096a743048114b51997e01d45ae46cd8cfe17920eac4ef03a90e9634086cc87370e941cd47258e4a48e429b4aed89621bd2549c9f915da01d45494b4f87822d2e34086f48d9b19fc06588d08c231994366861092c325848af4697847e1a5c41b4233846648125a4c645225d0bd626c82f496870e5c0a940238402042c0114ae595ca3b423a3d0a5113d1c066668cd908123272192c8f106490a963a383d10e01086610c838505491a5e3528696967f427c2d14b3b83461bca252c8e3008e070a01dc03b094919d633a844e966f1a2446849e193c20dd231ec18d0c79124e01583f909252cd62278b338dea02e46b449298db2154c49445ef8b5617ba521cc7518c6376452146338c6626c406791a29663154463040219e1210bc0104b258b023c5c2ab9130962b32ec648843d195d2c3674e80bc852f2b7c08e8296960f02ec10c446f83d211bc2b749238df22f6200bc923002e15c22e6cf510b9926f666d89bd186d2576981827691e323c466a83e507d2331a478c3e707d232fa117c8f1045e25720ecc41b1cee3ba405d81d88c831914320863a8ceb19d437a463f8d9e476a225c63f08962fea582c27504fa192c3054aa7954e14da530c4271e9128765308a1c96073b5c30d4a3d947a10c42198fb890ff01d443f49cd939a2c32555caab084e10bc7fa4aab9fe210ac7f642479556091a56ecd65084e358c0008add02c23742574d1ef1c4a109c7164aab823a2aac56e4ae5885e10ac7db4adf9c6a3ae47114add9bc2109c6f14aab824a047c6df84271b812a9e05c90d4952300bc1fc418183020f02543cfe11d6527564ea8abc950b237c4b249e1a15e0c5a225c44b0179091e4f082469507177463c412f825e3dbc0918e6e825f04bc0908e7494c310cc2188f7a94bb3da42158f6c843f297410f82231e6529767b182271e4d29567a9842b1e95294602783f88cbb19741c89158949b06f446840b1949a088c0584a4d9c0a047473a4a3d9f763f2251acf3708563cea50ecf7d085e3e320fac5dd03e9094678f8d8904a23d52500c42d1c6127fe7be84271f051ede13087b6845308ac11482251e39)) (q (ReplayFast.packedGroup 6 0x4ee1aa813a860f0c143004139821a06ec2358138860b00c492742cb95ee22fa11ec2dd1f9907de27f835b217904e636c85c9067207bc15b410d96fa043402b87310ace17241a5410d8272355c0864139827204340cc869d1a3504e6086832f027204340018307060a0b2c11e82c725ba4a4c0fb8a8a847b043411e929303ca0b248af876d251508f65968b23047a2ca43b7853f06c90b2e16582c725ba4a4c4f342cb93fa25445104139860e16b4086800306620d1c84983eb060a0d8c58c8b8517662ed4165813909b60fb21b1c5ad08160b2c5888b870a861b6c4288363152d102e2f88b8716362efc5bc84d907db36ac4b443eba1262c3c5b98b750a861b6c4288a9506c7205c4834347a126282c5048a13142a0b2c2f843318cda1f4a183c307021a0cbe32b85830e660af42358b6b0a1d0c1e0868d57060e04341978331002a0d1c5028b5b139e1e542a18b5e868f1afc18a88510f7e1b6a198c10d1db20a72197c10d1db20a7423e4307821a13342c1830708fa29a400a86bf1bba1e4442d87b90db50c1e0868003053b13342358b49036a0ee414e4305899a07f45b58936847308e405e41fd899a244c76c85830c9e095c3468475088e07f2152c44901d21aac4d8423d93fa1e54594410d8b9204320c6c1b50319043608682a51de6015c11e809303ba248c16386f9239e0fb462b423d821a0a944bd410d8df20a941a382a5021a024c182805703de0fb432581dd0cca1cc441d823d060e07cc026805126ea0cbc16391cf18c6151c636432f97b6151c5ee4305854a015c04986d916da1cc441d81ef1df60d4454c85670d2e2e5c75187b102b2236217ec65911110a9604986d9067207ba086c2a506860a94086809303ba0bf419782c70d7e4a44205879110b60ecc28986da85fb07741d98a2b0d7a0c14517915f1036215c2a586da821b0d0c04981dd021a0bf4511410d821a0bf6948878d1036119c2e9410d94520fac17e85d3144220744e787f3021a28aa152ca0925fa282435f809303ba0a9423e915f1036215c36d83310d6e160419bcda103dd0cc6509847308ae285c4318a14854b282435f82a5065f024c182c3bf03dd0a9650984570e622852049c2b700fa024c15286f918a90a9637c8093056e01f45ca82a5065e0adc182807d012631ac520836324c6307a152c2b700fa024c5208b95060a31ac02b8331086a2d0419b836305490c1e3558306886b01f415b8093060a2904198824b00ea015c36c8a410c8a19943e58be1172a31ac1a980eb021600047cc8d4e866f31844c88794860b1be418241c38a16070c92382ac8387070c47186ad003e1502182c3b306090a961528c1e860b0adc03e809314822e54182832f86822b3a182cc6101e22cc437b409381261b6415b8ad484bb0fac27c409384ba1adc04982b70b021be451d8b8d0766264c2c98da11671097604982b70df228ec6278b8d03ef15443ca41c38386238c4ef8e5d0a16197400d81a702aa4b34421844d0cd1063e0f0825c83170e740c740938126498c33940938df2062c049863d056e0cbc03e81f70592102c0f189ef060a242c40f879101d644820fbc5ad146603ac0fb8abe865f291461083b306c631ba0c5c6f9012618f433982b703160b24197840b03c627bc19b890b103e1e447fd8aca866f0fac565432f98ca29144c383eb01e210d463b418b984228cc60e85ad07d603c40c58abe81271be431e847d0b5a19cc15b88fb141a2e043688093171e0cbc589868907660cdc1d191f508ca19445c88b93017a1f2432c85c4865f2e041d9833717222e4c3d8832e812711f450c88152136261c04943378d6e137c3a283368c231b4441b45678c8a159c91686108ce70adc02b863d80fa1b641f6861a853f191405b829f0c79164e0f2834301d60c5417288510f1a1b6c40d868e8aaf19cc200450f9dd6194426485c50996237c37a450d8a1e155c929850c8aff0e541cb859288cf1724182444b8056112a00bc57f002d03d6035846681e703cc07a45bd814216f21d8c1c107610b6614c82d88cbb030447943838efa1e9c1c1464792664992320d2790ddd182611f8fd2856f239415b86d900fa0ce6775833916d63ec219cceeb057a194426485c50996237c19c42b791ca0ada1d5c66508020eac30d42b78db20adc001860905d21e641cb88d70c770d541e2460980fa0d2a2f8c54309ae485a15bc39120e223942f8829d01720d5415b45f186aa4b6a2a3c5430f29129643985850a622c32152c23f11c60a94252801b003e02cc2a086ad24ae277a2a0c0e91086113a1dfc6b7077d144e2a58a6e877f192c795434b8db2186a182c3e700e50bc62138f36856f4c441df81b503f901f6309912500f908ee8db88ba80fb263c03e4093971a1ec48e08b9280fb0d2c38d834b00fa4b9c11d830524c60d2c049807d0df2261c4298c65183a318c5c782f110921b6a049c34b00fa4b9c1a5807d01261af426b86db10a21fb437c854081271be45c88795147d01f636c834b01260c141ac85bb0caa08ec35a926b0746217c200851304920adc4ae806900f90c16049865506961ad41ae85b7054a49ac5b48609166901f603e88d081270d2c36c8ad50a8e0d2c36c89590696024c326854704761be442986d1130e47d436d8fe310a21fb452182f101f6150420f8c5d188231945c7898b060a) (q (ReplayFast.packedGroup 6 0x1b2401784e70a6e06841848112843718644a688b90b76184c638859f0af2161437485a50cb21a0411d830d0c0a3c6c8d9827d04362aa410f842d09f9086e10d8af913f22a4c3b4421b886e087c27e81df140210a411e821b1c1d0c3632c85a5129a22e42cf86e90b0a15e42dd861318e21a0411d85e10b7235c42f2423b83562eac09f8ae31922295c64e8caf0ede03c426c8c3106960d742f0837f197616a421e8623061a20bc41a878b0fde1d4c11d88ca8697295c64881ab07c618144a4827d16ad09e631986570b061a8434e85710dde1bcc0d382a70696133c0429115126e031413c42358796117c11a871900f10d1e2848ef6868728c420e92b1005e045c543433f803a4792193ce8108263f5c2f58f6685ef03ec1f98093064a1d74709425784ae4ab216bc38b05a214f41a3425784ae4aac16b8b2084af2c249558b6684230d0c067832917ed04ee067833f06522ab2091cba10a32310c09188e517d9048e56d857b194e04ec5a68593184e126465186c3058e0c9c10081df0f121f9c09182f68277146462182bd02761994287413b88a6328428c8c430af6329c56d86550b26309c17383270d6a12646518981194a16bc108813b057a0b1c1be83970aee23443c4868d03ba11cc15b4211858e0b9c09d837d042215dc32c878904ae077415b45938932328c361832708a63284326861915b6329c2c98b4d16561e4442d86db043a181a2c9c4531942186428c8c4307220b9c09d45198a3215ee22986191941146637c8ca688a71724039432795b6033c1938bec886f295421992d887bf3a84717437f86ba0092130c3590b9d0896340826117a908361aa8ae3157a2aa45498329086d07fe08a88c1022507ee35881cf01c623f209ad1af0b260f441ef864d0bc217140f5859324b61bd437980250cfe12d495986810d721b3c22985cb0c9a18640fd8b6306a2015c012857b026a173c1bf41fb862e456209ac64d0bc2184c751802503ba18641e3857b155607ec2e981350446089465c8ba7185a328c7d78fb50a321f9a0fdca9b15c627c45608aad15b60cac39c820d15b104d60ee85d303fe088c0fd8201044a3eb47d98faf16de28945e8803d093604d488445d39eba08ac1aa8f648b27164c22845c5a1f2164e25a86f48b1702fc757457b8c263ba22b3c283043638ca2a5c253233e06bc15745478a56045a114c229115500a601483068a8304e402b45319dae07ba074c9df0d5a03a21bcc6a306f10ace15984188a270db43fd8d9e8a17029c05283a68933184c039436d8932116c8ba42db86da0b6a27fc4ef039d08ce16e823289ef068c6ae42b582520ad40918db489a336c472f44cd9b164022253cf0b084e3c4a239c6510bd21a2c13e4467973604a43c0443f80362a4214bc2992145008e14b8be915ae29246428c8d0046321a21bcd930856365a21ac4ab09523f72211cb4701ee1d9426843eba0c61bba178c2f11e690e8e353843487273da42538f70845f08bc4f2435b881201d46d2433b9e0231c485142138caa44b410990ab014e1a4218dc96f085610bc8024317914a1a4216ac57d0bd90a3e36b82d4847711840b7413f827e2b8a067c23b11ca033c30c828e85fb084c277860e85eb231c24842c98daa0d6a11ecb5d01e2281a067c0cf0477239456a413f867e2eaa067c2c90af24c3406783230d961b8c2ad813f0a620c5c164853f114611cc11e831b0d1208ea11ec3e9125a20743f981e1088a26d4289413f8646172409f4127847a2c12067c2c90af24c3419186cb11461b8c2ad8617059214fc067833b09fe13341f49201103a1fcc28584d7024e13da067c6cb11461b8c2ad86170d6604ac06781fd99ee1a1c3ad40cf8a7e0e4c17a83a30b920f8c14883e90df607f4067892115c210dc17e43a3872603b42a384fa87272a7c57a8ac3151627cc2d581e508450bd64f389f113d227d41f480ef09ae0fac90542c986461b2c371853f11461acc16482f50a820e4c1d18ac9123e0cfc23e43a386460e8c18bc345062d0e8e32887af23fd0e4e19188a30b921b2c37185410a7e01cc09f83e908e63c1c27942f58646172436586e30ab60b24298813f8d96185c45186b30d120e8c1c9825508ce04fa164c3230d96185c371853f1146172416482f500e62b2448f88e5087e2b4a2a3c7f110364804552920b151d0b2619186cb0dc6156c451833b15e22a7c56c8aef15ea04ac20484db0d8216ac56182c91e4646222a0c4d909ae0cfc5df4531867e14c219dc33b153d13362668ad086770cec5654531868a2e3a285c50b1541144e1a28b908a170cec56644ff958e0cec54d44cd86762a92239c345067e2c4a18dc345067e283218bc33f171504fe36586b3027e0c5a16ac2d52385033e224857d136215cc35386ab0d5e42bc067831a88cf0714840811482570b441c5812b24f5115e223879e887f0cec23e44358d561abc21f440b867630fa1f6d2b704b90fae40e87f309ed0eae7a1842b1e890d96660840919910d8e064857a86b74a0c06a83188207134c14f81028697160c8e286fd01790d1e1c58f9c867301b43bf41498272015c086858b067202240a48841248e36820a4c3390292043219cc13900ae043419c864919ee1a8c2c590971db223b445d43398db204e402b85c907550cc63538530865f0cbc723819b1db50cbe0c981971d1d) (ReplayFast.packedGroup 6 0xc940928dfa864f0f5c1158287050208ec7b98f550fc620e488684590da60aac41f43259de202941934317818e3db424e80a5062e1f8c3f0910d0f761f3c88383251eb603040628d891de211742618dfb064f04b41c38f6f0a560b0a192c28705023dcc11580c71eda0c447b3803d08b6071c1e5870f07de089c4b043178456031c7b684bf08ba116c6c48f6701823d6c143832485ef031c7b68f71093a01746c480bf04763bc40638f6d093a1f7c407812d070e3b247768f6e847708ac06384c51ed901760638f6d1ee2127411580a900c20174737819b10261cbc3ef8811097e1164230845d1ece3dac29d855f0b1e145c68b405d818e3db47b8849d045602a405380a104763bc48c6803705c63dac1eb82f7101e3b2418b805d1d8a1c5c23087e91ece127c192c3111ee50c5e050822901ba343c1b090af0dae14ac2978f6f0c020c360948dfa85ef08ac0638f6d0fbe12fc24f84611ee60c447b342e3806e3d6c03080c71eda127411580a708ba1ea425f8ec50496093c3ef82291eaa203c04d90471d920dbc7b2423b80c2031c7b68f71093a08ec28b897f0456031c7b687df097e117412ec7211ed508ee7b8819100c2031c7b6849d0456204c95787df0abe12fc22c845d0a763daa115c23b018e02a412e85fb0455097611d80a904ba3d9c82585ff0ddd0976063842f1ed908ee0638a5c844317cc7aa40c7818e19fc7b940c79ee209747b7823b01923d6c32c80c31b12031c77880a50956064480d90ff05c6148c06380a9014a0e1c295822085c73bc41c381251bf60b0c28b852b064e3da212ec0c7025a3bc211ec07b00f2093c0ae907d1ea908ee0638ef1047608f47b484a901923d6c14380c31b1201840638ef105c644f4883825d05ed0c261618dfa84bb014401b85dd04ba07c4125807b0e6e11646fd850903d50bde03088130efa44f48838f5b0452152c78f42e3818e3bc40c88f7084bb0fdc1ec8459098637ea11ec0c71b4608f42958386847b031c778823b825a3dba115cf6d14ba10bc8258f6684273bc41c3812521aa37ea059c02f247a02cc227421193e603ac54f41e78eca3cc20e1ccb900b62c2a0dcc2811f8d05d60ba8da082d3128c6c8413b9fd62774748409d8a6614d427491c68057167c2c288b9129a169409d80930b1600ac0b4809d0d0206e400081c31c82389c71e8e11008612742308ec5173a3214524822b0f29070e33281b90d02027401581690b4a25342cf85850276024c2c585790dd222e470f8adf0aa232120dcc59f0b0a22e407d409d929a167c2c2813b012622e40f5402b8b3e16144a6813b012622e40f588b90b4a04ec36c802b037a2b5404e81b8805716944a688b900561b3407284b7090906e61ac8fd48057006401583f51ae21b320b4c8b90b3e16140c6413b8b3e161445c894d0b4a1b9c0e18169037204ec0c6c18d141e03b45cf418d930a03ac525413b838605a437385a5129a22e42cf86e9037216140f38b9d190a1b9c2d2894d1172167c0e181690dd206e430b81dd0b0a19640c690b502760b943c688270c32079c6458ad717d212bc64641b983d606e20c6c5a50b3e1ba40e181690b0a22e44a6818d03cf186434083f31df60c140f783171cc61c0c41c8ade831b16942cf81c302d215e42c288b9129a1b9c0c681e703d717741f941e78372186464541b984761b320c6c5c9031a0fa4039418d8b920fcc0ee80fb1c4e3894219840b191212541724169838607742cf85790b0a22e44a685a502d2172419281b903ce269c52f8cc3197e136407884f914f61fd46658791031a0d2417241e7837222e44a681690b920c940e181dd0b3e16143ae81e703d6097434a92730ba107ae64e81eb103e1e4417282e3019e0b1c60441eba04a1f1466d866319b1079e3f887f510361e4477041b982d2070c0ee859f0af222e44a68bc517622ef45d581b909b209741f687f108fa206c33187c5179905a60e1859f0af2161445c894d0b4a06ac0b48bc9143e2f145d88bbd175613641f281b912922c840f58213155106e645c859f0b0a1d720b4c8b9038607742cf85790b0a25340f3875d02d20f8c0e181dd0b3e15e42c288b9129a16940d581b914d6327465f92fb05ca1e3c3a8816f00e21b346b8853b01fe2b7a0dcc94d1172167c0b481c303ba16142d281ab0372324452b80fb04220b943c7875102de01c42308e351c3204d41db83588373253445c859f0af205a410d81c303721fd42a790ac8437334466183e5195d05a60e1859f0af2161445c816919a229d465780f103721fd42a784fa82d322e40e1859f0b0a25342d2875d03ba16140d581b90fea3f645358c9d25f61ecc1728c370f1e1d440b4816f02662d4483a8af904271a042ee8613042628f41118a1c837307743c882e505c6033c16381b883cf0c9453c8ce119aa136407884f90fea1e4417282e3019e0b1c60a41c38b3e15e42c286e9117225342d281ab0cb2086c11e832503ce29e46638bc919c2335426c80f110f613e44a480710fe21fd45b3827b10621d4c11690bb207a30ec0e18ce683cf16944a688b90b3e161410d823d064a15e432c81e7122e2f145d8888d08fa063456a835905ed079e4a688b9043608f419283f30b3e161445c80fb0eba37bc7148e251c4e078c0f38638847b01cc37385a50476253445c83f30bc908ee0728d712286))))) (q (q (q (ReplayFast.packedGroup 6 0x4b47b78f71032204946fd838701aa0034687804700ba06a40d28ec9002e3e642a38011011a1cfc393848d0a12148c039401187263da428b80631eca011c0348d0f02ba05fc00781d700660f1c008840d21fe1f0c14282931eb6344c7b940119a1e29742918d031d11003e7b480631eaa0a2c839933f2246004400790ff229608c4206824b14ba3a242914017834a3b2403181a91eca02dc02380691ee2064406a82e705a20b4c3b2811101ee03f41e3815d002e142403d8f5505160d7c0408c390ac63dac1eb8f690726148c383408186be018c2c6814080f73d94120824b04c6099c7ad82290bf1017602380690d5a1aa41c380d51a1e084c0e2830b05a20b4c0f385170a563d946c680f701fa0f1c7b483931d92142407980630a46103487f933f0f863d5414985071ee5003605080a5001a1aa403d8ef100ba3624040815d024a084c6fd804708450206006805d1b1203047ad80c71eda3dc424e807b1de2064406287570e3e3d540eb822101be02940538125042637ec16880470482020407b40c580ba362411080c11eb63dc403d8ef1001a02940d883af1eca0c2c109405d9ee2031c7b6849d0456031425f87e1220e017401b807880bb03646fd807b1de20174052815d02c2043a062c0c71eda11840628f6681b3031c7b68f7100f63bc424e822b007e059411e8f67018a35d403c40c580ba031c7b680a908b211747298f6a80f73dc400680a9014a029c32d80c51b123d6c06c8dfb01ba1d0403d824b049e07fc7aa8ec9032e075c120816301a23d1a03dc0dd0e3a029405380a90cb6362401b805d018e3db4136885d00f63d9c7b584591ca5037606c8dfb014a029c054865b1b123dc4006822b21fe04740948e6f1ede037c79c820b0a2e3da45fe80dc81b3029405380a90cb6362401b805d1ee2003435486af0456031c7b680a11a1e03641048ec9032e038c0af81cd0c020f1c0f981ed0b9217741258f6708c209b43de83ee82bf029405380a90cb636240308037018a3d6c0638f6d1ee2127411582291e3e1b4c39482530e220a1c14091071ee63d5442e807b05863daa071c0c51eb6029405380a90cb6362411580c71eda013402782291e3e3d9c3698253227609b202ec00d0d5e031c7b6855f0372017476485710dd215f40718d8902c2058c7788dfb018a3d6c0af804d009e08a478f827d1ece094c2308a8882bf00342af81b900ba3b240718d8902c637ec6e4815d0d5a1aa4687872681c700342af805d1b923b240dc815d017e3bc40af8dfb01b24cb202ec1b902ba003405280e302a60b4402e8d89017e084a02ec00d037205743fe8f6501c602940a9837105163d547b8819d018e3db424e81fb1eb60314778805d267e073c7b441fb801a06e40ae80e3014a054c1b88f5500ca1ff47b2828b1ee20674154824f018e3db47b8849d001a1ab435486af0456343c01b87290ece21841148f6b08c207ec7b3420b81be14ac79c41b983723bc4062823b1b123dc4105809900ba0b8c7b480dd81ba3daa105c0c71eda08ac7b8849d047636240dc8ef1055608f47b3800d0b1e145c1058e6f01be3ce2155c80d0fca1312105cf710152145c290820a847b11846ba902e83733dc40d581b88477031c7b68f71093a003405280c1017e3d6c7788191044208ec7b283af050a06c43aa880b101e163c17b8ec88477037c8654221817e0e1a105cd171ed107fe00686ad0d521abc0538d0f0496093c4568f54821f082c764400d818e3db47b8849d045608ec7b4800d1b1208f477880c51eb600dc06e8f6b08ba0b8c3d482ab1d89037601b80c51eb6043c0638f6d093a08ac06e84bf1d8a1f841149107107e092c127822081bb03147ad8061018e3db424e80a9014a0284687845908c20b0c5328f671eaa0f44729828108a2187417c876b21d6452c886913d1b6e00ec0cb8e6f00a23b2406e81fe85f30f447c5907b1e3d0b0e22c846110720f447b3423d818e3db424e822b05f2073e0d580c71eda029487f812d070e04947b78dfb01aa0b0c28b8705038f0d1c7b3410f9ee6043c7ad80c51de206e611580c71eda029442687df101622041c381250a2e0c22087c061018e3db424e822b0152029468782a9050e127c3f187e10fbe443488388130136203c01d819b1eca3b241718e6f006e3dac06e823d08b2118408990af1ece0c4c96981cf11f9003611d8f691ee208ac0638f6d018202fc7ad8ef1001a3dac033810f1ee60a1c7e3410f9ed60f3405f8ef101823d6c0638f6d1ee208ac32c810f03723d9a087c49d007a0db422d8ec50fc61f8408782270f761f3c14083ef12c21c3a0dccf6b00ce02fc77880c11eb6031c7b6822b038e06e47aa41c7809603040638f6d038e00ec1338de8807708a401d8f1e801b00340e3c7170fd2071a006c0c71eda1274115800d0989071e11580c7109a3db2006c0bf1de2031c7b6849d04561f8c3ef90ff038e25fc407800d070e3b2420682f78a2e42ba0e3c0c11eb602a46878285050e0a047b28f731eaa18dc0e384510dda1f720e3c0c11eb60a047aa82871ee6031c0e38f6c8477031c7b68f71093a0bdc18b8f6b07ae0c946c480c11eb60a1c140823b1ee63d543f18839221a071e04284770be63d9c11481c6864b3dc40638f6d093a0c9439187e904750c967b882f7062e3dac0638f6d093a0c9c7ad80c51de2) (ReplayFast.packedGroup 6 0x3ce40178d0f02320e8c217841d1f3601ca007c00700123bc4687800f1bf604740948e6f1ede0684026400f84060812003cd0f00223d9c0138e6f000e02e4097811d1bf6142400783cf14a2419c20d85b518220d1a007c0111ece009c73780091de2001c0cf8ec903463d947b8800f0172362425d8f6914ba14840148f6b07a2048c87a861d059a3d5431b8404805311742504007804e04bc0088f670052009c7378d8900123bc40068d0f023a37ec02782d91eca00cc0df82f302ba05ec76486eb1ee2034c24e800720e63dac7aa83d10c620a541328763048900ce68780091de200447b38029004e39bc08e8dfb05b2142402789c10201009e01480111ece0024778800d1a1e068401383dd023204548578dfb02523dbc019855d0b021b445ff83b9030e06fa019c1a1022a00bc00d81190dba190c2ea851b07f1009e0048ef1034200cc86a8dfb004e14ac0948f6e804f36240048ef1034200cc86a8dfb007e0d8476481630052003c28b84bb1ed2009c7b58a5d25d9009e0048ef1034243546fd803f06c23b240b18113019a00bc00d802d004e3d940ca90731eaa0a543b18076804f0684089802700861c4a019cd8900223d9c0148033008205746fd803f0a2e018425d80091de2343c0948f6f0a563da452e8f7107264bb47b5806f07a2017416c8f6503ce06741458051102609447e8405d80123bc40d0800d0e76010e25a8400808337ec14782e700123bc40d0800d1a1e06fc4518dcd07520ee416b875d1eca105c6c582d31d92058c2e08f55052a37c47c890c10126192c81a4033851e145c0048ef1005200447b38d891a1e013c020803300d601b40378ec91eaa3dac021815d01ed010e01b84bb1fde347c38e8f7321fe0c447b48a5d17f9010601b804f0a2e12ec1e883cf1ed63da452e92f920d500ce02782d903cd00a60088f671b1200247788037008205740198f6f025e10cc0948dfb07ba00a428b82cf079e3dac9768f6880530024778804100223d9c0198f6f025237ec09783dd23a21b5c06a8433009e05746c480371a1e010c52883f70a06116403c871d221a1b4c0148228809b0f3c105852b083a04641d1906080873d6c6c485dd0bb23c7c114827d109501060088f6700663dbc0978129259637ea019c0111ece00247788d0f006608a42ee8599066d00ce7b8849d00223d9c7ad8d8900c212ec0198a5d06223dcc14380410c4225dc8cc824b1e3e11645414041832e066c7648eed1cdd00ce01b8634802310bc6c4801100123bc468782d91eca003c23084c10fbe018425d8d0f00663dcc149809b1ee100ce68980178b3200aa008cd891eb6005c3dd8f5b1b12005c23083e30976004403781ad12f1005e230871d0fa21f8c41f80410e2a092c1278f1f1ee63d540e585f30542090c7b5861d088100467ad846100860f8c03080091de243fc88686d30452089c0088dfb009a005c0198f6900ba0f74297852b1d9901766878e6f025e01740c48f731ae203941e384e70a520fbc2e4830680bb066c7b840339bf6002477883c90936103c082870507de1b0427885170b5603e41ee8f4f02e239bc4118ec9032606242f740179bf600bc06680d501ae39bc764819303123dcc6b88f690792126c207870507de1b042c885cd0bdd00460048ef11a1e04a408e8f6f1cde00447b4820b0a563ce401780e120c21072008c3c90e0a0fbc28b85c91df63ce2007c49d1ee100260d58125025a0e1c6fd8f6f01aa0044004852b0a8e045416480b9083d002600881ab025a3dbc7b881251bf60e1c06a8f6900123b24019800f01f613c42848dc91ece148c01e83c901ee2d1c0238d8902c208d41ab84611ed6116411b8f6c801f06a40ae80b701563dc40c880d5068e003c2088116801f148c7b38f651d920e4c7b480d51a1e145c293852d002e3624023800f05d6444c1d64033801206ac0968f6f002204946fd838701aa343c08a85271b8600cc6c48069008e16fc44b9259010e186a019cec907263da47b8819102c200dc06a81150a2e018c006834700f63d9c74082350f8243fc0198f6a801306ac0968f6f072600447b88191024a37ec1c380d5001a01ac0d28361215e105c28b80091b12018402e815d2472054c83e855f07323d54957858f051a20347b987e5013e12d47b68a5d1ed6117425f400980d636340bb80090732170c0fc405da15e145c7b480d5006e01747b5834700f63d9c5fe845f23d9017603090af0a2e069406a800d068e01ec7b38e810f8243fc019d1070f8640bc13f890f1ed900460d5812d1ede3dc40c881251bf60e1c06a800d1a1e1abc35486ad00223624030803700ba0b9c18582d105a63d941a38f6700f602847b48393010200cc764806b02b615840d290af17f60574225890f0a2e01dc3008f6d04a220a2019c0371ee206440b0823500663daa040c0b704fe07143e1851721fe3a02019c1331eca00dc7b8803300ee3d54145808080ef0184120850704963dcc03b82930e15028629590af1d92058411a825c80f703541a38f67006e148c217852b0e423db439690af1ed62d1c764815d046901760088d89035604b47b78f71032204946fd838701aa430c1b08f990a8e3b2428b8f690726058401983470a4500ce0e380179d923d9401b80611ee208d47408f6b21fe4cfc3e18f55050a0a4c7ad848f1ee5004635686a90356)) (q (ReplayFast.packedGroup 6 0x27e0ae83ff0eba03ec1aa88bc8137070c20486ef08021b443808eb1181a0f945cc407f8c32263c00b853f0b4a19fc050406f8c32184c0e1807b131e200c00b864d195e32ec64e85af175604fc8928a5701e201fc29f85a509a619fc34586ef0d221a9473c806e80ff2eac26c90ad0ebe1fac618926d0bcd01664c788030c32184c0e1800d002e01ec02c8caf1976327458a8bab0b5e1364314882f10661fbc3ed88070ad247c40cb807f0dfe42b40788a5701331614581407fa4fa344425d853f0b49016630c898f0c26070c00683ff002e01ec204805919c6336c66f847d07ca136420091dd0cfe169447a853f14fa29a402780fb173222f43af8c1906b20e2c61e40598c32184c0e1800d0812263c401801700f616bc03f87b5087a100410d86590cfe18942d288f5105e14fc3f7805880ff186430981c30b5e003431488330fb6109c006842b08c501666688a75088a2f12006c619002e003402c80990d16100403f409980b2184c326868d08024ac202cc98f0c32005c35a86810cfe03946b885a511ea14a4295801f07b6139c35887270e6a0d5417d9148807b184c8ce85bb18e100364c786191006005c03d85c9013216942d089d30cfe1a2c2c2809f00fa1774410809b007a154c02c84a72006369480e800d023e3b8c91c8ea6807b026c03380a32006369480e8f13203e3f0401e83cb08be06440b48b651c91028e2a88931192a10f464240a18802181a04fc09b162a016c4e6409b9e1e04b480940998c9a1ad40f4898f0c32026c401801711ea03ec04c807d0eba378c08f8dc08133186407d804f0bba026470a85cf0319026e04d898f002e193435a81e911ea03ea04dc98f0c3215740278803002e193435a8cf7013601f404f809981320d5204fc75d1c29026e02786b50bae370c04d8efd024a385204dc2ff06a902664728358812f0bfc08b408fa11e47641f28122810f23941aa408189a60b040654017802e1ad404082d90de9020634080178c9a020434680171dad020635a864d209d01ee35a819900f501fe2d280a30b4501ee03f801f0b6e01ec33386b50cca2724156844e80df32445ab8a5700ea3274326806f0cf62eaa03fc07b169201fc2db864d0cfe2f544e4913f065a0874306407f80f616dc33393070c9a1ad4681807f09a619fc5ea89c9026a1cf408182ad043a07a422780ff09a101fe5a4807b80fe01ec15e868101022f5400e90c1072204d2040c07f057a0cb42db864d0d6a0204795860c81031a045ea8225227d01ee03f80810c9a16dc86b868b0d0222bc84c8b17126e01ea040c07f0b6e193486b86b50d020ab4599807a80ff1a044e4407b8b6e19342278e53065a08942f0407984520832037c01b005e33e4306405d8cfe00aa00cc05d0afa14c42be8ed7003101b65978a951502079455b4069868a316200cc06903a2009400c857d00da053c2b940198c9e15f400c406d80da133c03481d10afa193c02e80b50dd6025c037838d15aa0d4402b82571a1901de20190ae80db01a4327805d00da15f4248847501821a34335807718e6246203bc05d0c9e01a4036857d08ea15f42b781db0b7901be37586a306e5006600c8903092501b60a6837919ed01ae56a805706a2095c11482f115c501a60348449004901a6327857d0dd601b4327857d0d421a8c34e857500d201ac67a40698d4215f42ba869d0d4601b4034806b9b9e133a034c6a1073e01742be86b30c9e11d424580a700fe209435b92f50485017602e857d0c9e48242b7405d854a0092027c0cf16fa2dfc0678b7d15520ca455e404d81da03ac5b94047819e250455640438dde07dc020c6a7094900fe2c18470807719644b04039808e035c0bb80f680134b4c00440378b06161404940338b4e00a637782a70de5009e07e8180802318dc820400f87fa1142006c1610469002629d8532800f002477880071eda00440978f6f025237ec1ee91d10dae00340d080d50cbe343c827802902ba009c21d8f711d92003c6c4803724a23bdc7b382351ed611b411b40298b360da426e847f0a663b5c592402785e605c416b81528023002477880070b3a3db2007c0071eda0024778859d1ede04bc09480291bf5001e0078011000e0024778800d0b32160c7b781f90619003e008800f1ed2126c00384bb00123bc401c8a5d0066003400880091de200e40df802701320ea46878007001e3da412586eb05ba09c47ad822922ae00ea01cc00f1ed2002477881a11cde3dc4290801109762974097811d1bf603ec2aa8122804f00440078f690936001c25d80091de206d452e80270067446c1348a471bf6116400d804b023a12fc7b38e6f0fc60f2428f40279a1e001c1d4800f1ed2126c16e86eb1e3e09ac1388f5b045243247aa4011800e002477881731d9205f40078f69093600346878f710dd6065c0088f67009643dc2448f75011e00ec7ad826b221a1f347aa4011800e002477881731d9205e46fd8f710072003c25d8a5d1ed200440138f6b0ac6144a013c0091de2001c0be8d0f0dd605e46fd81731d9203440ae800f1ed2126c23d88a104663d54114907305b23d92008c49b0c69003e00384bb00123bc4687800f002237ec102911b0cae00a4097802708f21baa014c04702f241aa013d11b008e05e410291b5218900460078f6700123bc408e81291cde3dbc0d0852b0416) (q (ReplayFast.packedGroup 6 0x35a414c82a30ca207c40354013801e24dc37784b100521bcc2bc80db002600760d380f48027003c49b86ef0962003441d846b1089003e8db8579001e004c0b890090ae61a9c4428032802715e400780db001a004c00e824d0d4e133200ec00f076203ea009c00f0d12498c77f8dc901f5003e0079263236e1b4400e803310aa496c009800d008a15846c5802d008501162bc8d9d20121a84841404386b226b200ec00f0cde3672009c00f1b3a19940078539236e15e4238856b0d663674368800311a62cdc42a8987017e0cf43709027087e0c6400e833a801f15e400786b321061f5a007c00d1076015c00185790386010c0d1800f08021bbc02286a70d3a15bc804802523f2142c1d380bb054606fc0208ad506a6057400384350332177c2f58ce91b063f6c6c98fcf11e208f2007c0430346003441d8057236e15e433782a700260dac38983a70b3e2b541a983b1004a251c10b80070eba09cc03b800e808b068c006883b00ae15e420086ef0d4e1a742b79009004a47e47c48f870a1640fc1d380bb06a606fc0208ad51a0604ec2108b608087003441d91b70af21bcc37a86a70d3a19bc338856f2012169c0128d8b005e0114228404182e60ac2013d00d18b201a41998b6c801f38246dd822313a900368db8043001a06d446b81bd182e02f2006c043001e07042bc8771126e009c02087d708021bbc32086f50d4e0e5c49f856f02a63bfc33e802d001a3dfc5ea80b30ab9010602084d3126d01060078043127e35740208087078501063418936804f24dc013911f0de61bd414d80c90081009e49b8043001e239449f80c90eb6009c3eb8354804f01648db839500860e5c316800f127e19f43a288e503821bb4013806f1c0217dc317809a80df24dc3b8857924a2157421c855724c9009e2bc8937001e010c49f80c3030a01642b6867d0e8a03240a588e503821acc2b580270d62007416d4059926e003c021893f0ee203243ad867704e6462a021c00f038215e405d80a90172016449b84ad098e12c4021879e80b30ba405c80a9001e23940e085790376115c3cf8091095a12d425990db110a1bd435384cd076e0ee4016838519f2024c03c400f838246dc2bc813d001e0164037807d0ade01ec05c84ad089a12d40a989370dea00b400d860307723cb477d827480f715e40e0800f00b201bc2b791b700fa01ec1fe869d0de61bbc20a88d70c6e0aec49b80c307a9016600788e5236e3f140a3807f02ae1d6c36f8081236e3f14007814700b20e540e088e500fe18b40ab875b1b1a06ec04c835481374c3c22840998af21acc2b58126810313848db8fc5001e051c03f81570eb6137c272918a80ff15e4198895e80fb07042bc827920a901ee2bc81c1001e01bc2b78451005e054c6c580a5150a244a037c6a709da2d0c379400f8af240242b986410d4213ac81c84b5001d016688f8aed02ad00f62c0837a806b095409c402191ca04e200bc9531e320f0200ac67f0fad0036323803480071ad4326926b224a200c010807d001a0ffc00b807b00b2005485f928f08aa00f44728b4f072e000c040893f074a132c25c403d80f6005c0108059224a200c03e8619002a33e40ac807f131e0f4c947803d08fa177400683ff00ae2b540378add0f2a326a00ac07b002e008402c803d0c3211f4401807d03ba263c00a805715aa496c037837d00fe1e5461a9117199d0056401802100fa00f403d847d002e077447291ff002a0c8c35f929100fe266201ec07f0042263c30980990d7600f404d8c0510ce24d41a087948137033c47288c90f2a22ca04cc07b002e008402c9125100601f40ee898f0df200f404c80cf11ca1b6c42890b71002026c5c68b93171e1ec48e0409ba23a1e5460e409980f6005c0108059001a0ffc401864d00ae15940578b4f072e02642bf868d09720ed41e2409980f6008402b8017169e0e5c02c80af0c3219bc31d4059a4c6015c8be8391169500f6401802100fa17740ee800d131e184c892805900de02642a6809b14b627dc5168a1b07ca0d0435f88a90079026e3098021100601f40ee9125131e00342ee805900de026403d80570aca3a8c2d7809b13d2285c5088a09087a0f941008f7881370034204807b0042015c892880300fa077430c804f0d76153436d87e7013628dc4e78a6c813721443f6884f09b2344493683e5144d02665278a53141e289426c8ba280df449430c8803004201f42ee800d0da22394377867f0e1a239406783ff04c101661ff8a4b14b227cc5338a6306ee284c35d85af087a10041a086590d9a188c29f81d2807b294c5aa8a72804300341ff898f0c26186440180170042330c6488cbf06ca100404d8bb10cfe057407885a50a7e013c07d875f117a30cc93183548043186430981c3001a01ec02c822d00de102401e8cdf0136008423e403d8c32184c0e1800d00b208b40378409007a026c04c8a708137186400b84010cfe23d402d89f8807b186430981c30b5e003402c822d00de10244c7807f00422f145de8bc3087a13641f2840109e619644c640218c32013c00686190c26070c02c822d00de101c2048065131e200c1ff80170c9a026c340803d0cfe027c13b85dd00420c6c5728107032216541419126813f1864309898f001a200c04d815d07fe005c03d809f24c61a244de822f074a03c496b886f15d1) (ReplayFast.packedGroup 6 0x5c8d28215002610240f584fd0776169200dc2ed0099005e2f280128003007401e80010036005c0168501261900b6000801b112a13842c0813d0a19005e019800109c2007428b90b5005a49248b18016805b000400d803309c20074016810b09a2371c44a804902c6356430283888093042c728819f11621472016d0b520a600740008033152a03ac00d8dc702123b4c55a824b06460ea426881ab076e0eec3d984671c220a141c182ae803700cc00084e1003a145c85a804900a6006c54a80eb005a185455c80130142486200dd0b520a6007428b84e1000200cc02480530216006c6e380eb09a20eec741806d1ab209a4523804b1bcd01b603a8253153a39ac18f81ee80a7492408b89530a2a14448b1886e8037042c28b8a7f01d6006a024c03300020074024810b00a629fc09881ab00d9014e85a9053003a000428b8f9909c20cfc41e8049021639ac029806d8b021682029c3bb223635641298e828093414c85a8a9501ce1384191801d000200cc28b8f99067e2d1c41e804900da0b943c6881b15022adc777911b1b0a01d4557915f03062aea024c0e70a2e18541f88013083a12f40248aaf15020d6c55c40498a2e042c0438aeb1ab100ce000858109c221ac48d401b89c6371a000c4e100b203ec00e8517216a01240008a9513d2042c6e381170232254c00d4001a16a414c00e851709c201240298059064600042c185ed257227ac44f87f50f220b94401806c800342d4829801d0a2e1384024805300b203ec1918f9722a21fac3c9800113d627b408582c72152371c1be80328003007485a90530a2e138402480531f2e1fd43c8875300b203ec1918ddd05ca2abc0ee801700de000403a8685150101be038816f0356134200bc01d0a2e42d408b8953002e1452029c05901f627cc4e18ab1153e04c46e381ab022e046400dc5150b42006c05285830119012600e803d8a92004a019cf8900660dd2017c6c10d8a2ae2016c1ef1b8e37dc085806c803b00b400e803d009200bc7868afc805f00b400e802f15de00f402480530c3e2c0455090b515660b1c35982ef0b5a2b1426a8afb05aa2a340f283fa809300b400e802f15de0124029c54f0245012601e8583003a00b40248afd005e03ec5508aef01de17b40f78a8d03ca37da024c03d0b06012201ec02d20a60074550802f15de42d4559832315ce0b1c09180ef07ca153c59e402f805e16240169053003a2a8485a8ab3058e0c8c35991d516024c3476b8a8d25262bf2017c01d0246414c00e802d0c322bf485a8ab30c2e2bfc3618323154227d40758ddd0f1a206c3c382c70f8a2b9c2c382df03062c0200ec02d005e007401e40498ca6455201ec94d0c3201248298323216a00f402c861715622bcc1488af501023772024c4f101de03ec30c801307e60a4424b402f805a007436490b50092029c30b802e8093004c02980491b9a2a7c02c854f07be0f3c30b86191d523ba4212404980a6120400989e90d9242d403f804900ee2a7c2a7806f0eb101fe30b904c80a7004c75f8a9f00b2153c71383e90c322a8a016c6170059013626883bb0135005e08b801700364c02024c3610a6900b600e90b5013e00b4073809100a6012404b8ebf051206340268201143a028c03f40978bba014418781ee8093014c0738049012e17741828ece812f014c02a809101ce42d475f8289031a01341008a1d01863abc2419154809b013451480ef1411014e8298097012204a410f402da16a0bb404f802d20a6014c04bc3b523b9014e029853480df1b2485a809c80ab176c03740538d9242d4829853309d2471c86683c0805b027c364801d216a00b4017cb4701f6106c26e8aa6805b027c36480550a5e42d4829802d00a600bc04c4053a0a642d48e390cd22b100b604b83611dd21acc0168113238e433405b80b908360f6c1de83c10e561a0482f402d8d6600b40178cf901be014c35883b50c321a1c1c081d90b8d025e00d801f1bbe044a02ac09720a613441dd822300a9028e8fd86190609025e04f86c9003a1acc05180ab209a02b404b92be815b38147018433002502ae36480a71c0a37fc216801281470074051807f0025029e03b80fa8147004c50e91fb168e37f42188e04814310745188eb4813f016c091409b856a087a04ccd7123f6132204bc0d520b63042048d0b505d9021e08584090a920d0c7538f991c5d0206814920080ff27fc218842d1eed00c620e841f00622c1a03ec07d07c216042a0853f0da245843b0407d800624a203dcb3b0b45015602a80b080a7014c11382231bd501e614d829680ef1374299405d8dc20174200406f8ca207ba035d15f08f9010602081730f8d01a600a802a80b3084407680ef13d1011632b92448083067c0204043815a0a7a002c0c3000900ce06f8096805301440fa401d8a0a161435985de8027000c039400fa01606dc07381330f0500364a1800d001e19fc49b400d8af21bbc353856f1b3a1f5c0078937003a004c3b8800d087220ec2358d82803b15e425684b10c4d004e2bc800d041e003c23580130af2036c007893700521bbc258801d108900a649b85790d4e15bc5a39264803b003c37980290039004e0078771126e15e400986a70d3a1b1c36786d1133e15bc74e91f9095a11bc84b85b1163a114402180030065010e3538e9d236e0daa019c00d0dea)))) (q (q (ReplayFast.packedGroup 6 0xdc4be4009801e00140318067001221f4001896d11f2004402b891d0292258c00c88d50b66259c013873111ee3b9200cc06100ca3f2c3bb92748023184447c800312da002443e806300ce25c40258e1d11aa20cc2d9880712ce3654013400f800a033c48e833511690026031806511f2003c00e80391c7624f4004818b12e1002600488d511f2012c0084009801223e4032800f00c600e471d893d003225ac019889512cd00e647c800312da078c45a401d82ba00140868011800625b2007c005019e0cac48e400991f200140ae800312da0434067809303ba018c0328e3b127a0e740c586d10de200ec4b84005808a001400788b500122354001861712da0d9c01e92991d6d00160048005119e0014004800311ce00fc0318061035e007c07581670e9a1e2c7af82e4800b011430c8005002207940ef88c2800b001400885c9009d00464538061009a0d9c3cb890c800b01140018617001207bc033806100ca0d9c0028d791b0244b46bb80111b0e17ac7748d7e8023004431b8024800b00240f7803f001e018c03380051d8e00e40208136800b002402380050bea3ba400e8072807f011c4388009008e21b4022806100ca000c30b889306ce3f2c0f285ab1e5d00ce031806700c21ffa004c095001201143598f2a80130114006804700be018c033806500661d343a787490f1620c484d879b008636542b489010d2a136c80087d71352251432c8559007e002431589b280870034023800f111e25ac48489ab200203c44a591f724c624aa019c00d008e018c03080430066223c4848ead1355010e023800f00c6018443e88f91d5a259a019c04700c601840248871110e007c02180ef10ea23a4019854510f2211c445404f80062432026c617008b014c0078975008e22740318061008a20243a98049835e05aa023c06300ce013c2c280470ee6426c415800d13a236544db86b7000647544ed8e1d13c5011e027804711de003c4ba80610006276c12f88cc808f00340278055134a0124033806113a2013440287d91062011c4f18b4513b611a41f38994808f013c70e804680ab0124027806100ca022478689db00aa27440268805106238744f1823f19da340a02ac08900be05340418301069a19840d9844704710126027895b009e01243d18807009a014e00689d0809b013c022c06300ce36544db83b316b22712021c06300ce365490e88b6805b36544d7400f801e013c00780010a7e010c016891110e24554076857911d22422016c02d0002156429f804d008a0154029404d80c60184436804d11c10156359809524d6018c03080ef11d2023c44787f50ea63ab2029c06300c2220c4cb804d8e8e3ab2021c00f0002156c03180611202221c00f8042805b00042ad806300c200b4480801f009e221c021c0eb006625140958a77124900b600085590a7e1acc0168043122233dc4384043800214fc2ac802d00c2019400f80ef00664a6c02187f50f224aa4026804f812a314a026c879025621d2021c0010a7e03bc47485590d66023c84789bb137e222c4cb865322c900b6016874d0f161fbc02180f109ea1a6400f82e08087227c482402d80c60184016400f808e013400789e31c3a20cc021821d136d013602388cd001e278c70e88350ef600f432888ee807b0184032818e801f245404a803d11de0134007889d00c6019c03086eb24d616044e887ff136d013603080650d6e1ad448a89b713b6010c3bc8fca807b003c44e806100ca0efc32589b700861e8c024895b047e00f4935837919da24540a8932d01e233c201ec89d00c6019c03089d11b2a20243a9803c8093400448a4043801e227403180610ea200f67568914801f012402689e3163e1a7c48a803d06fa16140dd805f23fe0af41918667009e256c019800f01ce010c0e480bc809f192c11f82ca809b2454024803d0b0a06ec00189db1c3a20d43d2900112b60e3c1c68da10d4621a447a40498092278c4778915008e012e03080651341012646688ef224a276c01e858503c201243ad832300c601948ea891503de342c71d8d0506de256a024d12513b623bc0f0806100ca0aa412c8775103219144ca821d127226da01ec03d1229011e00189da807b06ec8ac803d12b62704191911f055206ec02f806100ca23bc46681df02360b141ba8373028a0a541b188f4807b447c154806100ca40043d08743007a096c477403d83764562019cd6b200100c604a8e00805f0254045402d81da05b2013c00d12d5008e704811d1cf9007e00f8329009e008c01386171549009e191801f0652013c45180231542414c2ad8a9f09ae004c29f86c50216102429287f90fda227c90689e9252e2a7200fc0cf0046013c00f86171571007e0278027003e013c2f18023019e0c8c02388a320a614fc5588ab3005e102444f84d70fd61fdc0908524804f0c8c43b401f809e1acc01180cf0646007c0fe89ea80470ccc02d8046803f033c01340098d9e18fc30483a10e4a0024074401d875610bc530401b92aa27ec0f08058800309bc270801d0a2e414c85a80010606254c4b285a48003185c1908001003a145c85a801b0e42107c0188a31083a4ac4054801f011a03ec28b805b0045006e000801d216a006c02d8ba719324ae45f9401b805a03ec35984d1209e015482980fb000242d400d402da0a60c84000801d216a) (ReplayFast.packedGroup 5 0x63eb867f004e00542ac800f13ae18540008559001e275c17483050831003e000800f0062160c009855b0002007c0f58018801f000400685590d8e156c01e8013001e004400f801880230fcc028843f0b06195c17a400f8002004c00f85dd003100262ac86c710ca1a2401b400180560afc015800d0d8e003c00090530d16004430c861723ea017400484650f5a0fac00b400f80560034363855b0ab200cc2c285990b2e1bcc8fa80fb0dd21c2403c86c7017a0e6c8eb83a1007600b4007827a805b004c2438246801f20dc007402b8ca200bc015802c805f00bc82980010672009c36380c30de61f5c258839b069d00be01785810b0a160c2cc85970c2e007c00985590d8e0fac00c8d0120ee029408a800b8dc2002a017c02f007e007c009855b067211c4363861907e6185c1f580190b3a2cfa01fc339123500ae374827c804f00ac3eb4021804e0082007c027001d00f601384fe8077009c1594039804e0bf201bc027038900d60138c108067009c6d04031804e0b72017c657005b1bac013c69d213e491c372868d0cd61ad4359861a800b433c00240258dc2039445e402183aa086200ec6c71a361f5c47284f7015e2932002c0052245006637085ce80131b1c8fa846b123e002476c84f7247e02f2008c689069d003e30584ef049100262698651010a268a002c0050df20014031806500120044001800f004a008400e892f00321afc36d807d121a273c71d894e804300140108008804b00240028035000a000c00e892f0d7e00643228011043a1cc44d789bf0a861b6a007c02500060014004801d027224bc35f801903ba004402f86db0a7e003c03e4025800a00240ee805f053a0ada00ec8e500110066002892f066a230a008c00910a2000c00c802f105a1e743a5801d1c3a009400281390f3a20b470e825500210096002813900c6018497b8035113211f475689b2803b018c030890d003a26bc7568893012a484a00cc851100200140318067004e00c400c8025027200b44e3402580ce018412a8f6124f60e2c38187b703de3bec1e08025033e33bc0ba815480632144400882d000a00c401b8033027100de0318065138e27646ab899d20661a548d04033819e009c0ee882d0f3a205c70e806b00220c5493d88eb1df63cf42d982068063214401381dd216e09540028139125e4a1c4864027905a2004013401d91b6243200cc8010f3a018c03380190062400400e403190021e744a290010031009e002806300ce009c70e803513960adc6ca8d571365009e002806300ce271c6ca89af1aae00c4049401d9b2a252a00cc06300ce24046ca8908802311f48008956801f)) (q (ReplayFast.packedGroup 3 0x160c2d1889116d61f5a004c00f0ab2001443280150ab600247e2801d00150026006800f0ab61b1c00285590c2a00840038a31003e1f5c00a8013069e1a042ee85d90baa08a400888bd18a60162003c00f003e005a002c00f0dc2001491f87d7001e15642ad800d0d8e009c00385d50031001e00286ad001e15642ad8411087e0062002c00f0ab21b1c3eb80e524c61a24067923f002a156c000800d0012004400c86e1019e0b9c00980290d0226e451a8027063a001c7d0832f0286008c24e8283000a159a013c5fd0071006600780cf002f005400985590fae039400c40118026494401a899b1dee0062007c0690fad) (q (ReplayFast.packedGroup 1 0x3c2ac80050fae1b1c00a80130ab6000400f80070012110c15c83f30b06224403d800b069e03940128a3506d6006a005c015000e003c2ad800907e6) (ReplayFast.packedGroup 0 0x400188c48003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34366 : (runProg 6 (evenMask 217) (s34366,get4 s34366 0) p34366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h4 h8 h12 h64 h76 h84 h90 h94 h100 h111 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7798,(R u1 Z4 1)⟩,⟨Z926,(R Z4925 u100 100),Z926,Z926⟩,⟨Z1766,Z5464,Z1766,Z1766⟩,⟨(R u116 Z2649 116),Z7101,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,(R Z4076 u100 100),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5058 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,Z5643,Z1963,Z1963⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7242,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4275 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1372,(R Z5161 u84 84),Z1372,Z1372⟩,⟨Z2169,Z6210,Z2169,Z2169⟩,⟨Z3321,Z7449,Z3321,Z3321⟩⟩,⟨⟨(R Z699 u94 94),(R Z4480 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1559,(R Z5327 u90 90),Z1559,Z1559⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6953,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3547,Z7613,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,Z7833,(R u65 Z25 65)⟩,⟨Z975,Z4952,Z975,Z975⟩,⟨Z1817,Z5517,Z1817,Z1817⟩,⟨Z2738,Z7145,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z318 71),(R Z4123 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5079 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z5674 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z7269 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),(R Z4324 u100 100),(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨Z1393,(R Z5206 u90 90),Z1393,Z1393⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨Z3378,Z7493,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),Z4539,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1595 127),(R (R Z5354 u90 90) u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z7016,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3594,Z7674,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,Z4985,Z1070,Z1070⟩,⟨Z1894,(R Z5588 u100 100),Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R Z7167 u111 111),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4160 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),(R (R Z5103 u84 84) u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5723,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u57 Z3032 57),Z7303,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z623,(R Z4376 u100 100),Z623,Z623⟩,⟨Z1409,Z5241,Z1409,Z1409⟩,⟨Z2244,Z6894,Z2244,Z2244⟩,⟨Z3445,Z7533,Z3445,Z3445⟩⟩,⟨⟨Z811,Z4603,Z811,Z811⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5386 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z7046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7714,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z5012,Z1103,Z1103⟩,⟨Z1937,Z5611,Z1937,Z1937⟩,⟨(R Z2851 u63 63),Z7204,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4219,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5134 u84 84) u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z5826,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),Z7377,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z654,(R Z4424 u100 100),Z654,Z654⟩,⟨Z1464,Z5283,Z1464,Z1464⟩,⟨Z2308,Z6922,Z2308,Z2308⟩,⟨Z3503,Z7582,Z3503,Z3503⟩⟩,⟨⟨Z877,Z4714,Z877,Z877⟩,⟨Z1706,Z5437,Z1706,Z1706⟩,⟨Z2611,Z7074,Z2611,Z2611⟩,⟨Z3690,Z7754,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7803,(R u1 Z12 1)⟩,⟨(R Z941 u3 3),(R Z4937 u90 90),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1773,Z5471,Z1773,Z1773⟩,⟨Z2656,Z7118,Z2656,Z2656⟩⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5062 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,(R Z5655 u100 100),Z1969,Z1969⟩,⟨(R u120 Z2920 120),Z7251,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4283 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1377,(R Z5181 u84 84),Z1377,Z1377⟩,⟨Z2177,Z6326,Z2177,Z2177⟩,⟨Z3327,Z7463,Z3327,Z3327⟩⟩,⟨⟨(R Z704 u94 94),(R Z4492 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1579 u63 63),(R Z5336 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2393 126),Z6961,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,(R Z7620 u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4956,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1823,(R Z5524 u100 100),Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7149 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4128 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z5086 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u7 Z1996 7),(R Z5681 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7275 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4336,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u12 Z1397 12),Z5212,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2223,(R Z6642 u111 111),Z2223,Z2223⟩,⟨Z3385,Z7502,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4555,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5359 u90 90) u100 100),Z1606,Z1606⟩,⟨Z2507,Z7023,Z2507,Z2507⟩,⟨Z3608,Z7693,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,(R Z4991 u100 100),Z1075,Z1075⟩,⟨Z1905,(R Z5593 u100 100),Z1905,Z1905⟩,⟨(R u126 Z2806 126),Z7180,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4176 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5116 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2059 120),Z5745,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3047 121),Z7322,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z631,Z4388,Z631,Z631⟩,⟨(R u12 Z1413 12),(R Z5247 u100 100),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2251 12),(R Z6898 u111 111),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3451,Z7547,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),Z4631,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R Z5406 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z7050 u111 111),Z2560,Z2560⟩,⟨Z3651,Z7723,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,Z5017,Z1109,Z1109⟩,⟨(R (R Z1949 u46 46) u54 54),Z5617,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2855 120),Z7209,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u12 Z441 12),Z4235,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1346,(R Z5142 u84 84),Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z5864,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),(R Z7385 u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4432,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5308,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6928,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7590,Z3519,Z3519⟩⟩,⟨⟨Z885,(R (R Z4905 u84 84) u90 90),Z885,Z885⟩,⟨Z1726,(R Z5443 u100 100),Z1726,Z1726⟩,⟨Z2631,(R Z7079 u111 111),Z2631,Z2631⟩,⟨Z3696,(R Z7760 u111 111),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,Z7818,(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z4941 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1789 u3 3),Z5486,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2665,Z7124,Z2665,Z2665⟩⟩,⟨⟨Z297,Z4092,Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5069 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1974,(R Z5661 u100 100),Z1974,Z1974⟩,⟨(R u57 Z2940 57),Z7256,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z538,(R Z4299 u90 90),Z538,Z538⟩,⟨Z1385,(R Z5194 u90 90),Z1385,Z1385⟩,⟨Z2186,Z6422,Z2186,Z2186⟩,⟨Z3352,Z7469,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4500 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1583 127),(R Z5343 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2424 u48 48) u63 63),Z6986,(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,⟨Z3570,Z7646,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z4964,Z1044,Z1044⟩,⟨(R u4 Z1833 4),(R Z5530 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2755,(R Z7155 u111 111),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z327 71),(R Z4136 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5092 u84 84),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u71 Z2013 71),(R Z5693 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7282,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z569 12),Z4348,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1401,Z5218,Z1401,Z1401⟩,⟨Z2235,Z6886,Z2235,Z2235⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨(R (R Z782 u8 8) u48 48),Z4571,(R (R Z782 u8 8) u48 48),(R (R Z782 u8 8) u48 48)⟩,⟨(R u64 Z1615 64),(R Z5371 u90 90),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2521 57),Z7038,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,Z7699,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z4996 u100 100),Z1082,Z1082⟩,⟨Z1920,Z5599,Z1920,Z1920⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7184,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4196,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5122 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2072 120),Z5766,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7337,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z644,Z4400,Z644,Z644⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5252 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2258 12),Z6909,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3456,Z7556,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),Z4643,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5419 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7060,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z7742,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z247,(R Z4059 u90 90),Z247,Z247⟩,⟨Z1118,Z5027,Z1118,Z1118⟩,⟨Z1954,Z5623,Z1954,Z1954⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7220,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z459,Z4248,Z459,Z459⟩,⟨Z1362,(R Z5149 u84 84),Z1362,Z1362⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7413,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z679,Z4455,Z679,Z679⟩,⟨Z1490,(R Z5316 u90 90),Z1490,Z1490⟩,⟨(R (R Z2344 u111 111) u125 125),Z6939,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3525,(R Z7594 u111 111),Z3525,Z3525⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4909 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z5448 u100 100),Z1755,Z1755⟩,⟨(R Z2637 u52 52),Z7088,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3712,Z7771,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z7824 u111 111),(R u65 Z20 65)⟩,⟨Z969,(R Z4946 u90 90),Z969,Z969⟩,⟨(R Z1813 u100 100),Z5504,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7132,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4107,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z5667 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7265,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4316,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1389,(R Z5198 u90 90),Z1389,Z1389⟩,⟨Z2194,Z6506,Z2194,Z2194⟩,⟨Z3372,(R Z7476 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4520,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z5348 u90 90),Z1590,Z1590⟩,⟨(R u112 Z2493 112),Z6997,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3579,Z7661,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3822,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1051,(R Z4979 u100 100),Z1051,Z1051⟩,⟨Z1873,Z5551,Z1873,Z1873⟩,⟨Z2764,(R Z7160 u111 111),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),(R Z4146 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),(R Z5097 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2024 u111 111),(R Z5700 u100 100),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3018,Z7297,Z3018,Z3018⟩⟩,⟨⟨Z609,Z4362,Z609,Z609⟩,⟨Z1405,Z5236,Z1405,Z1405⟩,⟨Z2239,Z6890,Z2239,Z2239⟩,⟨Z3430,Z7525,Z3430,Z3430⟩⟩,⟨⟨(R u112 Z799 112),Z4584,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1640,(R Z5377 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z7042,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7707,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3863,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R Z1099 u54 54),Z5002,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1924,Z5604,Z1924,Z1924⟩,⟨Z2825,Z7192,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R Z4208 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5128 u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7358,Z3071,Z3071⟩⟩,⟨⟨Z650,Z4408,Z650,Z650⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5266,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2274 112),Z6913,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3491,Z7572,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z856 65),Z4679,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5432,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),Z7064,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3675,Z7748,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4067,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1126 u94 94),Z5045,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1959,Z5630,Z1959,Z1959⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7231,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4263 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1366,(R Z5155 u84 84),Z1366,Z1366⟩,⟨(R (R Z2161 u46 46) u58 58),Z6146,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7440,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z689,(R Z4472 u100 100),Z689,Z689⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5321 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6947,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3533,Z7606,Z3533,Z3533⟩⟩,⟨⟨Z917,(R Z4919 u84 84),Z917,Z917⟩,⟨(R Z1762 u100 100),Z5454,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2644 116),Z7096,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3718,Z7783,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7799,(R u1 Z5 1)⟩,⟨Z932,Z4927,Z932,Z932⟩,⟨Z1768,Z5465,Z1768,Z1768⟩,⟨Z2651,Z7102,Z2651,Z2651⟩⟩,⟨⟨Z288,Z4079,Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5059 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1965,Z5648,Z1965,Z1965⟩,⟨(R u120 Z2914 120),Z7244,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z493,(R Z4276 u90 90),Z493,Z493⟩,⟨Z1373,(R Z5163 u84 84),Z1373,Z1373⟩,⟨Z2171,Z6218,Z2171,Z2171⟩,⟨Z3322,Z7455,Z3322,Z3322⟩⟩,⟨⟨(R Z701 u94 94),(R Z4482 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1574,(R (R Z5328 u90 90) u100 100),Z1574,Z1574⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6954,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3548,Z7614,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R Z7834 u111 111),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4953,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1819,(R Z5521 u100 100),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z7146,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4124 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z5675 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7272,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4328,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2212,Z6614,Z2212,Z2212⟩,⟨Z3380,Z7494,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z739 71),Z4540,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1597 127),(R (R Z5355 u90 90) u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z7017,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩,⟨Z3595,(R Z7675 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,Z4986,Z1072,Z1072⟩,⟨Z1895,(R Z5589 u100 100),Z1895,Z1895⟩,⟨(R Z2771 u125 125),Z7173,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4167 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5105 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2054 u8 8) u48 48) u56 56),Z5730,(R (R (R Z2054 u8 8) u48 48) u56 56),(R (R (R Z2054 u8 8) u48 48) u56 56)⟩,⟨(R u57 Z3033 57),Z7308,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,Z4380,Z625,Z625⟩,⟨(R u12 Z1410 12),Z5242,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2245,Z6895,Z2245,Z2245⟩,⟨Z3446,Z7539,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),Z4614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u128 128),(R Z5388 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2550 121),Z7047,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z7718,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5013,Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),Z5612,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 Z2852 120),Z7205,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4220,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5136 u84 84) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5833,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z7379,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z657,Z4427,Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),Z5290,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6924,Z2310,Z2310⟩,⟨Z3505,Z7584,Z3505,Z3505⟩⟩,⟨⟨Z879,Z4715,Z879,Z879⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨Z2613,Z7075,Z2613,Z2613⟩,⟨Z3691,Z7755,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,Z7808,(R u1 Z13 1)⟩,⟨(R Z942 u3 3),(R Z4938 u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1777,Z5477,Z1777,Z1777⟩,⟨Z2657,Z7121,Z2657,Z2657⟩⟩,⟨⟨Z294,Z4087,Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5063 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1971,(R Z5657 u100 100),Z1971,Z1971⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7252,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4284 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1379,(R Z5185 u84 84),Z1379,Z1379⟩,⟨Z2180,Z6354,Z2180,Z2180⟩,⟨Z3328,Z7464,Z3328,Z3328⟩⟩,⟨⟨Z705,(R Z4494 u100 100),Z705,Z705⟩,⟨Z1580,(R (R Z5340 u90 90) u100 100),Z1580,Z1580⟩,⟨(R u126 Z2394 126),Z6965,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z7622,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z4957,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z5526 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2745 u61 61),Z7152,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4130 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1183,(R Z5089 u84 84),Z1183,Z1183⟩,⟨(R u7 Z1997 7),(R Z5682 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7278,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),Z4339,(R u12 (R u4 Z563 4) 12),(R u12 (R u4 Z563 4) 12)⟩,⟨Z1398,Z5213,Z1398,Z1398⟩,⟨Z2224,Z6674,Z2224,Z2224⟩,⟨Z3386,Z7506,Z3386,Z3386⟩⟩,⟨⟨Z758,Z4559,Z758,Z758⟩,⟨Z1611,(R (R Z5361 u90 90) u100 100),Z1611,Z1611⟩,⟨(R u57 Z2509 57),(R Z7024 u111 111),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7696,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z4992 u100 100),Z1076,Z1076⟩,⟨Z1908,(R Z5594 u100 100),Z1908,Z1908⟩,⟨(R u126 Z2807 126),Z7181,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4182 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1248 57),(R Z5117 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5748,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z3048 121),Z7326,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z632,Z4391,Z632,Z632⟩,⟨(R u12 Z1414 12),(R Z5248 u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2252 12),Z6900,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3452,Z7548,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z843 65),Z4635,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5408 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7055,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3658,Z7735,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4052 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨Z1951,Z5619,Z1951,Z1951⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7211,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u12 Z452 12),Z4239,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1347,(R Z5143 u84 84),Z1347,Z1347⟩,⟨(R u121 Z2126 121),Z6030,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7387,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4439,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1484,(R Z5313 u90 90),Z1484,Z1484⟩,⟨Z2330,(R Z6929 u111 111),Z2330,Z2330⟩,⟨Z3521,Z7591,Z3521,Z3521⟩⟩,⟨⟨Z897,(R Z4906 u84 84),Z897,Z897⟩,⟨Z1729,(R Z5444 u100 100),Z1729,Z1729⟩,⟨Z2632,Z7082,Z2632,Z2632⟩,⟨Z3707,(R Z7767 u111 111),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,Z7819,(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R Z4942 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1790 u3 3),Z5495,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7129,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z298,Z4099,Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1975,(R Z5663 u100 100),Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z7258,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4306 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1386,(R Z5195 u90 90),Z1386,Z1386⟩,⟨Z2187,Z6426,Z2187,Z2187⟩,⟨Z3353,Z7470,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4506 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1586 127),(R Z5344 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6994,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3572,Z7651,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z4966,Z1046,Z1046⟩,⟨(R u4 Z1836 4),Z5540,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2757,Z7157,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),(R Z4138 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5093 u84 84),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u71 Z2016 71),(R Z5694 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7283,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4354,Z599,Z599⟩,⟨(R u12 Z1402 12),Z5220,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2236 u111 111),Z6887,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3425,Z7518,Z3425,Z3425⟩⟩,⟨⟨(R u112 Z788 112),Z4575,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1627 u30 30),(R Z5373 u90 90),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u57 Z2522 57),Z7039,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3619,Z7700,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z4997 u100 100),Z1088,Z1088⟩,⟨Z1921,Z5600,Z1921,Z1921⟩,⟨(R u126 Z2815 126),(R Z7185 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4200,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5123 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5775,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z3058 121),Z7347,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z646,Z4403,Z646,Z646⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5253 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2262 12),Z6910,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3458,Z7557,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5421,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7061,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7743,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z265,(R Z4060 u90 90),Z265,Z265⟩,⟨Z1121,Z5031,Z1121,Z1121⟩,⟨Z1955,Z5626,Z1955,Z1955⟩,⟨(R u127 Z2862 127),Z7221,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z473,(R Z4254 u90 90),Z473,Z473⟩,⟨Z1363,(R Z5151 u84 84),Z1363,Z1363⟩,⟨(R (R Z2157 u46 46) u58 58),Z6130,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7417,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,Z4462,Z680,Z680⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5317 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6940,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3527,Z7596,Z3527,Z3527⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4911 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1759 u100 100),(R Z5449 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2640 116),Z7089,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3713,Z7776,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7826,(R u65 Z21 65)⟩,⟨Z971,(R Z4947 u90 90),Z971,Z971⟩,⟨(R Z1814 u100 100),(R Z5509 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7138,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4108,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),(R Z5668 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7266,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,Z4318,Z545,Z545⟩,⟨Z1390,(R Z5199 u90 90),Z1390,Z1390⟩,⟨Z2196,Z6510,Z2196,Z2196⟩,⟨Z3373,(R Z7480 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4524,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,(R Z5350 u90 90),Z1591,Z1591⟩,⟨(R u112 Z2495 112),Z7000,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3589,Z7667,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1053,Z4980,Z1053,Z1053⟩,⟨Z1876,Z5575,Z1876,Z1876⟩,⟨(R Z2766 u125 125),Z7162,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4148 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5098 u84 84),Z1222,Z1222⟩,⟨Z2030,(R Z5703 u100 100),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7299,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,Z4364,Z615,Z615⟩,⟨(R u12 Z1406 12),Z5237,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2240 u111 111),Z6891,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3433,Z7526,Z3433,Z3433⟩⟩,⟨⟨(R u112 Z800 112),Z4591,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1649,(R Z5378 u90 90),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z7043,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7708,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3864,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5007,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z5606,Z1925,Z1925⟩,⟨(R Z2848 u56 56),Z7195,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4211,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),(R (R Z5129 u84 84) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2095 57),Z5784,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7359 u111 111),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z651,Z4415,Z651,Z651⟩,⟨Z1447,Z5273,Z1447,Z1447⟩,⟨(R u112 Z2280 112),Z6918,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3498,Z7578,Z3498,Z3498⟩⟩,⟨⟨Z859,Z4687,Z859,Z859⟩,⟨(R u65 Z1701 65),Z5433,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2599 116),Z7068,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3677,Z7749,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4068,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1127 u94 94),Z5047,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1960,Z5638,Z1960,Z1960⟩,⟨(R u120 Z2907 120),Z7232,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4264 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1368,(R Z5157 u84 84),Z1368,Z1368⟩,⟨(R (R Z2162 u46 46) u58 58),Z6182,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3317,Z7445,Z3317,Z3317⟩⟩,⟨⟨Z691,(R Z4474 u100 100),Z691,Z691⟩,⟨(R Z1499 u125 125),(R Z5322 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),Z6948,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3534,Z7607,Z3534,Z3534⟩⟩,⟨⟨Z921,(R Z4921 u90 90),Z921,Z921⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u116 Z2645 116),Z7097,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3719,(R Z7784 u111 111),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R Z7800 u111 111),(R u1 Z6 1)⟩,⟨(R Z938 u3 3),Z4933,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1770,Z5468,Z1770,Z1770⟩,⟨Z2652,Z7103,Z2652,Z2652⟩⟩,⟨⟨Z289,Z4080,Z289,Z289⟩,⟨(R u7 Z1137 7),(R Z5060 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1966,(R Z5653 u100 100),Z1966,Z1966⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7249,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4279 u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1375,(R Z5168 u84 84),Z1375,Z1375⟩,⟨Z2173,Z6238,Z2173,Z2173⟩,⟨Z3325,Z7461,Z3325,Z3325⟩⟩,⟨⟨(R Z702 u94 94),(R Z4484 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1577 u63 63),(R Z5330 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6955,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3550,Z7618,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R Z7837 u111 111),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4954 u100 100),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1820,(R Z5522 u100 100),Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),Z7147,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4126 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z5676 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7273,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4331,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1395,Z5209,Z1395,Z1395⟩,⟨Z2213,Z6634,Z2213,Z2213⟩,⟨Z3382,Z7495,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),Z4547,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),(R (R Z5357 u90 90) u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z7018,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3596,Z7677,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1073,Z4987,Z1073,Z1073⟩,⟨Z1897,(R Z5590 u100 100),Z1897,Z1897⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7176,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4172 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5106 u84 84),Z1235,Z1235⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),Z5738,(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R u57 Z3034 57),Z7310,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z628,Z4383,Z628,Z628⟩,⟨(R u12 Z1411 12),Z5243,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2246 12),Z6896,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3447,Z7541,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),Z4615,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5395 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),Z7048,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,Z7719,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z5015,Z1106,Z1106⟩,⟨(R Z1946 u46 46),Z5613,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7207,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4224,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5138 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z5855,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z7383,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,Z4430,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5298,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6925,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3506,Z7588,Z3506,Z3506⟩⟩,⟨⟨Z882,Z4716,Z882,Z882⟩,⟨Z1723,Z5439,Z1723,Z1723⟩,⟨Z2626,Z7076,Z2626,Z2626⟩,⟨Z3692,(R Z7756 u111 111),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3754,(R Z7809 u111 111),(R u1 Z14 1)⟩,⟨(R Z943 u3 3),(R Z4939 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1787 u3 3),Z5479,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2658,Z7122,Z2658,Z2658⟩⟩,⟨⟨Z295,Z4088,Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5064 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1972,(R Z5658 u100 100),Z1972,Z1972⟩,⟨(R (R u120 Z2928 120) u128 128),Z7253,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4291 u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1381,(R Z5188 u84 84),Z1381,Z1381⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨Z3339,(R Z7465 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R Z4495 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,(R Z5341 u90 90),Z1581,Z1581⟩,⟨Z2412,Z6972,Z2412,Z2412⟩,⟨Z3568,Z7623,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z4961,Z1023,Z1023⟩,⟨(R u4 Z1827 4),(R Z5527 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2746,Z7153,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z325 71),(R Z4131 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R (R Z5090 u84 84) u100 100),Z1193,Z1193⟩,⟨(R u71 Z2007 71),(R Z5683 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7279,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4340,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1399,Z5214,Z1399,Z1399⟩,⟨Z2225,Z6884,Z2225,Z2225⟩,⟨Z3388,Z7512,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z759 12),Z4560,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1612,(R Z5368 u90 90),Z1612,Z1612⟩,⟨(R u57 Z2512 57),Z7026,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7697,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z4993 u100 100),Z1077,Z1077⟩,⟨Z1911,(R Z5596 u100 100),Z1911,Z1911⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7182,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z387,(R Z4183 u84 84),Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5118 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5759,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7329 u111 111),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z635,Z4392,Z635,Z635⟩,⟨Z1427,(R Z5249 u100 100),Z1427,Z1427⟩,⟨Z2256,Z6901,Z2256,Z2256⟩,⟨Z3454,Z7552,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z845 65),Z4636,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z5410 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7056,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7737,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4055,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z5021,Z1114,Z1114⟩,⟨Z1952,Z5620,Z1952,Z1952⟩,⟨(R u120 Z2858 120),Z7216,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u12 Z453 12),Z4246,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1349,(R Z5146 u84 84),Z1349,Z1349⟩,⟨(R u121 Z2128 121),Z6054,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3255 127),Z7405,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4447,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,(R Z5314 u90 90),Z1485,Z1485⟩,⟨Z2339,Z6934,Z2339,Z2339⟩,⟨Z3522,Z7592,Z3522,Z3522⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4907 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1734,(R Z5445 u100 100),Z1734,Z1734⟩,⟨(R Z2634 u52 52),Z7084,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3775,(R Z7820 u111 111),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z967 u84 84),(R Z4943 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1791 u3 3),Z5497,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 Z2694 116),Z7130,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4100,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1976,(R Z5664 u100 100),Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z7259,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4307 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1387,(R (R Z5196 u90 90) u100 100),Z1387,Z1387⟩,⟨Z2188,Z6434,Z2188,Z2188⟩,⟨Z3357,Z7474,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4507 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1588 127),(R Z5346 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6995,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3574,Z7654,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z35,Z35⟩,⟨Z1047,(R Z4967 u100 100),Z1047,Z1047⟩,⟨(R Z1839 u52 52),Z5547,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2758,Z7158,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),(R Z4139 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5094 u84 84),Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R Z5696 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7294,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z602,Z4355,Z602,Z602⟩,⟨Z1403,(R Z5223 u100 100),Z1403,Z1403⟩,⟨(R Z2237 u111 111),Z6888,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3427,Z7523,Z3427,Z3427⟩⟩,⟨⟨(R u112 Z794 112),Z4582,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1637,(R Z5374 u90 90),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z7040,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7702 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4998 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1922,Z5602,Z1922,Z1922⟩,⟨(R u126 Z2816 126),Z7189,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4203,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5125 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z7354,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,Z4404,Z647,Z647⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5254 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2269 112),Z6911,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3469,Z7568,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),Z4675,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5427,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2589 116),Z7062,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3672,Z7744,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z267,Z4063,Z267,Z267⟩,⟨(R Z1123 u94 94),Z5034,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1956,Z5627,Z1956,Z1956⟩,⟨(R u127 Z2865 127),Z7223,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z484,(R Z4256 u90 90),Z484,Z484⟩,⟨Z1364,(R Z5152 u84 84),Z1364,Z1364⟩,⟨(R (R Z2159 u46 46) u58 58),Z6138,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7428,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z682,Z4463,Z682,Z682⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5318 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6942,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3530,Z7599,Z3530,Z3530⟩⟩,⟨⟨(R Z915 u90 90),(R Z4912 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1760 u100 100),(R Z5450 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2642 116),Z7090,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3715,Z7777,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7827 u111 111),(R u65 Z22 65)⟩,⟨Z972,(R Z4948 u90 90),Z972,Z972⟩,⟨(R Z1815 u100 100),Z5511,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2719,Z7139,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),Z4115,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z5670 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7267,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4319,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1391,(R Z5202 u90 90),Z1391,Z1391⟩,⟨Z2200,Z6546,Z2200,Z2200⟩,⟨Z3375,Z7490,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4531,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1592 127),(R (R Z5352 u90 90) u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u112 Z2498 112),Z7003,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3591,Z7668,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3824,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1056,Z4981,Z1056,Z1056⟩,⟨Z1879,Z5582,Z1879,Z1879⟩,⟨(R Z2767 u125 125),Z7163,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4154 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),(R Z5100 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2031,Z5713,Z2031,Z2031⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,Z4371,Z620,Z620⟩,⟨Z1407,Z5238,Z1407,Z1407⟩,⟨(R Z2241 u111 111),Z6892,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3441,Z7527,Z3441,Z3441⟩⟩,⟨⟨(R u112 Z804 112),Z4592,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5380 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z7044,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3641,Z7712,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u8 8),Z3866,(R (R u4 (R Z164 u3 3) 4) u8 8),(R (R u4 (R Z164 u3 3) 4) u8 8)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5008,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,Z5608,Z1928,Z1928⟩,⟨(R (R Z2849 u56 56) u63 63),Z7196,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4212,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R Z5130 u84 84) u100 100),Z1302,Z1302⟩,⟨(R u121 Z2112 121),Z5794,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z3105 116),Z7364,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z652,Z4416,Z652,Z652⟩,⟨Z1458,Z5275,Z1458,Z1458⟩,⟨(R (R Z2292 u76 76) u100 100),Z6919,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3500,Z7579,Z3500,Z3500⟩⟩,⟨⟨Z864,Z4695,Z864,Z864⟩,⟨(R u65 Z1703 65),Z5434,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2602 116),Z7070,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3679,(R Z7751 u111 111),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z285,Z4071,Z285,Z285⟩,⟨(R Z1128 u94 94),Z5052,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1961,Z5639,Z1961,Z1961⟩,⟨(R u120 Z2908 120),Z7238,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4266 u90 90) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1369,(R Z5159 u84 84),Z1369,Z1369⟩,⟨Z2164,Z6202,Z2164,Z2164⟩,⟨Z3318,Z7446,Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z4476 u100 100),Z693,Z693⟩,⟨Z1553,(R Z5323 u90 90),Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z6949,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3545,Z7608,Z3545,Z3545⟩⟩,⟨⟨Z922,Z4922,Z922,Z922⟩,⟨(R Z1764 u100 100),Z5460,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2646 116),Z7099,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3722,Z7786,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7802,(R u1 Z7 1)⟩,⟨(R Z940 u3 3),Z4935,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1771,Z5469,Z1771,Z1771⟩,⟨Z2655,Z7112,Z2655,Z2655⟩⟩,⟨⟨Z292,Z4083,Z292,Z292⟩,⟨(R u7 Z1139 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1968,(R Z5654 u100 100),Z1968,Z1968⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7250,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4280 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1376,(R Z5170 u84 84),Z1376,Z1376⟩,⟨Z2175,Z6270,Z2175,Z2175⟩,⟨Z3326,Z7462,Z3326,Z3326⟩⟩,⟨⟨(R Z703 u94 94),(R Z4490 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1578 u63 63),(R Z5331 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2391 126),Z6958,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z7619,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7839,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4955,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5523 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7148,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4127 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R (R Z5084 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z5678 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7274,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),Z4332,(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨Z1396,(R Z5210 u100 100),Z1396,Z1396⟩,⟨Z2219,Z6638,Z2219,Z2219⟩,⟨Z3384,Z7497,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z4548,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R (R Z5358 u90 90) u100 100),Z1600,Z1600⟩,⟨(R (R u112 Z2506 112) u128 128),Z7022,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3606,Z7691,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,Z4989,Z1074,Z1074⟩,⟨Z1899,(R Z5592 u100 100),Z1899,Z1899⟩,⟨(R u126 Z2803 126),Z7178,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4174 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R (R Z5115 u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2058 112),Z5741,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7314,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z629,Z4384,Z629,Z629⟩,⟨Z1412,Z5245,Z1412,Z1412⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,⟨Z3449,Z7546,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),Z4627,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5404 u90 90),Z1659,Z1659⟩,⟨Z2556,Z7049,Z2556,Z2556⟩,⟨Z3649,(R Z7720 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5016,Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),Z5615,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u120 Z2854 120),Z7208,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z440,Z4231,Z440,Z440⟩,⟨Z1341,(R Z5139 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z5858,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z7384,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4431,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5301,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6926,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,Z7589,Z3517,Z3517⟩⟩,⟨⟨Z884,(R Z4904 u84 84),Z884,Z884⟩,⟨Z1724,Z5441,Z1724,Z1724⟩,⟨Z2629,Z7078,Z2629,Z2629⟩,⟨Z3694,Z7759,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R Z7812 u111 111),(R u1 Z15 1)⟩,⟨Z956,(R (R Z4940 u90 90) u100 100),Z956,Z956⟩,⟨(R Z1788 u3 3),Z5484,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2659,Z7123,Z2659,Z2659⟩⟩,⟨⟨Z296,Z4091,Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5068 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1973,(R Z5659 u100 100),Z1973,Z1973⟩,⟨(R u57 Z2939 57),(R Z7254 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,(R Z4295 u90 90),Z535,Z535⟩,⟨Z1384,(R Z5193 u90 90),Z1384,Z1384⟩,⟨Z2185,Z6410,Z2185,Z2185⟩,⟨Z3351,Z7468,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4498 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R Z5342 u90 90),Z1582,Z1582⟩,⟨(R Z2423 u48 48),Z6976,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3569,Z7637,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z4962,Z1032,Z1032⟩,⟨(R u4 Z1831 4),(R Z5528 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2748,Z7154,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z326 71),(R Z4132 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u8 8),(R Z5091 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u71 Z2010 71),(R Z5685 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z7280 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),Z4347,(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨(R u12 Z1400 12),Z5216,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2230,Z6885,Z2230,Z2230⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z770 12),Z4567,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1614,(R Z5369 u90 90),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z7037,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z7698,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z4994 u100 100),Z1079,Z1079⟩,⟨Z1919,Z5598,Z1919,Z1919⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7183,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4191 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z5121 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2071 112),Z5764,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7333,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z641,Z4399,Z641,Z641⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5250 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2257 12),Z6907,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3455,Z7553,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z847 65),Z4642,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5413 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7058,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3663,Z7741,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,Z5025,Z1115,Z1115⟩,⟨Z1953,Z5621,Z1953,Z1953⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7217,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u12 Z456 12),Z4247,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1358,(R Z5148 u84 84),Z1358,Z1358⟩,⟨Z2131,Z6078,Z2131,Z2131⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7407,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4451,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,(R (R Z5315 u90 90) u100 100),Z1487,Z1487⟩,⟨(R (R Z2342 u111 111) u125 125),Z6938,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3524,Z7593,Z3524,Z3524⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4908 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1735,(R Z5446 u100 100),Z1735,Z1735⟩,⟨(R Z2635 u52 52),Z7087,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3710,Z7770,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,Z7823,(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z4944 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1805,Z5499,Z1805,Z1805⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7131,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4103,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R Z5666 u100 100),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7261,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4308 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1388,(R Z5197 u90 90),Z1388,Z1388⟩,⟨Z2189,Z6470,Z2189,Z2189⟩,⟨Z3359,Z7475,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4519,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1589 127),(R Z5347 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u112 Z2491 112),Z6996,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3575,Z7660,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3818,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1049,Z4971,Z1049,Z1049⟩,⟨Z1871,Z5549,Z1871,Z1871⟩,⟨Z2761,Z7159,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4142 u84 84) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R Z5096 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),(R Z5698 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7295,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z605,Z4356,Z605,Z605⟩,⟨(R u12 Z1404 12),(R Z5235 u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2238 u111 111),Z6889,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3428,Z7524,Z3428,Z3428⟩⟩,⟨⟨Z798,Z4583,Z798,Z798⟩,⟨Z1638,(R Z5376 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z7041,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5000 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1923,Z5603,Z1923,Z1923⟩,⟨(R u126 Z2818 126),Z7191,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4206 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5127 u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5779,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),Z7356,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z649,Z4407,Z649,Z649⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5256 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2271,Z6912,Z2271,Z2271⟩,⟨Z3472,Z7570,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),Z4678,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),(R Z5431 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2590 116),Z7063,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3674,Z7747,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4064,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1124 u94 94),Z5043,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,Z5628,Z1957,Z1957⟩,⟨(R u127 Z2868 127),Z7228,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4262 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1365,(R Z5153 u84 84),Z1365,Z1365⟩,⟨(R Z2160 u58 58),Z6142,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7438,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z683,(R Z4470 u100 100),Z683,Z683⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5319 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6946,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3531,Z7605,Z3531,Z3531⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4916 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1761 u100 100),(R Z5452 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2643 116),Z7091,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3716,Z7782,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,Z7829,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4950 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1816 u100 100),Z5515,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2735,Z7141,Z2735,Z2735⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z4116,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R u71 Z1169 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z5672 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7268,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4322 u100 100),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1392,(R Z5204 u90 90),Z1392,Z1392⟩,⟨Z2206,Z6578,Z2206,Z2206⟩,⟨Z3376,Z7491,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z733 71),Z4535,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1594 127),(R (R Z5353 u90 90) u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R u112 (R Z2501 u111 111) 112) u128 128),Z7009,(R (R u112 (R Z2501 u111 111) 112) u128 128),(R (R u112 (R Z2501 u111 111) 112) u128 128)⟩,⟨Z3593,Z7673,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,Z4982,Z1058,Z1058⟩,⟨Z1893,(R Z5587 u100 100),Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R Z7164 u111 111),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4158 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R Z5102 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2052 u8 8) u48 48),Z5715,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u57 Z3022 57),Z7301,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,(R Z4374 u100 100),Z621,Z621⟩,⟨(R u12 Z1408 12),Z5239,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,⟨Z3443,Z7530,Z3443,Z3443⟩⟩,⟨⟨(R Z805 u76 76),Z4599,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5382 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z7045,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7713,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R (R Z1102 u30 30) u54 54),Z5010,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,Z5609,Z1931,Z1931⟩,⟨(R (R Z2850 u56 56) u63 63),Z7198,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4216,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5132 u84 84) u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z5812,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3106 116),Z7372,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z653,(R Z4422 u100 100),Z653,Z653⟩,⟨Z1461,Z5281,Z1461,Z1461⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,⟨Z3501,Z7581,Z3501,Z3501⟩⟩,⟨⟨Z875,Z4703,Z875,Z875⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z7072,Z2605,Z2605⟩,⟨Z3689,Z7753,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z286,(R Z4074 u100 100),Z286,Z286⟩,⟨Z1129,(R (R Z5057 u84 84) u90 90),Z1129,Z1129⟩,⟨Z1962,Z5641,Z1962,Z1962⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7241,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4268 u90 90) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1370,(R Z5160 u84 84),Z1370,Z1370⟩,⟨Z2166,Z6206,Z2166,Z2166⟩,⟨Z3319,Z7447,Z3319,Z3319⟩⟩,⟨⟨Z696,(R Z4478 u100 100),Z696,Z696⟩,⟨Z1554,(R Z5325 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z6952,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,Z7612,Z3546,Z3546⟩⟩,⟨⟨Z924,Z4924,Z924,Z924⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z7100,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3733,Z7797,Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34366 ok34366)
