import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s35921 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426187) (lf 855765297221992468) (lf 90117)) (node (lf 88255274378863047984037892) (lf 17046683700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206375243971) (lf 8634103149472806371386) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007253) (lf 1103492970520854566) (lf 2007253) (lf 2007253))) (node (node (lf 79791760605864921497911300) (lf 1053936877918584843) (lf 6272613645666841002010) (lf 79791760605864921497911300)) (node (lf 103365704188044) (lf 139653681234026) (lf 103365704188044) (lf 103365704188044)) (node (lf 102762974726248130400632900) (lf 1008918473160212556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3244303) (lf 5460866824533992112136) (lf 3244303) (lf 3244303))) (node (node (lf 1187977) (lf 1035951068658057312) (lf 7305658340891777351716) (lf 1187977)) (node (lf 103916399583387) (lf 1008900880973856812) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321375) (lf 137997836271624) (lf 15101321375) (lf 15101321375)) (node (lf 3277119) (lf 7231889363602151653384) (lf 3277119) (lf 3277119))) (node (node (lf 4228128799) (lf 8633941001194523066392) (lf 12348751920) (lf 4228128799)) (node (lf 55531042086981) (lf 1053947873035026484) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876169) (lf 138001863180310) (lf 1876169) (lf 1876169)) (node (lf 3457387) (lf 76971719917580) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335429) (lf 15033491552) (lf 7453376399873705295892) (lf 1335429)) (node (lf 127005338427555) (lf 123158187999296) (lf 127005338427555) (lf 127005338427555)) (node (lf 14832738501) (lf 8486511185782886891584) (lf 14832738501) (lf 14832738501)) (node (lf 2056427) (lf 16845832240) (lf 2056427) (lf 2056427))) (node (node (lf 1400971) (lf 102263910252602) (lf 101165404913690) (lf 1400971)) (node (lf 35737416622121) (lf 116553870114856) (lf 35737416622121) (lf 35737416622121)) (node (lf 1818822) (lf 1117009263874228308) (lf 1818822) (lf 1818822)) (node (lf 3162395) (lf 7010429355525432049672) (lf 3162395) (lf 3162395))) (node (node (lf 10182836929063844724740) (lf 10200875032) (lf 7453340379872779288612) (lf 10182836929063844724740)) (node (lf 11732417495893935505438) (lf 7527172396562072010796) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321377) (lf 1130511267736879112) (lf 15101321377) (lf 15101321377)) (node (lf 3162439) (lf 7453340364479616499720) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293663) (lf 8634031073187070640152) (lf 108863999901766) (lf 53330676293663)) (node (lf 8412670172896167502018) (lf 1117004865827602484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 137454725906634) (lf 1130511268944838682) (lf 137454725906634) (lf 137454725906634)) (node (lf 3375481) (lf 747678904554274836) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 17046683659) (lf 87966836064278) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 13690945612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 954873078205808712) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902398014) (lf 134703731900490) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 253963) (lf 954873077803057163) (lf 738678303040503840) (lf 253963)) (node (lf 12550824099) (lf 1053947873035026472) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 1035953265466703962) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326247) (lf 74772696449032) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768341) (lf 83566373699608) (lf 909828290939273254) (lf 18143619768341)) (node (lf 9371810785588751483038) (lf 8412670155297269645356) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772442787) (lf 1130494775330652172) (lf 15772442787) (lf 15772442787)) (node (lf 3424597) (lf 828743704692031500) (lf 3424597) (lf 3424597))) (node (node (lf 1008911880453079184) (lf 13690830888) (lf 111058057101386) (lf 1008911880453079184)) (node (lf 15503794375) (lf 1117018059967332404) (lf 15503794375) (lf 15503794375)) (node (lf 69826438291503) (lf 1130511269347491872) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359103) (lf 7453178241490100633620) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 136348502523944) (lf 111055640854550) (lf 13221798021)) (node (lf 59926672416811) (lf 15435874394) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646737) (lf 9371954905720602493000) (lf 1646737) (lf 1646737)) (node (lf 3449251) (lf 134703328460868) (lf 3449251) (lf 3449251))) (node (node (lf 1695879) (lf 1117004867103031372) (lf 87966836195360) (lf 1695879)) (node (lf 12953526425) (lf 125351037190184) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 9150621013826612281444) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 6272631650169745866760) (lf 3244337) (lf 3244337))) (node (node (lf 101165808427156) (lf 9371720692151699734552) (lf 909820588183650346) (lf 101165808427156)) (node (lf 13356277955) (lf 9150638997438796218412) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 134700106907668) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375457) (lf 7453205258689818394636) (lf 3375457) (lf 3375457))) (node (node (lf 15235063971) (lf 125355869110316) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 9371846811632964010042) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 1130507971080994852) (lf 2007267) (lf 2007267)) (node (lf 83571944144920) (lf 7453223277486374420500) (lf 83571944144920) (lf 83571944144920))))) (node (node (node (node (lf 155655) (lf 13422911560) (lf 81369766428692) (lf 155655)) (node (lf 94569074278532) (lf 116560715481146) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053954476615417994) (lf 9372062984415078187066) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2039929) (lf 1130525563401519142) (lf 2039929) (lf 2039929))) (node (node (lf 684626317392527492) (lf 105562444922932) (lf 720660610156855322) (lf 684626317392527492)) (node (lf 4228259887) (lf 900814488306286632) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 1144026463994593356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178773) (lf 828739306377019400) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 7453250307880231714852) (lf 1812111379)) (node (lf 9224227824150620029082) (lf 1144008871808237612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587295) (lf 1130491476527284232) (lf 17114587295) (lf 17114587295)) (node (lf 3375425) (lf 101164196954120) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 8412616101106624823320) (lf 891820483057057840) (lf 6375596059)) (node (lf 97926681115943859833552900) (lf 109957203165236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 16845045782) (lf 1925227) (lf 1925227)) (node (lf 3244397) (lf 101164465717260) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597575) (lf 15301640203) (lf 909808495971876884) (lf 1597575)) (node (lf 26940786663461) (lf 136352327729216) (lf 26940786663461) (lf 26940786663461)) (node (lf 990904631520952460) (lf 9371972915721065496640) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1711434936395595868) (lf 138001997414448) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81000834017446539126980612) (lf 1116994971229945914) (lf 909828290133966874) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 139646432870440) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332377) (lf 9150593983432754987092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 666607517547266056) (lf 3293467) (lf 3293467))) (node (node (lf 117108257235077) (lf 105563317338136) (lf 891802892078989348) (lf 117108257235077)) (node (lf 12953575611) (lf 8633977040986658373676) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 891787498916200456) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884619280) (lf 8412724187497681911832) (lf 122058139484248) (lf 10625756950164884619280)) (node (lf 8412670172896167501956) (lf 1026937269984591924) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315742821) (lf 137999044771866) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 882786895388655636) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 102263641554984) (lf 882795691481792534) (lf 2483200005)) (node (lf 129204227498147) (lf 128656551526476) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695949) (lf 8634031099575349706824) (lf 1695949) (lf 1695949)) (node (lf 140204511576254) (lf 16845832302) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 647215) (lf 1008916277022687304) (lf 738678305724858400) (lf 647215)) (node (lf 1387172460461703188) (lf 1026930672914726952) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 50033349713947) (lf 1117019159478976602) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 7010456377123196321800) (lf 3162411) (lf 3162411))) (node (node (lf 48930482233367) (lf 1008889885857480728) (lf 7453340380972290916390) (lf 48930482233367)) (node (lf 175926223028256) (lf 1026915279752085548) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604257418382426180) (lf 1130507969470382092) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277145) (lf 7453151215494289850380) (lf 3277145) (lf 3277145))) (node (node (lf 2617548835) (lf 15301640232) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 864793389076840506) (lf 1646665) (lf 1646665)) (node (lf 1007735) (lf 87968782680096) (lf 1007735) (lf 1007735)) (node (lf 3539327) (lf 6125039689778361270292) (lf 3539327) (lf 3539327)))) (node (node (node (lf 188423) (lf 900814488306286603) (lf 111063023042582) (lf 188423)) (node (lf 11068262641749675245580) (lf 125359358771296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 9371972920119112007752) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 1130514570432561222) (lf 3211529) (lf 3211529))) (node (node (lf 7600842271574581133446) (lf 1035944471588290644) (lf 101165807894560) (lf 7600842271574581133446)) (node (lf 136352328261784) (lf 1026943867054456872) (lf 136352328261784) (lf 136352328261784)) (node (lf 123160135106764) (lf 9372063007504822370404) (lf 123160135106764) (lf 123160135106764)) (node (lf 3391797) (lf 7231862342004387381256) (lf 3391797) (lf 3391797))) (node (node (lf 50031738740763) (lf 83568923934744) (lf 999900283755282474) (lf 50031738740763)) (node (lf 13624729795) (lf 918836583665713204) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 137998642298900) (lf 15504007367) (lf 15504007367)) (node (lf 3514795) (lf 7453223273088327909388) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 139649520484396) (lf 12013887651) (lf 12013887651)) (node (lf 1646729) (lf 8633995063081749282874) (lf 1646729) (lf 1646729)) (node (lf 2056403) (lf 1130525563267301412) (lf 2056403) (lf 2056403)) (node (lf 1116976279532273688) (lf 828753600833699860) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 548875) (lf 14227767303) (lf 909828289731313684) (lf 548875)) (node (lf 1026915284114751620) (lf 126456320278586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 8412616123096857378880) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307144792) (lf 1130507971483648042) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 900803498022609030) (lf 136348502523956) (lf 828753601236353050) (lf 900803498022609030)) (node (lf 7449468971) (lf 1008900880973791272) (lf 7449468971) (lf 7449468971)) (node (lf 1098999269653364884) (lf 8486529206778466173004) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293461) (lf 666607513118081032) (lf 3293461) (lf 3293461))) (node (node (lf 14161191059) (lf 1144039658738401380) (lf 891802890870849572) (lf 14161191059)) (node (lf 12685107373) (lf 837764094731173932) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 1130494775062216712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 74772696662024) (lf 3522881) (lf 3522881))) (node (node (lf 10805829787) (lf 7822338305145354944536) (lf 108857557303344) (lf 10805829787)) (node (lf 125908377182403) (lf 1117002666804314164) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930564976683) (lf 1130493676758532122) (lf 59930564976683) (lf 59930564976683)) (node (lf 3309935) (lf 7453367388276404027404) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335443) (lf 15436177510) (lf 855768595756695574) (lf 1335443)) (node (lf 1333091880732508196) (lf 13422510152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731147) (lf 7822338331533634011208) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 138002265882672) (lf 2007229) (lf 2007229))) (node (node (lf 112711552835717) (lf 1144016569262653498) (lf 7453340374375221149722) (lf 112711552835717)) (node (lf 1466419) (lf 102260621656104) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 9150611997831264501844) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 720650709317632008) (lf 3277089) (lf 3277089))) (node (node (lf 116558232961156) (lf 10201284632) (lf 7453250308979743342630) (lf 116558232961156)) (node (lf 12953575599) (lf 918828888023990316) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 134699302109192) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 74774173384712) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454623) (lf 9371954879332323426328) (lf 909831584239665214) (lf 123708011454623)) (node (lf 56630151028807) (lf 123151745499188) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693613) (lf 1130493677161185312) (lf 7315693613) (lf 7315693613)) (node (lf 3219847) (lf 81371242610708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 116557292929064) (lf 91262686642198) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 123159530176596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101173961) (lf 1026930672914874440) (lf 15101173961) (lf 15101173961)) (node (lf 3219847) (lf 134702925807678) (lf 3219847) (lf 3219847))) (node (node (lf 1302673) (lf 1144024265844047944) (lf 7453232291282698944544) (lf 1302673)) (node (lf 12416606375) (lf 1026932871938015272) (lf 12416606375) (lf 12416606375)) (node (lf 104576584816600607743361050) (lf 1144050653250650202) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309867) (lf 693629116787933192) (lf 3309867) (lf 3309867))) (node (node (lf 48929945329673) (lf 774702702281457688) (lf 882796792335859750) (lf 48929945329673)) (node (lf 106115624304824) (lf 8634085127377715462188) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134604257418382180388) (lf 1130525561656688652) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440987) (lf 891789696731103244) (lf 3440987) (lf 3440987))) (node (node (lf 2886000675) (lf 11543150636) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 7527172404258653405242) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 137999447605280) (lf 1007715) (lf 1007715)) (node (lf 10201653272) (lf 7010483405318030360596) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1368199) (lf 954857688331354156) (lf 891820483057057814) (lf 1368199)) (node (lf 103915460059301) (lf 139653010145376) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 9150639012831959007304) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 138001997742150) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 1144030862041055243) (lf 7453367399271520305184) (lf 3288473613)) (node (lf 34638576050203) (lf 1053968763756265512) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 137999716098084) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522869) (lf 8191093033839028895752) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897410068490) (lf 1053925882802372632) (lf 7453367404769078444074) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1053944574500094004) (lf 15235375299) (lf 15235375299)) (node (lf 127008761233574) (lf 134701180551190) (lf 127008761233574) (lf 127008761233574)) (node (lf 3424613) (lf 7305658327697637818380) (lf 3424613) (lf 3424613))) (node (node (lf 29139809902627) (lf 13690830900) (lf 29139809902627) (lf 29139809902627)) (node (lf 50033081278531) (lf 8486457139288823463994) (lf 50033081278531) (lf 50033081278531)) (node (lf 1728691) (lf 137999849750566) (lf 1728691) (lf 1728691)) (node (lf 1105972) (lf 747678907909849108) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 77978150488493595035746308) (lf 737287) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 109964048269376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 9150503900445091135552) (lf 14832738507) (lf 14832738507)) (node (lf 1007723) (lf 134701583630378) (lf 1007723) (lf 1007723))) (node (node (lf 352267) (lf 918836587625283642) (lf 765696602269892634) (lf 352267)) (node (lf 11745452199) (lf 1116987273641295912) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 9150639015030982262860) (lf 14967005383) (lf 14967005383)) (node (lf 3277079) (lf 6124985639985762959368) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 1144040758250029158) (lf 882806693040783396) (lf 1220629)) (node (lf 35738356244511) (lf 7527136367765052981292) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315872) (lf 134702523547656) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227973) (lf 909828288926007304) (lf 3227973) (lf 3227973))) (node (node (lf 14966579355) (lf 8633995044390051610648) (lf 909831590682116158) (lf 14966579355)) (node (lf 125908377247941) (lf 1008918473160097844) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133265261609002) (lf 137999044444186) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391859) (lf 999876089399148556) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 16644104312) (lf 738678302235164694) (lf 1089541)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (node (lf 12322920488879339946054) (lf 8486421118188385828936) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826975227967) (lf 16845226032) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 918828891648401546) (lf 1035933476740448320) (lf 909811793030365210) (lf 918828891648401546)) (node (lf 3959840803) (lf 1116994970222805032) (lf 3959840803) (lf 3959840803)) (node (lf 12691792317210304249880) (lf 9372062998708729348180) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211559) (lf 101164196741128) (lf 3211559) (lf 3211559))) (node (node (lf 1252013892092182534) (lf 128653061865496) (lf 91265371078694) (lf 1252013892092182534)) (node (lf 12819325087) (lf 9150503889449974857772) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 137998104707084) (lf 15772475619) (lf 15772475619)) (node (lf 3490125) (lf 6051198665889813790732) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454609) (lf 426024) (lf 999906875724726340) (lf 123708011454609)) (node (lf 12027736546106405347334) (lf 136347495645236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076833871) (lf 137999447097376) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441021) (lf 693635709696950292) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074117765) (lf 125353386082344) (lf 91265370996758) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 136353669906516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101173905) (lf 8412724213885960978504) (lf 15101173905) (lf 15101173905)) (node (lf 3285391) (lf 1103490773510832196) (lf 3285391) (lf 3285391))) (node (node (lf 1433739) (lf 1026932874555457612) (lf 765699903489130528) (lf 1433739)) (node (lf 12752191666) (lf 1053958868151468072) (lf 12752191666) (lf 12752191666)) (node (lf 6241869909) (lf 9150621011627589025888) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 828750301493461000) (lf 3457325) (lf 3457325))) (node (node (lf 101715631349909) (lf 774702704831594520) (lf 8191264187117543702566) (lf 101715631349909)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1130491477332590612) (lf 15369543845) (lf 15369543845)) (node (lf 3244383) (lf 6272586616372495335436) (lf 3244383) (lf 3244383))) (node (node (lf 6644129827) (lf 112161729380396) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 8412616119798322495546) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 134701180649508) (lf 811059) (lf 811059)) (node (lf 83565568262155) (lf 720657311621971988) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 40134926016521) (lf 1026915279751708683) (lf 111056580591638) (lf 40134926016521)) (node (lf 103365704237220) (lf 139653278580836) (lf 103365704237220) (lf 103365704237220)) (node (lf 51132995625029) (lf 8486457149184428113996) (lf 51132995625029) (lf 51132995625029)) (node (lf 3260685) (lf 138002266177610) (lf 3260685) (lf 3260685))) (node (node (lf 9731940489) (lf 125351037190155) (lf 909815091565248544) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 900814488306352172) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357932668928030) (lf 1130480481410842632) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506491) (lf 7453232278088559411208) (lf 3506491) (lf 3506491))) (node (node (lf 837756402512576650) (lf 7822257240352062128152) (lf 999892582073565226) (lf 837756402512576650)) (node (lf 55531042021443) (lf 954868679756480564) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040039) (lf 16844718102) (lf 2040039) (lf 2040039)) (node (lf 3424615) (lf 765688908372852748) (lf 3424615) (lf 3424615))) (node (node (lf 55528357437477) (lf 15301640244) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 1035930175722438714) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958549) (lf 138001058676774) (lf 958549) (lf 958549)) (node (lf 12483354682) (lf 7305676346494193844244) (lf 12483354682) (lf 12483354682)))))) (node (node (node (node (node (lf 155653) (lf 12886040640) (lf 882786895388868628) (lf 155653)) (node (lf 88255274414894044026257412) (lf 105565599039546) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 927853687049044106) (lf 9371972912422530613306) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523817079) (lf 1130514568285077542) (lf 8523817079) (lf 8523817079))) (node (node (lf 79791760605869319544422404) (lf 1053936880133685292) (lf 7010483408616565243930) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1026932871938129996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260687) (lf 6051162634893771505672) (lf 3260687) (lf 3260687))) (node (node (lf 1319057) (lf 1035951068926492768) (lf 7453232293481722200100) (lf 1319057)) (node (lf 105015911276715) (lf 1026915279751774252) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862863) (lf 1103466580228128776) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309887) (lf 7305676339897124077576) (lf 3309887) (lf 3309887))) (node (node (lf 6375612447) (lf 7527172385566955733016) (lf 12348932144) (lf 6375612447)) (node (lf 55531042021381) (lf 1144019866924613684) (lf 55531042021381) (lf 55531042021381)) (node (lf 16711983305) (lf 138001997414422) (lf 16711983305) (lf 16711983305)) (node (lf 3506539) (lf 882806691430170636) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597573) (lf 15033171979) (lf 891794095985967124) (lf 1597573)) (node (lf 15503515811) (lf 125357211287616) (lf 15503515811) (lf 15503515811)) (node (lf 13758931085) (lf 8634085138372831739968) (lf 13758931085) (lf 13758931085)) (node (lf 2056379) (lf 138001460478000) (lf 2056379) (lf 2056379))) (node (node (lf 1663115) (lf 1026922976333217803) (lf 909811792090628122) (lf 1663115)) (node (lf 35737416605737) (lf 6040223784) (lf 35737416605737) (lf 35737416605737)) (node (lf 14899888326) (lf 1144030862041104468) (lf 14899888326) (lf 14899888326)) (node (lf 3195163) (lf 7231790284410349322248) (lf 3195163) (lf 3195163))) (node (node (lf 10182981044251920580612) (lf 94568200896536) (lf 855774095059959844) (lf 10182981044251920580612)) (node (lf 96114251527134608856825886) (lf 7822320301741961707564) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101304993) (lf 1103490769484300296) (lf 15101304993) (lf 15101304993)) (node (lf 3211591) (lf 855758701897170952) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 9150539907251877609496) (lf 108864000081990) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 1144026463994478644) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 137454725906602) (lf 1130512368456482842) (lf 137454725906602) (lf 137454725906602)) (node (lf 3408249) (lf 765693303332192276) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 17046790270) (lf 747687700647411734) (lf 1409392645)) (node (lf 102816082665643) (lf 123158993305676) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 8265096218100487585864) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544365527102) (lf 138002266783818) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 385035) (lf 954873081494143048) (lf 7231862355198526914592) (lf 385035)) (node (lf 12550824083) (lf 918844280247222312) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 1053967664244621402) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408169) (lf 5903651732698609958920) (lf 3408169) (lf 3408169))) (node (node (lf 13745439023113) (lf 900803493189976088) (lf 101166210547750) (lf 13745439023113)) (node (lf 1581121) (lf 8634031084182186917932) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1130496974353940492) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473749) (lf 7010429357724455305228) (lf 3473749) (lf 3473749))) (node (node (lf 8265006124671624741008) (lf 14227767336) (lf 122053173428312) (lf 8265006124671624741008)) (node (lf 15503777987) (lf 1144039658134208564) (lf 15503777987) (lf 15503777987)) (node (lf 13503516619794991923246) (lf 1130512368859136032) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 693635712381304852) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 136348770959400) (lf 5905973270) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 15704342618) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843345) (lf 8486529204579442917448) (lf 1843345) (lf 1843345)) (node (lf 3514795) (lf 1130525565414785092) (lf 3514795) (lf 3514795))) (node (node (lf 1433759) (lf 1008922873824018516) (lf 882806692772347936) (lf 1433759)) (node (lf 16711688377) (lf 126450683035688) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 9371981942711529554020) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 738665108900970504) (lf 3260721) (lf 3260721))) (node (node (lf 101165338624136) (lf 837753097467363352) (lf 93464394334250) (lf 101165338624136)) (node (lf 13624713411) (lf 9371999926323713490988) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 138001058529300) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408225) (lf 720652912099065868) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 126455380754476) (lf 11476983971) (lf 11476983971)) (node (lf 1646789) (lf 7822338323837052616762) (lf 1646789) (lf 1646789)) (node (lf 2007251) (lf 1103489671851704356) (lf 2007251) (lf 2007251)) (node (lf 1008889888475185176) (lf 738671708655091732) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 286727) (lf 13690830855) (lf 81371242823700) (lf 286727)) (node (lf 125355869642914) (lf 12482986042) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053955576127045770) (lf 7527172407557188288576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1693419988264583256) (lf 137999850258470) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7379382255801213173892) (lf 9060433972) (lf 7453223280784909303834) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 918828887084204072) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 8412724216084984234060) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 7305541231908302716936) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 1144037459983581280) (lf 765702102512386084) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 7084387488397454164012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621381278) (lf 1103472077786349576) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408193) (lf 882780298319101960) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 8633977029991542095896) (lf 909834881834975280) (lf 4228112407)) (node (lf 117111478853827) (lf 1008916274136809524) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084387) (lf 138003608223766) (lf 61030211084387) (lf 61030211084387)) (node (lf 3342701) (lf 7305766414088694906892) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1204363) (lf 15301959780) (lf 999880487445659668) (lf 1204363)) (node (lf 22542605918217) (lf 139650862661696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 8634112159970596012096) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 111058526748720) (lf 2056413) (lf 2056413))) (node (node (lf 9887797121270329483274) (lf 1116994971498381370) (lf 101165405241370) (lf 9887797121270329483274)) (node (lf 11215841098488869093392) (lf 864793387331960872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 9371954912317672259668) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 8191020976244990836744) (lf 3178785) (lf 3178785))) (node (node (lf 83572884127876) (lf 109961363914776) (lf 909817290588504100) (lf 83572884127876)) (node (lf 106115691405487) (lf 9150485875051465343020) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 134699301928968) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 891787500392595464) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919787536) (lf 8486511163792654336024) (lf 12348932184) (lf 87046201075363972919787536)) (node (lf 1630279) (lf 1035944469373550644) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 1130525562596212762) (lf 7315742797) (lf 7315742797)) (node (lf 3506553) (lf 891794094777614356) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 102258474024971) (lf 891802890870751254) (lf 4630683653)) (node (lf 129205167038635) (lf 136353133035596) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101190345) (lf 9150539933640156676168) (lf 15101190345) (lf 15101190345)) (node (lf 3162371) (lf 1130511271360757822) (lf 3162371) (lf 3162371))) (node (node (lf 81605370723245044590002182) (lf 1026930675532202056) (lf 747685502295261216) (lf 81605370723245044590002182)) (node (lf 11363716796102272647188) (lf 1035937872303685672) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961290) (lf 1144040757645852762) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195179) (lf 7305604282303086018568) (lf 3195179) (lf 3195179))) (node (node (lf 48929945346057) (lf 1026904284635398168) (lf 855775194571587622) (lf 48929945346057)) (node (lf 175926222913568) (lf 1035922479141044268) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382426148) (lf 1130512367516958732) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342681) (lf 666609716570521612) (lf 3342681) (lf 3342681))) (node (node (lf 2885984291) (lf 15704342568) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 8486367067296275890234) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 134700912541728) (lf 974947) (lf 974947)) (node (lf 83571943604235) (lf 6272613642368306118676) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 319495) (lf 918828887084204043) (lf 12348751894) (lf 319495)) (node (lf 11068532859376786292772) (lf 126458870415456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1745107) (lf 8634112164368642523208) (lf 1745107) (lf 1745107)) (node (lf 3227913) (lf 134703462678598) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 1035944471856726100) (lf 7453340377673756033056) (lf 1187857)) (node (lf 1531963) (lf 1117015860944044072) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 9372063010803357253738) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 7305649318299359805448) (lf 3424565) (lf 3424565))) (node (node (lf 10404224882845061103626) (lf 1008889885857579032) (lf 7453340383171314171946) (lf 10404224882845061103626)) (node (lf 14161600707) (lf 102260621656116) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 137999044263958) (lf 15504007335) (lf 15504007335)) (node (lf 3539297) (lf 738667310608580620) (lf 3539297) (lf 3539297))) (node (node (lf 15235113123) (lf 12482723892) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 9150503897146556252218) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 137999716040740) (lf 2056371) (lf 2056371)) (node (lf 1143997877296545816) (lf 7231871355800711905300) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 286739) (lf 14228185172) (lf 7305766418486741418004) (lf 286739)) (node (lf 125355869642884) (lf 128655343566906) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551661581) (lf 9150485886046581620800) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712106168) (lf 1130512369530224682) (lf 16712106168) (lf 16712106168))) (node (node (lf 1138699) (lf 136348770959412) (lf 7453232287984164061210) (lf 1138699)) (node (lf 4228243495) (lf 1026915279751708712) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 8634103159368411021388) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 5682263782215928414216) (lf 3162391) (lf 3162391))) (node (node (lf 12013756563) (lf 1144039658134208523) (lf 909817289648767012) (lf 12013756563)) (node (lf 12953559213) (lf 8633913990591875072044) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 1130496974085505032) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 855785093397463048) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 918817892907712536) (lf 111056580591664) (lf 12819112095)) (node (lf 117111747322053) (lf 1144024264971190324) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076801099) (lf 1130494776270176282) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342703) (lf 7453376395475658784780) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597587) (lf 15704342535) (lf 909811792090447894) (lf 1597587)) (node (lf 1333088032240467976) (lf 123158724870216) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989319) (lf 918844281186779208) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 16442392624) (lf 1810621) (lf 1810621))) (node (node (lf 774698310208405636) (lf 900825487650652224) (lf 855768597501820954) (lf 774698310208405636)) (node (lf 3959857203) (lf 1026922976333217832) (lf 3959857203) (lf 3959857203)) (node (lf 53332287234073) (lf 9371972926716181774420) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195173) (lf 738665108095549448) (lf 3195173) (lf 3195173))) (node (node (lf 116558434312324) (lf 123155503644696) (lf 101166210220070) (lf 116558434312324)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 137997836992520) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 666609712141336588) (lf 3244363) (lf 3244363))) (node (node (lf 106113677861009) (lf 8634103130781108699160) (lf 999903577189843006) (lf 106113677861009)) (node (lf 12027628456416746422278) (lf 125351037190196) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315497005) (lf 1130494776672829472) (lf 7315497005) (lf 7315497005)) (node (lf 3375485) (lf 5903651739295679725588) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074084997) (lf 116557561364520) (lf 101166210138134) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 125358553464916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679561) (lf 1053952271081750600) (lf 1679561) (lf 1679561)) (node (lf 3227907) (lf 138001460691006) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 112156226453515) (lf 747685504979615776) (lf 1433745)) (node (lf 12819308711) (lf 1053954470104891432) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825607806998102042) (lf 8486529217773582450784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326251) (lf 6051252706886319079432) (lf 3326251) (lf 3326251))) (node (node (lf 48930482233353) (lf 7379472332187444281368) (lf 7453376409769309945894) (lf 48930482233353)) (node (lf 106115624304800) (lf 9150593961442522431532) (lf 106115624304800) (lf 106115624304800)) (node (lf 15369789637) (lf 137998105427980) (lf 15369789637) (lf 15369789637)) (node (lf 3473755) (lf 909804095509020684) (lf 3473755) (lf 3473755))) (node (node (lf 3422871587) (lf 102266124582956) (lf 3422871587) (lf 3422871587)) (node (lf 1477229061188665352) (lf 7822320309438543102010) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1007699) (lf 1103473179177041956) (lf 1007699) (lf 1007699)) (node (lf 10200743947) (lf 7305631310497920057364) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 1630343) (lf 94564040146955) (lf 909834881834975254) (lf 1630343)) (node (lf 95119232770189) (lf 126459138850916) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 9371999941716876279880) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 134703731114058) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 1144030862913814612) (lf 882793493800976416) (lf 2214731785)) (node (lf 32439015923739) (lf 1117021358502264872) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 138000118751274) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359035) (lf 828753600028393480) (lf 3359035) (lf 3359035))) (node (node (lf 86871821664394) (lf 1116976278525083672) (lf 882798991359115306) (lf 86871821664394)) (node (lf 8338874188302428700867) (lf 1144016568389681204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892581) (lf 137999715434518) (lf 1892581) (lf 1892581)) (node (lf 3457381) (lf 7453232280287582666764) (lf 3457381) (lf 3457381))) (node (node (lf 55528088969251) (lf 14227767348) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979639883) (lf 8634031091878768312378) (lf 58829979639883) (lf 58829979639883)) (node (lf 1126034062429536434) (lf 101166210785318) (lf 1126034062429536434) (lf 1126034062429536434)) (node (lf 425995) (lf 747678909386244116) (lf 425995) (lf 425995))))) (node (node (node (node (lf 1106053) (lf 737291) (lf 7453367392674450538516) (lf 1106053)) (node (lf 10847144907794660253702) (lf 112163071557696) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980237) (lf 8265096213702441074752) (lf 13758980237) (lf 13758980237)) (node (lf 1007707) (lf 138000118513706) (lf 1007707) (lf 1007707))) (node (node (lf 614411) (lf 918836583665713163) (lf 828755800259641370) (lf 614411)) (node (lf 12819226795) (lf 1144008871808172072) (lf 12819226795) (lf 12819226795)) (node (lf 14899888326) (lf 9371999943915899535436) (lf 14899888326) (lf 14899888326)) (node (lf 3293463) (lf 6272559592575707807752) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122323) (lf 1117021359777448042) (lf 891813892295540772) (lf 46732801122323)) (node (lf 69823350956091) (lf 8412580083304722071596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401323098144) (lf 138001058430984) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260741) (lf 101164197281800) (lf 3260741) (lf 3260741))) (node (node (lf 14966841503) (lf 8265096191712208519192) (lf 909834889216999492) (lf 14966841503)) (node (lf 117111747289221) (lf 1026932871938015284) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288167125515646877738) (lf 138001058578458) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424627) (lf 76973196640268) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 16643981323) (lf 101165807435798) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 8633995070778330677320) (lf 1695947) (lf 1695947)) (node (lf 69826438225983) (lf 138001461477438) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 918828891447050372) (lf 1116998270033264704) (lf 999883785980543002) (lf 918828891447050372)) (node (lf 1532083) (lf 1144016568389681192) (lf 1532083) (lf 1532083)) (node (lf 12691900403601361141784) (lf 1026943867054456922) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227943) (lf 882780298318888968) (lf 3227943) (lf 3227943))) (node (node (lf 1252017190694215686) (lf 136349643374616) (lf 855785095410728998) (lf 1252017190694215686)) (node (lf 17114325179) (lf 9371864818334892130348) (lf 17114325179) (lf 17114325179)) (node (lf 15504007363) (lf 1130491476795719692) (lf 15504007363) (lf 15504007363)) (node (lf 3359055) (lf 6124985642184786214924) (lf 3359055) (lf 3359055))) (node (node (lf 864779649745617040) (lf 12482723880) (lf 107759522218052) (lf 864779649745617040)) (node (lf 12027736546106338197510) (lf 139646433181748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076833839) (lf 138001058627616) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473789) (lf 7010456383720266088468) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221601413) (lf 126452897726504) (lf 909820588183601174) (lf 13221601413)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (node (lf 1679505) (lf 8486511190180933402696) (lf 1679505) (lf 1679505)) (node (lf 3293443) (lf 1130512371275055172) (lf 3293443) (lf 3293443))) (node (node (lf 1695883) (lf 1035940073541779532) (lf 101165807566880) (lf 1695883)) (node (lf 12349489318) (lf 1117009263874179112) (lf 12349489318) (lf 12349489318)) (node (lf 6241869901) (lf 9371981940512506298464) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 7453205256490795139080) (lf 3522861) (lf 3522861))) (node (node (lf 101715094446217) (lf 8412490000317058220056) (lf 909818391576526886) (lf 101715094446217)) (node (lf 4765294659) (lf 9371972904725949218860) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 1103472078591655956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277151) (lf 7453178237092054122508) (lf 3277151) (lf 3277151))) (node (node (lf 11208532131) (lf 116559775957036) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 8486403096093294919738) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 137999715532836) (lf 679987) (lf 679987)) (node (lf 83571943833624) (lf 738671705970737172) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 40134926082057) (lf 1026915282369413164) (lf 122052099637270) (lf 40134926082057)) (node (lf 95119165653132) (lf 136354877866086) (lf 95119165653132) (lf 95119165653132)) (node (lf 51132995624981) (lf 8634031101774372962380) (lf 51132995624981) (lf 51132995624981)) (node (lf 3293453) (lf 16442572888) (lf 3293453) (lf 3293453))) (node (node (lf 10805715085) (lf 128649974726667) (lf 747687701318516772) (lf 10805715085)) (node (lf 11585104749883086422042) (lf 918828887084269612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382577569822) (lf 1103463281693196296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522875) (lf 747672310840082440) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 8486340027006813945880) (lf 107764488110128) (lf 1302559)) (node (lf 46734412161093) (lf 105559156588596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892553) (lf 16845832214) (lf 1892553) (lf 1892553)) (node (lf 3457383) (lf 101164465389580) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 15435874356) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385855918090) (lf 1053944574500356154) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958517) (lf 1130507971215212582) (lf 958517) (lf 958517)) (node (lf 12482723851) (lf 7453250299084138692628) (lf 12482723851) (lf 12482723851)))))) (node (node (node (node (node (lf 286725) (lf 13422362631) (lf 891794094777827348) (lf 286725)) (node (lf 125905692565667) (lf 109963645616186) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634004080183119200394) (lf 9150639005135377612858) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147495) (lf 134701315194918) (lf 8121147495) (lf 8121147495))) (node (node (lf 79791760605869320014209030) (lf 1116987274916986924) (lf 7453205266386399789082) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 94561490010152) (lf 3288719403) (lf 3288719403)) (node (lf 102762974708232082422267924) (lf 1053954470105006156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3293455) (lf 6272523563778688778248) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 1053965465221333003) (lf 747687704002871332) (lf 1204243)) (node (lf 105015911211163) (lf 1053936877918650412) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862815) (lf 1130488177992351752) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326271) (lf 7453250292487068925960) (lf 3326271) (lf 3326271))) (node (node (lf 2080595991) (lf 7822320290746845429784) (lf 909831583300042800) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 918844280247222324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040009) (lf 138002265882646) (lf 2040009) (lf 2040009)) (node (lf 3539307) (lf 891813890684928012) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1204359) (lf 15033524320) (lf 8191246162823429537812) (lf 1204359)) (node (lf 15503581351) (lf 126456722931776) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 9150593972437638709312) (lf 14832738445) (lf 14832738445)) (node (lf 1007725) (lf 134703328297008) (lf 1007725) (lf 1007725))) (node (node (lf 9887652990688889487364) (lf 1035930177937129530) (lf 84668301312026) (lf 9887652990688889487364)) (node (lf 26941055115281) (lf 123151745187880) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287332425) (lf 8412724220483030745172) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 7305577260705321746440) (lf 3244315) (lf 3244315))) (node (node (lf 83418980840614172431630340) (lf 10200973336) (lf 7305793448880598712356) (lf 83418980840614172431630340)) (node (lf 11732696719620923834398) (lf 8265042159511796252716) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709958095008) (lf 1130512367248523272) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227975) (lf 7305793433487435923464) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293649) (lf 9371900836136794882072) (lf 111063023157322) (lf 53330676293649)) (node (lf 8412634141899923931268) (lf 116554273030196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 137454725709994) (lf 1130514567479771162) (lf 137454725709994) (lf 137454725709994)) (node (lf 3424633) (lf 101165002047508) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 94560953106443) (lf 765702099425329174) (lf 2483134469)) (node (lf 129204361732267) (lf 125358016593996) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 8412670170690432434248) (lf 14966972615) (lf 14966972615)) (node (lf 17114808542) (lf 16443179096) (lf 17114808542) (lf 17114808542))) (node (node (lf 385055) (lf 1008916276754251848) (lf 7305649331493499338784) (lf 385055)) (node (lf 29140480991253) (lf 954873077803057192) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905947) (lf 1144039658134208602) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457321) (lf 6272586614173472079880) (lf 3457321) (lf 3457321))) (node (node (lf 48929945346069) (lf 954846689523728408) (lf 999900283486847014) (lf 48929945346069)) (node (lf 35738356162593) (lf 9150539918246993887276) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 137998104920076) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 7231790286609372577804) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453030032) (lf 737320) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503843527) (lf 1144040757645852724) (lf 15503843527) (lf 15503843527)) (node (lf 13503584176538449985582) (lf 1103492970118201376) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408255) (lf 693635713857699860) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 139646432772107) (lf 107764488110102) (lf 1105927)) (node (lf 59926403964941) (lf 16643981402) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008919579920498832) (lf 8634103157169387765832) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3383707) (lf 134703328641092) (lf 3383707) (lf 3383707))) (node (node (lf 1695903) (lf 1026937272333533268) (lf 891813892027105312) (lf 1695903)) (node (lf 16711622809) (lf 128649974726696) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 9150639028225121796196) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 828752500516749320) (lf 3309873) (lf 3309873))) (node (node (lf 101165808427144) (lf 900803493190074392) (lf 909828291207708714) (lf 101165808427144)) (node (lf 14161584323) (lf 9372062976718496792620) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1103489670777962516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440993) (lf 6272631652368769122316) (lf 3440993) (lf 3440993))) (node (node (lf 12013854883) (lf 128654404042796) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 918836584605384762) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 1130514568150859812) (lf 2007219) (lf 2007219)) (node (lf 1026904286984699928) (lf 6272640663966070390804) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 155659) (lf 13690830859) (lf 882806691967041556) (lf 155659)) (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 206716307161204) (lf 138000118186026) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 900799099506311300) (lf 125351036878859) (lf 738675007189975066) (lf 900799099506311300)) (node (lf 3154468903) (lf 954857684640038952) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 8634085144969901506636) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227925) (lf 7453115184498247565320) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 1035953267681312868) (lf 101166076002340) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 7379535393577343860780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 891787497708060680) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 9150485864056349065240) (lf 107758045659184) (lf 6375596055)) (node (lf 117111747289283) (lf 1026930672914726964) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030211084363) (lf 16845226006) (lf 61030211084363) (lf 61030211084363)) (node (lf 3162479) (lf 7453340366678639755276) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335435) (lf 15436144742) (lf 81371243151380) (lf 1335435)) (node (lf 26940786663433) (lf 112163608428616) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 9150639008433912496192) (lf 5302214727) (lf 5302214727)) (node (lf 2056381) (lf 134703730999344) (lf 2056381) (lf 2056381))) (node (node (lf 9887797121270128132100) (lf 1144016568994218042) (lf 7231979445490303877146) (lf 9887797121270128132100)) (node (lf 11215908654132681342992) (lf 900822184887795752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 8486529211176512684116) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 666607519023661064) (lf 3211553) (lf 3211553))) (node (node (lf 116558434312338) (lf 112160387203096) (lf 999889283538681892) (lf 116558434312338)) (node (lf 106115691405471) (lf 9371846803936382615596) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 137997836812296) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 909801897425715208) (lf 3424585) (lf 3424585))) (node (node (lf 106113677910169) (lf 8634085116382599184408) (lf 7305793463174249873470) (lf 106113677910169)) (node (lf 43435608825923) (lf 1117009263874179124) (lf 43435608825923) (lf 43435608825923)) (node (lf 7315742765) (lf 137999044952090) (lf 7315742765) (lf 7315742765)) (node (lf 3539321) (lf 909808493555531796) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 105562176487464) (lf 909817289648668694) (lf 4630814725)) (node (lf 129205167055019) (lf 139651667968076) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695945) (lf 9371900862525073948744) (lf 1695945) (lf 1695945)) (node (lf 3187075) (lf 1130512370872401982) (lf 3187075) (lf 3187075))) (node (node (lf 1187979) (lf 1117002668079775816) (lf 828753601639006240) (lf 1187979)) (node (lf 1387172460461588500) (lf 1053952271081603112) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961242) (lf 1117021358502264922) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244331) (lf 7453178234893030866952) (lf 3244331) (lf 3244331))) (node (node (lf 18143619751945) (lf 1053925882802274328) (lf 7305793449980110340134) (lf 18143619751945)) (node (lf 106115691389089) (lf 1053936877918961708) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604253569890156580) (lf 1130514566540247052) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 8191020978444014092300) (lf 3359067) (lf 3359067))) (node (node (lf 3422855203) (lf 16643981352) (lf 3422855203) (lf 3422855203)) (node (lf 40136939708425) (lf 8633941019886220738618) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 137999447425056) (lf 974931) (lf 974931)) (node (lf 112159246352395) (lf 720657307461222420) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 581639) (lf 918828891312324652) (lf 909831583300042774) (lf 581639)) (node (lf 11068532857727317475340) (lf 128657893703776) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 138001997561926) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 1053958868151468043) (lf 855771896036704288) (lf 1140957193)) (node (lf 34638576115755) (lf 1053967664244621352) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034767) (lf 134699302215688) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 7453223270889304653832) (lf 3473717) (lf 3473717))) (node (node (lf 10404368998033136959498) (lf 1026904284635496472) (lf 855777393594843178) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 1026922976333217844) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 134700912082966) (lf 15503777959) (lf 15503777959)) (node (lf 3375461) (lf 738667312084975628) (lf 3375461) (lf 3375461))) (node (node (lf 8338730055520019054755) (lf 12885426228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 8265096210403906191418) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 1130496976098770982) (lf 1859795) (lf 1859795)) (node (lf 11543085063) (lf 7305658332095684329492) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 548883) (lf 14227767307) (lf 7453340371076686266388) (lf 548883)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 8486421113790339317824) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056315) (lf 1103492970789290026) (lf 2056315) (lf 2056315))) (node (node (lf 106507) (lf 139646432870411) (lf 747682206444732442) (lf 106507)) (node (lf 7449468967) (lf 1035922479140667432) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 9150611993433217990732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 5903624711100845686792) (lf 3211543) (lf 3211543))) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 90165859450916) (lf 14161240211)) (node (lf 105565801365676) (lf 9150422824656682041388) (lf 105565801365676) (lf 105565801365676)) (node (lf 12986944728738600517664) (lf 134699301601288) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178821) (lf 882806691161735176) (lf 3178821) (lf 3178821))) (node (node (lf 14966595743) (lf 8265060162915189489688) (lf 122052099637296) (lf 14966595743)) (node (lf 125908377215173) (lf 954875276826345524) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 1103475377529241626) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 8191246158425383026700) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 15704342539) (lf 84668301131798) (lf 1597603)) (node (lf 1333091880732491784) (lf 125357748158536) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 8265060189303468556360) (lf 7449731143) (lf 7449731143)) (node (lf 137455329837244) (lf 16845045808) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 918813498284261508) (lf 918839886428602432) (lf 7305793443383040573466) (lf 918813498284261508)) (node (lf 3557187619) (lf 1035930175722176552) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 9371981933915436531796) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 747672307484508168) (lf 3227941) (lf 3227941))) (node (node (lf 10256524826167014998022) (lf 125354526933016) (lf 891803990382477350) (lf 10256524826167014998022)) (node (lf 17114341567) (lf 8412634126500250615852) (lf 17114341567) (lf 17114341567)) (node (lf 15369789635) (lf 1103463281961631756) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 5682263784414951669772) (lf 3293515) (lf 3293515))) (node (node (lf 123705863905425) (lf 9371999915328597213208) (lf 8191246189211708604484) (lf 123705863905425)) (node (lf 98531217785703672605851654) (lf 126450683035700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429720636300764741676) (lf 765699905435287584) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3391869) (lf 6125012668180596998164) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221568645) (lf 6040125451) (lf 891803990382395414) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 126458065109076) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758963857) (lf 1117002666804461640) (lf 13758963857) (lf 13758963857)) (node (lf 3252619) (lf 1130525565012131902) (lf 3252619) (lf 3252619))) (node (node (lf 1695889) (lf 112159514902604) (lf 7305676353091263610912) (lf 1695889)) (node (lf 12819259559) (lf 1117004865827602472) (lf 12819259559) (lf 12819259559)) (node (lf 1810525) (lf 9150612004428334268512) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 6125039683181291503624) (lf 3391789) (lf 3391789))) (node (node (lf 10330573015638421438472) (lf 7527046284777389129752) (lf 891803991590617126) (lf 10330573015638421438472)) (node (lf 106115624272032) (lf 9371954890327439704108) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789605) (lf 137998641578004) (lf 15369789605) (lf 15369789605)) (node (lf 3490139) (lf 76971719704588) (lf 3490139) (lf 3490139))) (node (node (lf 6644097059) (lf 105564659515436) (lf 6644097059) (lf 6644097059)) (node (lf 1477229061188648968) (lf 900822186095870010) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1007667) (lf 1130494776941264932) (lf 1007667) (lf 1007667)) (node (lf 10201686040) (lf 7453205263087864905748) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 1122313) (lf 1008900880973791243) (lf 107758045659158) (lf 1122313)) (node (lf 103915460059277) (lf 128658162139236) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 9372062992111659581512) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 138002265997386) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 123154631229530) (lf 7453376406470775062560) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 1144042956669141032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451359) (lf 16845283376) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391803) (lf 7231871349203642138632) (lf 3391803) (lf 3391803))) (node (node (lf 102265185853578) (lf 1143997876691959832) (lf 891806190613872682) (lf 102265185853578)) (node (lf 1613893) (lf 900825483422728244) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 137999849668630) (lf 16711999717) (lf 16711999717)) (node (lf 3506533) (lf 747674509863337996) (lf 3506533) (lf 3506533))) (node (node (lf 55528894275619) (lf 737332) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 9371900854828492554298) (lf 58829979607107) (lf 58829979607107)) (node (lf 991349) (lf 134702523793446) (lf 991349) (lf 991349)) (node (lf 1138740) (lf 765693303735009300) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 1138821) (lf 1138778) (lf 882786896731209748) (lf 1138821)) (node (lf 10847144907794593103878) (lf 116561118134336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 9150539929242110165056) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007675) (lf 1130525563669954602) (lf 1007675) (lf 1007675))) (node (node (lf 1155211) (lf 954865381221548043) (lf 7453250302382673575962) (lf 1155211)) (node (lf 12819226791) (lf 105557411659816) (lf 12819226791) (lf 12819226791)) (node (lf 1818834) (lf 9372062994310682837068) (lf 1818834) (lf 1818834)) (node (lf 3326231) (lf 666607514862911496) (lf 3326231) (lf 3326231))) (node (node (lf 46732801155093) (lf 1144042956669141003) (lf 909828290805055524) (lf 46732801155093)) (node (lf 69823350956079) (lf 8633941012189639344172) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321437) (lf 1130507969201946632) (lf 15101321437) (lf 15101321437)) (node (lf 3293509) (lf 101164197462024) (lf 3293509) (lf 3293509))) (node (node (lf 1318945) (lf 8412670144302153367576) (lf 107764488273988) (lf 1318945)) (node (lf 125907840311429) (lf 1035940071326974004) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288176132714901618730) (lf 1130507970409906202) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506547) (lf 693635708220522516) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 16644137080) (lf 891800691847462934) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 9150503904843137646664) (lf 1695943) (lf 1695943)) (node (lf 14093884496544902529118) (lf 134703329247300) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 139271) (lf 918844284475113544) (lf 84669778034714) (lf 139271)) (node (lf 1466531) (lf 105559156588584) (lf 1466531) (lf 1466531)) (node (lf 12691900407449987383320) (lf 1035951066443415642) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260711) (lf 891787497707847688) (lf 3260711) (lf 3260711))) (node (node (lf 1252017190627065862) (lf 139648178307096) (lf 882806693175001126) (lf 1252017190627065862)) (node (lf 17114325167) (lf 954857685043019820) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 1103472078054785036) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 6272559594774731063308) (lf 3375445) (lf 3375445))) (node (node (lf 1008894837821472912) (lf 12885426216) (lf 999907975236354118) (lf 1008894837821472912)) (node (lf 13490512067) (lf 1026943867054456884) (lf 13490512067) (lf 13490512067)) (node (lf 69826438324303) (lf 1130507970812559392) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506557) (lf 7231817312605183361044) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074183301) (lf 126450682626059) (lf 93464394285078) (lf 11074183301)) (node (lf 26941055131685) (lf 15033172058) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843401) (lf 8634085142770878251080) (lf 1843401) (lf 1843401)) (node (lf 3318163) (lf 1103492972534120516) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 1053954472319729740) (lf 891800691847594016) (lf 1302663)) (node (lf 12752191654) (lf 1144030862041055272) (lf 12752191654) (lf 12752191654)) (node (lf 6510321749) (lf 9150639026026098540640) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 720650713075810312) (lf 3178801) (lf 3178801))) (node (node (lf 101715631349897) (lf 8486276976612030644248) (lf 999890383050309670) (lf 101715631349897)) (node (lf 5033730115) (lf 9150620983040286703660) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1130493676355878932) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 693631314334793740) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 11543461932) (lf 11476967587) (lf 11476967587)) (node (lf 1646791) (lf 8633977048683239768122) (lf 1646791) (lf 1646791)) (node (lf 111830139851395718072385586) (lf 134702523777060) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 900803497418096664) (lf 7231862348601457147924) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 79790579942186610048679940) (lf 1035922481355735084) (lf 7382695958) (lf 79790579942186610048679940)) (node (lf 103365704237196) (lf 139653412798566) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076821) (lf 9150539935839179931724) (lf 51133264076821) (lf 51133264076821)) (node (lf 3162383) (lf 16845226072) (lf 3162383) (lf 3162383))) (node (node (lf 1187981) (lf 128652189450330) (lf 828753601907441700) (lf 1187981)) (node (lf 105016045559987) (lf 954857684640104492) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321423) (lf 1130484879457419272) (lf 15101321423) (lf 15101321423)) (node (lf 3211583) (lf 765686706665242632) (lf 3211583) (lf 3211583))) (node (node (lf 2214846491) (lf 8633913979596758794264) (lf 108863999754288) (lf 2214846491)) (node (lf 55530505183301) (lf 1026926274868150324) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999689) (lf 138001460477974) (lf 16711999689) (lf 16711999689)) (node (lf 3391851) (lf 891789696731316236) (lf 3391851) (lf 3391851))) (node (node (lf 55528894341157) (lf 15704342580) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 1116994970223067194) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 1130511269750145062) (lf 2040053) (lf 2040053)) (node (lf 12483387450) (lf 765693306419363860) (lf 12483387450) (lf 12483387450)))))) (node (node (node (node (node (lf 548869) (lf 13422878792) (lf 909808493555744788) (lf 548869)) (node (lf 125905692565637) (lf 112162668904506) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053955576194228362) (lf 9371999934020294885434) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8523800679) (lf 137999850078246) (lf 8523800679) (lf 8523800679))) (node (node (lf 110511187370117) (lf 1144008871808172043) (lf 720660608680460314) (lf 110511187370117)) (node (lf 3288719399) (lf 864785690750451752) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 1117004865827717196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326223) (lf 630578717843881992) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 747687705479266340) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 1116987273641361452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587343) (lf 1103469878763061256) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 765686709349597192) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8265042148516679974936) (lf 104459510726704) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 954873077803057204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136354878750920) (lf 16442392598) (lf 136354878750920) (lf 136354878750920)) (node (lf 3195245) (lf 909828289194442764) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1335431) (lf 15301640199) (lf 909808494495481876) (lf 1335431)) (node (lf 1035923583015338118) (lf 128655746220096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 8634103152771341254720) (lf 121509793800333) (lf 121509793800333)) (node (lf 893021) (lf 134703462531120) (lf 893021) (lf 893021))) (node (node (lf 9887797105876965343236) (lf 1053944574500093963) (lf 84669777707034) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 136347495333928) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769429) (lf 8634085149367948017748) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7453151213295266594824) (lf 3277083) (lf 3277083))) (node (node (lf 117108257235091) (lf 102264782405656) (lf 882795692824231972) (lf 117108257235091)) (node (lf 11732696719070832476190) (lf 8412616112101741101100) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1859683) (lf 1103492968507588616) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 882780299661443080) (lf 3260743) (lf 3260743))) (node (node (lf 10625612834976808763408) (lf 1053925882802683928) (lf 111063023337546) (lf 10625612834976808763408)) (node (lf 8412670170696942895236) (lf 1008922871206674484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1126029114627145898) (lf 134700509888538) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3449251) (lf 855765297221779476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 9060122664) (lf 90163174998038) (lf 4630618117)) (node (lf 102815948431523) (lf 126457528238156) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101190349) (lf 8486457146985404858440) (lf 15101190349) (lf 15101190349)) (node (lf 17114808510) (lf 138003608961118) (lf 17114808510) (lf 17114808510))) (node (node (lf 647199) (lf 1008916274136809483) (lf 7453223284083444187168) (lf 647199)) (node (lf 1387172460461703204) (lf 109957203165224) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 1053968763756265562) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 828747002958528520) (lf 3522857) (lf 3522857))) (node (node (lf 18143619768329) (lf 83568923836440) (lf 101166210727974) (lf 18143619768329)) (node (lf 175926223028272) (lf 1008900880974168108) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 138001058463756) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539285) (lf 7305577262904345001996) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 15033172008) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1144050653250650164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538181550126) (lf 1130514567882424352) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441023) (lf 6051252713483388846100) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 837764092583575563) (lf 108863999754262) (lf 73735)) (node (lf 26941055082509) (lf 17046683738) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 9150611991234194735176) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 138001863524420) (lf 3178761) (lf 3178761))) (node (node (lf 1695919) (lf 1026937269984591883) (lf 909828290536620064) (lf 1695919)) (node (lf 136902151184537) (lf 139646433181736) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832804045) (lf 9371999957110039068772) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 7010501413119470108680) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 954846689523826712) (lf 101166478983210) (lf 1269787)) (node (lf 15235326147) (lf 900822184887795764) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012120989734) (lf 134700107235348) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490145) (lf 7010501415318493364236) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 136350985551916) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 8412634134196832010298) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 134701180977188) (lf 2056419) (lf 2056419)) (node (lf 1035911486239457304) (lf 747678905225494548) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 286731) (lf 13691347020) (lf 891813891221798932) (lf 286731)) (node (lf 125355399856260) (lf 125356808634426) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710789) (lf 8265042170506912530496) (lf 59928551710789) (lf 59928551710789)) (node (lf 1693419988264583256) (lf 138001058709546) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 900803497552822404) (lf 126452897726516) (lf 6272640667264605274138) (lf 900803497552822404)) (node (lf 4228243499) (lf 94564040146984) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364932) (lf 9371954907919625748556) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3277077) (lf 630578720528236552) (lf 3277077) (lf 3277077))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 882795691481890852) (lf 12013707411)) (node (lf 12953559227) (lf 7527109346167288709164) (lf 12953559227) (lf 12953559227)) (node (lf 53332690051105) (lf 1103473177297993736) (lf 53332690051105) (lf 53332690051105)) (node (lf 3506497) (lf 909801896485978120) (lf 3506497) (lf 3506497))) (node (node (lf 6375858207) (lf 9371846792941266337816) (lf 909835981346619440) (lf 6375858207)) (node (lf 125907840311491) (lf 1035937872303685684) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030211084331) (lf 1130491477735243802) (lf 61030211084331) (lf 61030211084331)) (node (lf 3285391) (lf 855760900920426508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 15435874315) (lf 765696601867108374) (lf 1597579)) (node (lf 26940786647049) (lf 116561655005256) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 9371999937318829768768) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 111058929401904) (lf 2007261) (lf 2007261))) (node (node (lf 112711552868493) (lf 1144016568389681163) (lf 7305766421785276301338) (lf 112711552868493)) (node (lf 11215908654132681310224) (lf 918836583665713192) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865689) (lf 8634103163766457532500) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 693629111150755848) (lf 3244321) (lf 3244321))) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 828755801064947750) (lf 954846693886673028)) (node (lf 140200686117051) (lf 7822338316140471222316) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913024035) (lf 1130525561388253192) (lf 6913024035) (lf 6913024035)) (node (lf 3490121) (lf 999873890375893000) (lf 3490121) (lf 3490121))) (node (node (lf 123705863954585) (lf 9150593950447406153752) (lf 891817185730150462) (lf 123705863954585)) (node (lf 56629748359235) (lf 1144030862041055284) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693645) (lf 1103472079396962336) (lf 7315693645) (lf 7315693645)) (node (lf 3187075) (lf 81369766215700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 109960223064104) (lf 90165859352598) (lf 9463472261)) (node (lf 129205167022243) (lf 14227816532) (lf 129205167022243) (lf 129205167022243)) (node (lf 1843407) (lf 1008916274136957000) (lf 1843407) (lf 1843407)) (node (lf 3195139) (lf 1130514569895690302) (lf 3195139) (lf 3195139))) (node (node (lf 1187975) (lf 1144024264971190283) (lf 7305658338692754096160) (lf 1187975)) (node (lf 12819308723) (lf 954875276826345512) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608357357895706) (lf 1144042956669141082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260715) (lf 693629115311538184) (lf 3260715) (lf 3260715))) (node (node (lf 48930482233365) (lf 1143997876691861528) (lf 7453367402570055188518) (lf 48930482233365)) (node (lf 106115557171361) (lf 8412724198492798189612) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076771388835266596) (lf 134699570364428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391835) (lf 666609718046916620) (lf 3391835) (lf 3391835))) (node (node (lf 6644080675) (lf 17046683688) (lf 6644080675) (lf 6644080675)) (node (lf 48933166964745) (lf 9371810782835944980538) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 1130525562998865952) (lf 974899) (lf 974899)) (node (lf 136348502523915) (lf 828750302298767380) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122439) (lf 954857684640038923) (lf 104459510726678) (lf 1122439)) (node (lf 11068532859376786243596) (lf 136354475212896) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 9371981927318366765128) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 1130525565549002822) (lf 3293449) (lf 3293449))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 7305793446681575456800) (lf 2214731789)) (node (lf 34638576115739) (lf 1117018059967332392) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 137998105485324) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 738665111585325064) (lf 3506485) (lf 3506485))) (node (node (lf 10404369013426501148682) (lf 1035911484024455192) (lf 7305793452179133595690) (lf 10404369013426501148682)) (node (lf 14161633475) (lf 1035930175722176564) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 137999446966294) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391845) (lf 828753600296828940) (lf 3391845) (lf 3391845))) (node (node (lf 1351717) (lf 13422362676) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 8412670162993851039802) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 134701314867238) (lf 1859763) (lf 1859763)) (node (lf 11543085067) (lf 7453232284685629177876) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548899) (lf 14228217940) (lf 855765298966937620) (lf 548899)) (node (lf 10846892702916925472774) (lf 139650460008506) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980293) (lf 8633995066380284166208) (lf 13758980293) (lf 13758980293)) (node (lf 1040507) (lf 1130514568553513002) (lf 1040507) (lf 1040507))) (node (node (lf 221195) (lf 864793392365174842) (lf 747682207921127450) (lf 221195)) (node (lf 7449600047) (lf 1053936877918584872) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653250196) (lf 9371972922318135263308) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227927) (lf 6051198663690790535176) (lf 3227927) (lf 3227927))) (node (node (lf 945853788618653843) (lf 1117019160754192486) (lf 90167335845924) (lf 945853788618653843)) (node (lf 1564735) (lf 9371783753541599313964) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 137997836484616) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195205) (lf 891813890416492552) (lf 3195205) (lf 3195205))) (node (node (lf 12819095707) (lf 8412634115505134338072) (lf 7382695984) (lf 12819095707)) (node (lf 117111478853765) (lf 112156226453556) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176133265261609034) (lf 1130496975293464602) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359091) (lf 909804096448970764) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 15704612970) (lf 84669777526806) (lf 7158066364012550996100)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8412634141893413404744) (lf 7449862223) (lf 7449862223)) (node (lf 2089087) (lf 138003608223792) (lf 2089087) (lf 2089087))) (node (node (lf 7527046280383705464964) (lf 954868683447631936) (lf 891797394520850458) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 1053944574500093992) (lf 3557187603) (lf 3557187603)) (node (lf 66526426767385) (lf 9371999948313946046548) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 74770012094472) (lf 3162407) (lf 3162407))) (node (node (lf 10256524826167014998022) (lf 126454038577176) (lf 909818389160394790) (lf 10256524826167014998022)) (node (lf 12819325103) (lf 8633995055385167888428) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 1130484879725854732) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 5903624713299868942348) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454617) (lf 11543085096) (lf 909834882774548548) (lf 123708011454617)) (node (lf 12027736542807803314182) (lf 128649974726708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324327) (lf 1130496975696117792) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 6272586620770541846548) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 123154362794024) (lf 909818389160312854) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 128657088397396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1843405) (lf 1144024264971337800) (lf 1843405) (lf 1843405)) (node (lf 3260675) (lf 138001460871230) (lf 3260675) (lf 3260675))) (node (node (lf 1302667) (lf 1008918476045942860) (lf 7453250305681208459296) (lf 1302667)) (node (lf 104465954128038) (lf 1026937269984591912) (lf 104465954128038) (lf 104465954128038)) (node (lf 6510321755) (lf 9371972933313251541088) (lf 6510321755) (lf 6510321755)) (node (lf 3440941) (lf 720650710391455752) (lf 3440941) (lf 3440941))) (node (node (lf 88520954912905) (lf 7822194189957278826520) (lf 909818390100131878) (lf 88520954912905)) (node (lf 106115490054304) (lf 8634103141776224976940) (lf 106115490054304) (lf 106115490054304)) (node (lf 125909316706469) (lf 1130488178797658132) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539291) (lf 6051225687487578062860) (lf 3539291) (lf 3539291))) (node (node (lf 3422904355) (lf 109962706092076) (lf 3422904355) (lf 3422904355)) (node (lf 13490512069) (lf 8265042167208377647162) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 1130496975964553252) (lf 811091) (lf 811091)) (node (lf 83571943735320) (lf 720657310145576980) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 40133852274697) (lf 1026915282100977708) (lf 108857557303318) (lf 40133852274697)) (node (lf 103915460010125) (lf 136354743648356) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 8265096220299510841420) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 1130525565817438282) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 125353386082394) (lf 891800693055733792) (lf 3288604689)) (node (lf 11585104751532957909018) (lf 864785690750517292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 16845283438) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440955) (lf 7305658325498614562824) (lf 3440955) (lf 3440955))) (node (node (lf 102264984453258) (lf 7379535382582227583000) (lf 909820589123387434) (lf 102264984453258)) (node (lf 46734143692867) (lf 918839882200645684) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504023753) (lf 138000118136854) (lf 15504023753) (lf 15504023753)) (node (lf 3539301) (lf 7453250294686092181516) (lf 3539301) (lf 3539301))) (node (node (lf 29140078370853) (lf 15033172020) (lf 29140078370853) (lf 29140078370853)) (node (lf 99739700883462732043010058) (lf 1026922976333479994) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 101166210834470) (lf 958565) (lf 958565)) (node (lf 12482723847) (lf 7231889370199221420052) (lf 12482723847) (lf 12482723847))))) (node (node (node (node (lf 1204357) (lf 15033171975) (lf 882786898207604756) (lf 1204357)) (node (lf 11745419427) (lf 12885639232) (lf 11745419427) (lf 11745419427)) (node (lf 121509793849485) (lf 1035933474257322048) (lf 121509793849485) (lf 121509793849485)) (node (lf 2089211) (lf 138000118693930) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 102260621656075) (lf 765696604954247194) (lf 1269899)) (node (lf 104465350082726) (lf 109955995041832) (lf 104465350082726) (lf 104465350082726)) (node (lf 1720518) (lf 1026937269984641108) (lf 1720518) (lf 1720518)) (node (lf 3522841) (lf 828743704423596040) (lf 3522841) (lf 3522841))) (node (node (lf 46732801122309) (lf 1144050654123114616) (lf 101166076510244) (lf 46732801122309)) (node (lf 69823350956063) (lf 9371810775139363586092) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212065) (lf 1103489669972656136) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342661) (lf 7305766411889671651336) (lf 3342661) (lf 3342661))) (node (node (lf 35736342749209) (lf 8486457120597125791768) (lf 107764488454212) (lf 35736342749209)) (node (lf 125908377182341) (lf 1053954470104891444) (lf 125908377182341) (lf 125908377182341)) (node (lf 129207851638955) (lf 1103489671180615706) (lf 129207851638955) (lf 129207851638955)) (node (lf 3252619) (lf 720657306387398676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 17046683655) (lf 909815090625380374) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827023) (lf 9371864833728054919240) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529086) (lf 134703463465030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 253969) (lf 954873081225707592) (lf 6125057710773940551712) (lf 253969)) (node (lf 1466515) (lf 1026926274868150312) (lf 1466515) (lf 1466515)) (node (lf 52233044189211) (lf 1144037459110920282) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309863) (lf 909801896485765128) (lf 3309863) (lf 3309863))) (node (node (lf 1253401) (lf 774702701744554008) (lf 891813892429758502) (lf 1253401)) (node (lf 17114325151) (lf 8265096202707324796972) (lf 17114325151) (lf 17114325151)) (node (lf 15772442819) (lf 1130493675819008012) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 666609713886167052) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079192) (lf 13422362664) (lf 999910174259609674) (lf 1008911880453079192)) (node (lf 13893181639) (lf 1117015860944044084) (lf 13893181639) (lf 13893181639)) (node (lf 69826438291535) (lf 1103489671583268896) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539325) (lf 7305604288900155785236) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 128652189450280) (lf 12348424214) (lf 13221666949)) (node (lf 26941055131661) (lf 15301640282) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101141137) (lf 9150593976835685220424) (lf 15101141137) (lf 15101141137)) (node (lf 3350935) (lf 1130514570298343492) (lf 3350935) (lf 3350935))) (node (node (lf 1433735) (lf 1117004866834595916) (lf 909815090625511456) (lf 1433735)) (node (lf 12752142502) (lf 123151745499176) (lf 12752142502) (lf 12752142502)) (node (lf 6510321741) (lf 9372063005305799114848) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 6125057697579801018376) (lf 3211569) (lf 3211569))) (node (node (lf 87971199090824) (lf 8633850929201975492632) (lf 91266847801382) (lf 87971199090824)) (node (lf 5033746499) (lf 9371981911925203976236) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 1103473178103300116) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342687) (lf 7305631306099873546252) (lf 3342687) (lf 3342687))) (node (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 9150485882748046737466) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 138001058660388) (lf 2056437) (lf 2056437)) (node (lf 954846692946640920) (lf 7305649324896429572116) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 79791760533807327459983364) (lf 1053936879865249836) (lf 6125039693076896153626) (lf 79791760533807327459983364)) (node (lf 846771849111306380) (lf 136355146301546) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 9371900864724097204300) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 138003608354910) (lf 3211535) (lf 3211535))) (node (node (lf 10805715081) (lf 1026943867054456843) (lf 7231871364596804927524) (lf 10805715081)) (node (lf 105016045559963) (lf 94564040212524) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603743) (lf 134699301388296) (lf 17114603743) (lf 17114603743)) (node (lf 3244351) (lf 828755799051681800) (lf 3244351) (lf 3244351))) (node (node (lf 2214846487) (lf 7822284261949826400280) (lf 111063023042608) (lf 2214846487)) (node (lf 55531042054213) (lf 1035933474257109044) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040037) (lf 134703328296982) (lf 2040037) (lf 2040037)) (node (lf 3441003) (lf 909804095509233676) (lf 3441003) (lf 3441003))) (node (node (lf 55528894275589) (lf 16643981364) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509478091) (lf 1144016568389943354) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007269) (lf 1130512369261789222) (lf 2007269) (lf 2007269)) (node (lf 12886007872) (lf 101165002260500) (lf 12886007872) (lf 12886007872)))))))
set_option maxRecDepth 524288 in
private def p35921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1964724829d04f24b160f18258a55b0f5c1d24e498cb237ac96592c50bd2382c724822b1a6601bc027808d25170f8424f4e498cb237ac70581c900d605d412d862d0c46187c72480bf018a05ec71c827905360d04943c34325a148be91782a89c9338e432c8deb1c160724965809d02ea18b4311862104f20a6c12c8031256a36b404b928724ee03dc6e886611c914a1e311829b0c424b2c04e8259004e4b14215927d01d2066c73f5277850e01ac065926f8d02195435d82168cb34b2c962817504e6016470f8e3901320a1432c80dd02f6066c0cb81931cfe36346d68dd124fa01a407b80cb0d02195435d926f1c164a241168d33011204fc95646599c724a1c6998659045a49bc7054659a51604fc9478dad250e34cc03386590c9a1a4c6c692772563061409a4659a51604fc96581751c724a1c69980f500ce19646e882731c3e0a1412d86230c3e17ac33386dd00fa0aa401e83431ad20d040ac92a3853a0b6a945c6591ba24b140dd865925454a1e32c8dd1259601649048e488cb338e430f928b01ee196406f80e7053a382c03592b11a664b4c09f8d8d1cfa49dc09a86930c9a1aac0d4850d0a224a1a96ac64d0d2604da958c659053a382c96581751c7208b41398e1f03a20a149588d8ca5a74b2c02c92c501114b46154922f042d4b3e3d786b68cb3067496581751c7209cc70f8059258a18b4311861f06820d5c17086591a664b360378088a5974b1c0ba52c98f621a8a963c62d0c46188413e828101420a6c96152c582ea18b43118621019a034c07e827d05024b0e0ee82588e431ebc39052c18f6219fa0bac1751c914ace35581a8a55b042c03492baa4f318b4311861f24f105d6959866102ea38e2330c6230c3e064c1a6834082eb4a7c70f866104ba37ac12f8d5300b2027414286231ba24a2c95b8d33016603440ba82d31b5a3634705810b03a24ab232cc06701ee4a2c14280990cb2066c0cb8e7f1b1a36b493e8147257f042c95ec0cb25771a0495cc6550d2e04da32cc2850c46187c1a082d30686363470581470cb14ade02c809d01f202ca95ac19724e54ace330929f1c3e034c06c8e3904ba097c6f58d530dc701640594659845a03dc94581a70d62196437182aea56301ac10b86b70c9a199c07a928b255a051c001807ca55f056c04452ad80d6051c1168135042e4aae34c878f0d794aa609a807d254f1a4c3d78666a54b1ec434546619c9238e44db8661041637ac11482d31c154a8e6e8834d1c914a863e18796a53f188c310929181424a4294ec41b080d49de082810b24ed4836051920ca537197435f5299a46a128a94bc15d009e022294ac7c50efb1edc3be52938d7e032c32e8684a5230a6c12a420b84160084109528f8c464a3604f8174a51705fc6c6528983a2085a943c50b1cfd4a16154928381961b74940c7af0cf949fe02b80b2a4fb1884219842f24f739c491a8e78811f01bc047527981a647361ab834099ef180c31f91cd0c15198667b86210afe19845b04b5d804600d4104466199ee160473e861f16562d942b98b5d0c0e14b493c87c70cc21de42b183cf079634cc73391ed80aa47b293cc61f16ca185418b863ea4ef49cc6d646658c7e1f0433287b38f6618a293ac0ff011149ce3118179813e05e267bc31719ee18548e7861f13d1473e30191cea4e317a41e38445093949be1698e48a4db18041c984e7091d495e92b86f283cf07940f385f28c1f120c3a2860f0cc7198c3d5526b8c0a182a934c60324b5492e92586f2a4cf1e8c374c7b70dd149763d286610e1a0d1a28bc6290a2e49743da46138bfa0b8c30952658ece198c3878348a4c7484401b52618cca1c2292fc1a3069149763db8762a4b7185c32046eb8dd60d24330870ca4b31f0492bc7c30dcd495616492138c52484c375479b8f3617723a0c7a70e81191e30f8646a4a7017410652518eaa1da437c524f8e7a1d363e1874ca49b1d34925c7c30f4149263d386eaa48f00c40198542a48b0a6c12852438532094a920c513247f1e943d38764a47b007c01983a2a477077c0ee922aa47307741388250a46f043c0954b0f86260c3c58751f986d247e291ac0a308820da42055233825600c41075231855648be35b922d8f5e1b72185c62306220c2a915c623061548a630f9227862618d2912c0d501ca06f2911c06f01fe055c04552218e4e487e3c78698a43b01cc220921b878e48662b485f2a42f036c0708036a42b18a43b892138f4e1ee2908c1df03c217ca907c0a30c4234bc906c4430815482e2f6849ca41303fc037815d0111481e0ac8132a40b033c0e2c0dd038106fe0e280d1037d480e037920187d202328ffc5fd0c2547f607181c0a3f7187c3108623180d47ae03791eaa3f3028c2208402a3ef148c31a51f58a3a18d28f9cd29098e34ba28fc195037a147c31a51e381460d8c8f151f1887a47be03983d706c20f1a8f6c06f020247ae1f2808ca3d30654290843f0a15479e037843d07be0f1a8f2c06f02020f9404551e3882e10ec20151e18c520d1c3da87b70e15477e26d861b07de16ac8eec4cb0c521d348edc7c30f6547660f18250a3af17d4306854b23ab1e8c3b7c7b70edd474e2728634a3a3135c266444b8896117c07451cf8c1a18fc8e6c7a123971f0c3e051c9822a05ca8e3c5f5096218428e2c46d08de00da305c5f50c15) (ReplayFast.packedGroup 6 0x2dc1e3840d06b20fe23ecc1d101320a2c12d92c7047a165494e8d288c9b188c31080a10536095412c92c704e600c40e39341256a49dc04b8d048b7303dc3118621045a16e4050829b04aa09649638027006200d495a864d26a2025c3ec81471ad51936310842b086210dc2058e7701fa066c07445b9845a03dc03586210c3e4d3c9a6842b086210d49a985b90c9a199c6c18d85028e253c2de894c9b07188491a8d4b1b0600ec0a3807ca6a7188470b92351c254d3e04c87d9028e35da9a6c22d01ee01ac14586210c3e032c33e86810c9a195433386bb1a7635dc0a3807d129e253400285b7043134ee035828b01961a0432a86bb25112bc66a0806b02ea0a2c05e86210bce34ec9a6932d1a1208b49a78dc7246a15c46e184350ac2217457893511b6e4b2c941534f80d60a2c04d843101961a0432a86bb269e36dc9a8c0a10536188c3108259038e49da9a7c06b05164a229a6c1930cc20d3406981baa697158410e534980d64a2410d85611c254d1e3cf86baa68b042c94b534381ea4ca42ca8d28a68308a41168d0ca67f099c12f8dd69a7734ec0c9933d869a03fc0dd4d3b80de34ec99dc101011134ee0278053258e34ec6d88267045226da997c79f0cd516e6035828b0c42187c33e86b7019610c421a9323045a4aec2dc85bf15e94c8e3108d29246a3492721c06b045a4c8a6a0c0bd1c86350430f8d75265e05fc0c68db323d23822721c6230c42024c04b80991b2637b40cb8e429a8303ac07b80f51b6634440378d40a65f02f46ba932f02ea4cdc1459296a67301a409b53378c4210c421a92f19c0648d46ff529780d24bc26a0c0f501e2344494b8d40a65f0414085932ea66b0b1c92b82f6a6671f0c379533181ea03c494e8cf8a65f4ad46c94d4b8c42028c91a84070836352a996c0f701ea3422995c5fb058e499c3065329a53e03ac07b80f501e236dc6898d4303260d34037815d009e022c04e80b708a2070a993c197251d4c960bf81851b1d4be636592f9055534fe12e8d3ea44701449115323807a01f2990c5eb0cc20b6a734ce030ac239a297dd2fb015119d63d88674a5074a0c155531f8c42364c6d28561246a368a8edc5dd0c52476c3cb52a18a961774950876ca63b032c34086550d76086a98dc09b00d619fc34086510caa1a8c35d8219002605b298cc09900d6074495d823d0d724c5e3d886caa62b01ac95d53139c0634a495d80f524614c460be80cb014e4c3e33e87af0ce54c36078826705554ba604e92e8a53b10ec94e530b886210d4734465f8e56032c32f8686a5a71adc35f864d0cba199c39492d2a6131a040655307819619f4340864d0caa199c39292d3a5a60202982c79f0e494c0e35f875d0e514bb6035806d1bfd4aee0e88218a53b0274310929c9c8f17ac16d4e43a4e60a6c01882589c1f188421884351b7738c491a8e289a8f48d473740bd817a4b1c94f82d31a8e383a6bdc61f086e47a470e4d63820a042c95a8d969a8f05d4169829d00e218b4311861f01324bb46a38357068203440bd819b032e35ec6dd8e47257604fc0a0808900a2358a6a3d2ed02ea02f416992c7053a064c7218d46a60301f497fc00302694bf602992029c8735ec03892fd030a042c03480f104be0a4404c8e43020603a421592f09c87188405188830b2a390a97ed28f1b354bee33a92f98f621b7a976c2d31c4147360518659887603a205ec2d3017a0a740ba91cd25da05ec0cd81970326196297bd2f701954bd63cf86968cb3027432c92851c424bd402c8071011204fc723c28b1af636ec6cd8069021603dc09a8e4725ef1a5c3cf8680a5eb4a146bd92bb9a3601a414580f51b76366c723814702164aea979d21f02694bb614e91cd017a076c04e807101d2089c2b692eca5e3032c34092ef8caa1a5c09e52ed8bd210fc25152eb81961a1496fc2ad0dcb197437252d9830a06246c552d3800e0ed2942c0970132365a90bc1db00b2082205ec29d013a196403881750c5a188c30f85eb0bd209e496f80bd06820d0c16991cd01d24a3c96992e1022e4b647078d7b1c42366c1488185012e10ac04e85e90bce01a494280f51a36013c21d843d016e485c2118372a5cf365c0c28d76a5b3388496c8ddea5c3027493f52d984ba383a96bc7af0d254b4e16992d9009e4b5a05ec62d053a027432c827902ea03440bd819b032e064c970809905224b9c05e82d325a64ba602780b2a5cf01c46ed8d731b2236c46f480f7086e4afc09f8141028e35746868057011102f60ba829d013a196497082910132064c0cb819b02f6034431682790c4202f46dc8d991af238dc21b92e31a2e013c05b841b1c6216542638ae4a57f01a495f52e5827e0222971c069007e03cc0a392db80fa4a0606592810ccd02f60ba829d013a196497081cb0326065c0cd817b01ca18b413c825d05a64b8c04e8621017a03dc96d929d1b8d4b8e148809925c61b74326867d1c8f35ec7238069086e032a971c29105554b861698e0ea5bf008496c52dd8f1e1a9a96dc291013218842188595169a08f436586510cfe032c07b8d8f098e373a96cc62d053a027432c827905a6473405952d79bbe4b4e710822f1a35473631686230c3e034407d91cca597188c30f8239157616dc55a52c58c42187c54b8a9b0b6e2a5232cc6230c424b120bac62d0c4618840ba92cb013a)) (q (ReplayFast.packedGroup 6 0x49fc6d952f3814226d24bec14312f936266e68d88a4f34cbc33b522d821604d2907c2f10475481e01881769b43026411d4d8b8bea4bca1a5c2a30695355e18d83468c83177c93f86409aab18b414049b58c42188c9a546418bbe01d4320927902bd19062ef809f0c4619046ab814d028e483c6aa46418bbe481c0cc81970c820d0c30f8621136a48b46d08d7d1b1618ec6c64da18c46177c04f8da124eb04140bb522d8c42187c4da8dbd1b9e18ec6e85207a51e177a6d4c7c50deb1edc37a4da180ce03cc0bf81a7026a35be97a86ae9ab31e3c367497d829a35ba320c5df245a18846ac934d130219041a3822f269e25c2320c621134e188c4be861f136a18ac30a870b0e221edc38986f50f920bdc2e7864109d613bc29289ac9ab3355c0a6814724f235526abcd6f02861bce93c8d588bbf48b43168d991b42177c6c786f31a0a08b46cd8d9305a636741a98d6b028e4d32379cda10de6355c03780512675177e6d086f31aae177c682806f00a249d22efcd990de6355c916862b0bbe17a4117822d1b3636446c9805d03b6083c2ac848f240d36863798d571b4205646cd4da1a45a1bcc6ab813f1b3235ac422806902761a4c3d7866726ba3414117822d1b22364c02e81db1b52083c9ad8559008236829aec15b1b354d5637887130f5a4bca9a6c61f0c42188c9aa53438da249de3ae867a8de748b408c934d027e366c379815d1ad634146d48069007a4d0c6ce9261031649dc34987af0cce36649adc0f500fe0f3c1e88da31b4215b48f8534385a64d0a379d35b1b364d3417086150c3e188431189fd144e2a0450982b306361bca9adcd8f269a366c170922d0c2a188431189fd144e284c1a286611b3a08a41698d92a6b3096c15653578f4a1c329a7c6150c3e188431189b512fa260418d8660a69b4d3c9a65355936a25f418d8980a69f046431585df0c4217a4248933ca69b18844b88d6b028a36a29a5c1e3053209629a1cd93045a366299fc9fd267b24e408e8a56a66b0f346d053318eba196a994c60d264f18a43d187b70f694c9637686c58f2a1b12989c5e9093537366e68d6f02a634026e6c14b029234226c4cd891b9a051c696460f8bea11a425784d90c1d198e3318744a5e7180c30652f1a5721b326a0cd411be11d3e3db874ea5c317a424e47a58f4e1e92962c685019548b631089ca8e7f1edc39f4b638bf60acc16446c98d9248b41544b138c3e18843118b1316c60c6c58e52618bd60b7a379c2f7068e498437952b785660b1a95ace4f0862395a93fc191251d49e604f8623241f04340bb51f381f64b823e0c7c30f8249a2345c68b0f6219a2109c213136d36c66cb85951b49084e05e82131bf208a41168ddf1a364bf46c1c0d101fe49e26c0d1f31a0913d60b484f51b55358e0348e1d1ac6063409e4213842635026aec433085e4bc2578c0f925d11f6606880d724fd194630f86230ca119862fd87d88ca30b841a04213842605ec328806f1aba49cc00f8cf1042619446ae817b24e600cc04f8af102ea4a7c31086610b2a360421d840a9b03371c0bf8d849abb05ec4228d4382ba4cf2678c15d24e92bc6328821302f618843118b4d152e2c4c114816915e23644029920910892bc6311862116260c5c30a92730062007c1048cf1160a1f6615993348ca3084c060817b050e01ac94f861f0c42188c3288b4d152e2c4c5b1822d268205a427a8d131a0a0744939823d0062007c0198105021a1b34106920f19fa1e7c2ac8d290ca634841ae804b00311946109817b02ea0a1c10a806b253e179c31086510cc2165442292730062007c10493410fb121169928d6b02fa35ba330cdb702fe35da328c21302ea4a7c33080d901ce194499392e68ca30a1c10a806b0bce18842ca8651045a1f66962855d0cab15c491a93128ca305ec3108d011a5206142058d05006649ca109c175050e01ac94f87d9027e2bc4422822d042605740ac8d011a2633f404c81d1020e04d434c878f0d9e36c411e93312685084e422822d045205d494f8d830426344c3288654842721141148d830fb22bc409f8175050e01ac94f815b0426375c6b98d5d0132074408392f31b61084e94f82130132025495b8d42842721141148d830fb204fc0ba828700d64a7c1098d771ac604d434c878f0d06032c218843526a5084e02987d90bbe18ac2f4815b092221141148d8315e204fc0ba828700d6188c0e88213041200b401881771b621e3c34c92771b1235542ac8d8108fe276a93bc1350216041c6ab4db180d61a0c35e80cb0b7e08726c1c0eb265a03dc97e8db0908b1f645788175050e085403585e70c424b1454b88450ae216f491a928326864ca407b815d0b2a371a69fc23d01964b043654b658f5e1b22578c175062e187c54d82290c3e18845b18623162e18541728b65161217d415982c70de21b9c38987c30eee1eb4379860d05ea172c302858f16be152c2b98b5a929f4cfc69f8d428fb316e432ec06f020219361f480908b732bc40ba8d410b721934328c431086a4c8a326c1751a822bc42dc80f700d60a2c3268d130132032c69d867f0d0a194432e86cb0e621e443ec865504be33e404e894e8cab01ac0ba828b0132032c34086550d7619fc32886cb03a208f42ca934b2645253e9a080990516016494e8d290b2a170c2ae85611a4a01cc07e843d07ba) (q (ReplayFast.packedGroup 6 0x4cbc3664d4581ea03b46a24dab9b56032a6ebc6210c46028412c80271bad35367188e17062e18b4311810301fa371c1a98b0b9a9a09f412f8b0a9baf18b431086230142095412c80e903ba36c26e1c25d0425370622d80e89b6303f41404dab8d024cbc04041d983b206549704d91a53a35420ecd27f03b10fd66be8d8507ea0ff2343c6870195363e6c684311b0935ee9a984311c3d35ce310927a9a8f10342034b1f80ce051c09b46f38c8219ae6d88dac87fb16541fe4261851e4dca0ecd38704c2076405e8e2283b309846ae938725e60984706828f0de636641788cf5250a05ec03386150c3e188431180cb0cfe1ec435186cb0e6219ac71492351c620fd471c8595180e2fec120823f07f218e426084c903b2075c2d991da87eb0a3c1788015002e05c41fa82408cd71bcc1308d99270e4bcc70682f102f6019c3358db91af2051c9b447018c760c9a335c3ab0bd20654251432580ce4c1a130c66b0de64e1c9799285017a481c58f8261270e4bcc05e92070cd61bcc942817b00ce18b430f86210c4635cc38080cb064a1a046c78db706a61e7c1788bcf179a1c942ca8d7a8e0310c46a34325832a19ac9c380bd25e6481c1308d730de64a140bd806701961a0c3c78701064a18ec6d593751c390c96379938725e64a1405e920702f6019c06586830f1e1c0413083249ae71bcc9c392f3250a05ec0338dd1269e065473f927d1a73032c34184fb8f1e1c041904261a70e4bcc05e92070cd61bcc942817b01ca035c03386211a7209846d68dd1269e06546c68e7f021649f4065867f0d021ec43cf86a30e4a05c42638e79246a102c738835906c60ecc1e68e6684c3019c37993870cd602f497992071a724a140bd80e501ae188413084fb0b2a351c06586810f3e1c946bd8d731b4a48d42058da306b20d8c99a83b29af7351c07280d700ce188431d85b71af606546e392350816370c1ac8363076a0f346e04d7b81ca035c03386211cee48d42058e6f06b20d8c9b74d478c424d8421b8d469ae70bc4379938725e64a140bd806712fb032c341878f0e020c9a27dd28502f618842f48db71b2e35ec0ca80cb1c3a1a0c3c7875b09f625f2130d28502f6177c1308db71af633be9a28d7684c305ec06880d70c420bc48fd86390c76098467786cb0f6219fc06593611a8f10d40ca8d4699df1884311823f05462ada130c6210c462fec30a843109821324065867f0f621b2c3988241047e005c0ec81d704b6097c13083f923b6103405c8cee9a734bcc9428b1fa706367472a8d7d021605ec9c892968cd70674379938725e64a140bd80e301ba019c31680bd06a6481c335825b04f209f40ed929d044e15b458980cb25d61a041a2879f1b3a35f434b814724592c4e9858e71085a39e2335c6f3270e4bcc942817b00ce19ac0a381531afa386c5898b1f04ba34e258fc25f162519ae9c392f30cd635ca589c61f0c460d145858b1325d62c7c2de8dac8cd7019c01f822f00fa19ac3cf86e105564dc412e8e109ae74e1c97986f302f6019c9ca8d731bc236446eb82f126d14e569c380e301ba4e5290bc67d019534e69c381471a72485c6b94b0b868a0bc4585539583b6089c2b9820aa40f481c1448e10a7274a146cb81d125254e46310842f0866393c91a8e4ca71f4e3c14a82971bf54e3e70582931cad4e3694e8d529a8f351c73b536fa6de398a9c5c25b05554e06333938089f718ec26384faa71316545fd5387a70e4b82949d29304314e1e0cd9260a6c31884218843526c14e162ca8e10a70706540cd8dbca7030f1c1e480808f331edc3cc85dca6ff085c35f875d0d3604f29bec31705bd49de93b86bea6f708b471b4dab9b5606546c7537980ce08ac01f807ca6eb0bc4190536ba65e1b829b4c10b012e49d29b3c06700fe4b5696a8666a6cb0f4472952b98846119293ac16b25721a926e7c14701e608b414392a89abb383c71c46f381c6035c310862303324d9c3798d5d1c111bce0cc92f31b9e49d49b186f2a4eb18842f48099013625f694c8e168de74bcc0c8819702f6019c3798e111b6e03cc93a897d019549d6979937292fb4dac0c892f324ea36da379d36b03224d944be81470de54d969b2936b032e05ec06b80670c4605dc08281350d321e3c341920701954d960c8927f80ea4d92903c28f050a388a6e7d2f326d606440cc819702f6019c72a8dcf1c3a03cc04c828f240e032c93ac6810f3e1a5c93a52078332039406b86210c46481c9b48e76a40f10c473f4d5d9aba481c6f64d5da6ce35740cb8dfb24fe059c320817b00ce026414780cb0d021e7c392937526ef380c2ca8e0aa6eb4d9c6ae80e501ae019c3109235081637fc1ac836307660f346fe4d5d8c4235729b9c2971c3d4dc61a282aea6df0f341da536d8c76171a9b5d3671aea4bcc6bb81670c82039406b86210c4636342ca8d8526d3102c0198176a6cf065c2f5821505bd4d96079932d1b714aa603393010eba1afc10b8013000a4aa2980c0670cde1a6c9805363886e49f29b0cdc7246a370a9afc78f0e0149d60bd80d700ce188c0a392750269481e9038258a6bb4bd435252c18032032c960864ea6b71d743684ddb8c42188c6ed8e0d25870284961534f9b5a0bc470f47198f3e1c629a6c1dd04f91cae383872aa61f4c3c065534b80b209cc0ee8208a67719fc065527f81e6) (ReplayFast.packedGroup 6 0x39326bec61f0c460bc431d8bfe9af310f47384d77887a384a6b9c6210c4639bc70e8e7f246a0bc49c48e769a8335bc0d54d3b86be0ff2589c1870312395255ac00500f923f66f48e1c908b0a3494446518c4202849c288fc880f10ac30f81d90a1604dc3108b130146101c8f184511cb639b41e88a308b731ec439844f58146101a1f6c067019619f43d7866701020014949413789ea0fb409b80bd1af904de27a861f03b235cc285850d02ce01d43108db3026e0fcc8f48169246a21147238d891a8216e49b08e0f1b9e363a2dcc09700ce032c33e86810f5e1e7c33386ab0d2e16e414d8651045a34ec03e92ff1aed19461308d7902162c7a2dcc1d900ea187c31183410ca20d0c2dc81ab04c105a62f4849e826f05a409b86211c9a2ad491a92b49b6704dc6b14d7d89ea04dc6b9861f03b2142c28680751ca636148f48dcd02fa35f40858b1f0d261ebc9594ab5a71e04dc04b80671afa394c085818502964af20b4c4f5026e025c03381691ac602f421a8e231ca6361414583cf02fa054c003c0cb0cfa1a043d7879f0cce1c9403f8007076505a61d58d73026e13d404b80670bce187c3118d630ae210d46a883f30e4a1e7c34080cb02fa05a413091e91b6615841168ab49b0b187c8f48dbc9aa310d41d580671b0a0d641af8db91cd235441dc4db98c423636051840a9b0b10d403383b307760f3c2b08e069ae710fc27a43f385160a546f8413789ea04dc1f6c0f301ea098630f91e91b7104de09b84f50886187c0ec850b0c42028c2218457080d04de13082f1030e025c03381371b0a39d4085814b24e904de27a8261026e187c0ec842b0a160bc4310862307da0fcc22b8be895eb0d145e6413784c20a3c0c3809700ce032c33f86810f621e7c35186cb0d2e35cc57a8d85021604dc0a58e749ae709841478097030e019c06586810f3e1a5c0338d8d021604dc0a58e7c9aa30f3c73a4af585e20a3c0c380970b2a4baa130c18709ea025c310862315ea0fac05192350886101c205840d006a0d8c1308d51136a095c12d8dfd1ae637fc7148e5b045a01046a592fb1ba937f63109235086a399c9c6897d008249e40544d5187d64d4c21a8e1e84c3110c051862108160d8c1ac9235062e019c13089b5271e032c33e86810f5e1e7c333872512fa35447048dfe9aa3019c1d983bb079a15846fe42618886028c310840b06b20fac03393531cae1c943cf868104c2032a57ac18709ea187c57a8d51086a10c46bd80a1136a363c8f493371b8e373c7184d5195ea0a5c0c3809700ce032c340879f0d2e35449798d77021604dc0a58e1a9caf019c1d983cf1c35354657a8d51030e0a5c04b806701961a043cf86971cae35d60338d75021604dc0a58e069caf028414b806701961a043cf86970cfa1ebc36e86210c4638d41168e572716095a72bc6810f3e1aec0338e569c6b019c71a8d79029604ea704c0a10d021e7c35d867d0f5e1b7414b80670c42188c714822d1cbe375614b82aa9b23028433e87af0cce019c310862304b207746ea803f045e02041e78e069aa30a5c04b818719dd2bd618b85eb1c3e22b605089b505bd13d631088ad09ea48d47378e091b22354472a92d91cfe2bd41488435012e019c0e8856126f64a4a6a8cd91012e061c6a84d9181da36426a8ce7f0522188491a8e6f086a028c03380cb0cfa1ebc3398e37253a10ec6a38d509c1322b473f862109ea48d473784350146025c70e89b51c120a542b0927d1bd239540c38e62a4fb22b493e4e63814626d47048e630c4248d4737937b0649398e31092351cde0f348f18e6289eb22b427a927d81ea38da27ac8ad1cfe39dc218927d1caa37a470e859509ea2bd605e8e0889eb22b473f8de91c3a025c0b3861f0c42188c71b822d15ea34ec27a8ab69bd30764033861f0c42188c05089b505364a7c70482590682096c14a81c703ba0d0c6f4822b042e1adc3d786dd055238da93ec8ad1cfe10c404b8067030e0a5c065867f0f621a8c365927d25e638742ca82f125d70904009816aa4fb22b473f8431012e061c0338297019619fc3d886cb1c1249f470e859505e20744120527d915a382473f8431012e061c0338e37045a028414b927b81961a043cf86bb0c42188c937d2831cbf096c12b8e57838e085a6a3c25f1a8e22c26f2cd411bf122b64568621246a4c4a6b1c1751cad353634b8d631aed25f60338e0b1ce238e4733822d00820f3404048b1807602a2456c4c726c6062404b8e79115a22c470b897d1c9e0a7493f927c92fb131c4588e17115a0a0c73c93630312025c03382f10c7638c407a897c91634d8c04b8189115a0a0c03384c71c6203d4065867d0f5e199c06c89b51c0608b473c829b1c9e18ec342855d1cd247c472f804101020f4473a468581961a143ae87910b8d22b62638e7926c6062404b81d900ce379470b829124de22b4727927f01961a043cf86bb017a49ea456ce170c3e188c178863b116222b46a680e8a4df10f49894de5898e39e49b18189012e49fc9378de4a4ff03d4718527d9c0638c41168d3aa4f70a4493d8e029bcb019c3108623014226d412c8e03004e00d40e381dd052a3794065822b007e19f494987af0aba4e04734527b80ce4a241168e30a4df036c2638e7926c6062404b80670c42188c4da82591c06071c0ee82951bca032c115926ea3f7)))) (q (q (ReplayFast.packedGroup 6 0x83a0b4c62d06a64bcc7068e1f1b6e0d1467986150c3e188431181688cab18ac3108623009e01542148a0b14260fbc50345bda5e603142de8d168ca30f0424f40cb81961a0c3c7875b09ed190602a91e4899301bc029808c8983132426091da8bbf03fc03780a10c42188c0ae83f50bbe022231cc0c51a2636046be8d2e8bbf00840278d5504ad05a650f8a03145605a451345bd818a18843118d331a2634242ca82f115e9164e2bd808c8817385c718862d0c462c2a203c04f24110ff634180ca87eb014c904426184b64ba211dc3e10119076621f80e882e34c3c054416985de132426086390b2616348ed40c98cd6177a062c0c5017a05a2062c26102e2028c1fa80bf018a05a406481d90c3e18843118d931b320ff46cb829b068209641a180350476102a1fec0c91b32364c116862102e248d41f581690c82179c0ba8571263e4b2c54a929d258d05c6130817087f71e3c347417187ea02fc062816901920764033861f0c42188c6c98d99045a05c4050929f0536096412d8341038e4a1a1fac1d9251e05a41fd83fd04c20fd4310923502d2032403385e71b26368c6cc822d050e05d42b884350ac24e4c42e935087eb0764947816907ea0ff616980c91b350fd61fa83fb84c203d40648d9887eb09840b48317019236646d28d9307ea10c46b143f5845a03246d2809b02d24d440b84169819205a41308d9c82d318841fa923502d10fd61fa938f04c203246d681711b3236946c9809b08620fec0c58d6a87f708b407a80a100ce49ea1fad2f304c205c21f9c345034d0abe1f78ac684c30764947417181921bca09bc7210ccd03260ec8621026e032407a81711a8a4a7493f8175198e38a421e8dcd1c1a16541578ae482e3032407a80f3026e05c41308d791c6d0abe03c83dd18a505c609b80c901ea03cc30f8d4504c2388c71c8e0d013a38dc4da863b1b1238a457380c9026e187c03c83dd18ad032609b81d902e210ac06482af02ea02f46ae8435266e37346bd822d07e90abe0b881370c5a187c3108623055e4d8c6ae83f305e22fec5ff85bd1cfe47a41a98dd1068a2f221f9c17126c6188495a8d631caa48d421a8406855f05c409b85eb26c635741578435115a35ea157c62d0c3e358c70f8e7f014226d48f48e0b06a637441168345157905c609b89a702e205d405e83f3055e36cc1fac06700ea179c30f86210c462ac45738ae50b6e08e42ca865515c50abe0b880bd07e605d44d38137012e059c0ec80670bce187c31082af1b9a37b41168ae715ca16dc571857107564d4c973931b01950abe0b880bd07e605d404b8067087e0abc065818911f90abe0ec861f02e2188c07383410686269c21e843f017a0fcc340879f1a9a08ec6668dfe8477019c1168d7682e3269c09b809700ce188458982af25e6481c065867f0f621a8c365873112fa19f40b88d631c9a48d472786510b2a0ff41fd8017081a08f412d825f1a9203f405c41719ae6481c58980970c460bc4450817100260424085823b04b6097c12e8d4b07ea2eda33ec97d1626025c03389a7055e4bcc90380cb0cfe1ec4398867d0f5e19cc09b86210e4a358c69d8e4f01464a7421d8d471a911c964be8b13012e019c4d382af25e6481c06586810f3e1c9433f87b10d961a8c09b861f0c42188c1788bfb17fe22840b880150026042411d825b04be09745db85b707752ede6b48d531bd601746a8497d855e4bcc58989a7240e4bcc04b8cee855f2c4c4d38137012e019c310938f019619fc34087b10f3e1a8c36587310d7625f41578bb71c9a37ec6b19235045a393c95d83fd0aba0d748f88e4a976f04dc11b8d73271e2c4c04b86210c460bc45fd8171002608ec12f8d4b26ee019c1169288855f25f4589809700ce4e3c065867d0f5e199c4d382af1c9a37ec708822d176e47c4725804126ca02025dbc0a10c42188c2ae8cf4855f2c4c04b8067271e032c340879f0d2e35d44be8b13012e019c9c780cb0cfa1ebc36e89a7026e187c116931d0aba2edc57386210c4616dc5fd831b055d2ede4d3822d012e019c065867d0f5e199c7388d8f23e2020473383d11cf925f6589809700ce4e3c06586810f3e1aec33f87b10d961a8c33e87af0cce269c1d58bb712fa0bc46fd8d63045a158495d497d8bce15c409b80970c3e18843118bfb17fe22840b88bf9002604242db823b1ad225f412d825f00be354c6a8c0fd016533d694981c704ae096c9414bb79626025c033938f01961a043cf8725134e2edc7058ded1aa233360738d90976f2c4c04b8067271e032c340879f0d76269c3108623045a2edc050926e976f0eac9a48e1e9627061c0be8d851625269e09b81d90c3e18843118cf51b7a38e405e8df1198e38a46dd843d1b9a38342ca8bfb199e2b94179822b1c420f74629807b134e0b945db8ccd26aa0b1a6e6c29b1bad331e05e8df11c7218b42f386210c460eac2b08571198e2fe4571822b1b9a08dc2ca82391c622d2c94e827c9b9b383414d8dda9b7b025c0338e23030e38e414b80cb0d021e7c34b8e23030e38d26ddc6211b7536ce1168de49b1f001404b806701961a043cf86bb045a085a6c4c3ab0bce15c430f8e231be238e471b863b0ac2332a6bcce231afa38e21f9d38f07e639226bbc0e701b61884311825904aa071c12d92d09ae710fc6bb8d791b1235f46b94d89887a) (ReplayFast.packedGroup 6 0x26411e416d812e05b21dbc06d076d0ed603683b4814b025405243f981360fe21d9c06d07650eee03683ba877301b41dc416f812e05ba10ec06b043908660358218843701ac10d413d80d204f209cc069027104ee034813a87ef026c1fb40a7812a029a055c09501550b2e2fd82ca859317ec16442cd8bf60b32242c5f9090912262fc8488890f17e424344838bf2120a163c5fb058d090604c82408c1b17d4306463d8c2e18f217ac61d05e9134630d84d0899b186c26647918c36474217dc61d05f50be630e82f885ef187417b46118bea1842240c5f9090118fe30b863e8c87185c321423f813208fa2a8c5f70aa115262fb85488a9717dc2a5478d8f4e1e6a3bcc7a70ef11cb63d3872c8ee31e9c3b847878f6e1e5a36ac7b70da9194e3cf86528d6b1e7c35a468d8f3e1a323b4c7af242d192e3d7864a8e271ebc3c647118e261c4237dc7130df51bc638986f08db71c4c36d46c78e261b1a34fc7130d3d1d9e3b487668eab1da43aa47458ed21d1239cc7690e711cbe3b4872e8f031e543c0477b8f2a1dea3b9c7950ee51c1e3e1878688731f0c21c45b58e0e16d23c7c7070f251d7e383875e8e971c1c3a5471f8e0e1c7a3aec75d0f211d6e3c7875a8e931e3c3a446b18f1e1ac239dc7b10e75193e3d8864e8e2f1ec438b46b38f621aca314c7bf0c511e763de86288f2f1ed4314478b8f7618a23c4c7b90c5117763ce85dc8f0f1e5c2ee45b58f1616d239dc7870b69196e3c485b488731cec21c40198cb6006232bc6570031194e32980188c9f193c00c464b8c960062690c2f1030e0a3c190484580d6211268ec10b1a3701a495849b582fa26d268bc0f9009e4b32689c5fb256d34460c98d429a1b02849214d0981424912682c05d246d340605092388807028c20140bb813a02ea05bc09d016d101605184048813028c20445a38c42168a113c071044d0966050825884a3028412842538142094a12ac0a104a933f605091d884af028412b43098c460c22322c61f0c89192630f86488923180424843c780e60f1a045c06f011502460378090816b027405a40b3813a02ca05cc09d0171156e2ff855a892f180424b44938c02124a247c601091d125630084948b4b18842d245a78c42169a2d0c6210b410236037808c861b188c18643078c460c1a67cc09f239105ce04f817282ef027c0bb4cf5818a4c8a679c10125f933c60628d3299df03146974ccd818a34b2663c0c51a512fe60628d24979f03146904bcb818a345a5dbc0c51a252c2e0628d1095eb03146864ac7818a342255ec0c51a012ad60628cfc9563031467c4a95818a3412349d15b086a1a4a364c6c904791ade11680f7050e01ac0a68e430cce1ebc35b92888d2f02647b98fef04be042434b49b5812e04240b549a78a7e00da36cc6ed0f2a1b624bec0f51c85253e07d809d016606ec45688fd862609e2456c0fb013a02d405981bd114309dc8e946d181320bc412086d10eba19ec341800301491b2e11e86cb0f621b7c15483430375217612f825d1ed11a0e04c818705e21a0c0b5426181f2098239bc7371f1a217489080532412466242ec287012e074412f823d0d961ec436f80f104520aaa39bc06f009e33c48cc4725868a1c94398c14922ed1c960c386f31ade069a37fc06b039208a49bf46bb83a2026403582890d1e3d6c12f823d0d9a1e7c35d928904521bfc029908a8d1f062c0e8809900d60a24178868e8d2f08fc368875d0d5205aa349c3df22a50fce03780f9009e1a8c1f9909d20b64b9402780f905121bcc34987af0dba1a5c86b80f7068a4d649744697a41245921f9c3f30d2e40ca381c04f01f201bc97246978316074402780f905121c0c84287250f3e1a5c8544725813203e4366826104791a5e035806f0d2e04d49578fc08e07013c37fc06f19e242a21f9c1d1013201ac144818705e2090436686cb0f3e1ec434b86bb0d5a1bf41f99289054e4dd21f9c04f01f201bc97281870de641a420383f3207d1bce0c3806b24591a8e35190928dc701a497846a3809e03e403792e520ae042c034818722620bc407c828925e21a8a35fc10b030a1a9e07a806b25aa390a351c099013a090411f81cb04b61b8c88146998d46061c07a806705e20264144922d0d261a6434b87af0f1e1e7c33386a70d9e1bfc11f82a326e91a9e033809926021d743688ab504811a8e0a591568d43015c095468f8216090497786cc8d0719f41204681a55219fe0a591768cfb3564353466b8eba1c0a32ac63306a119368bf822d1e3118e638387368b7b1ebc3504593812a03c413380450149102e00c93310d7d03262f480c881130224205819925c1102e9478088826b041c0a0813482d3031468d40c9a51e066424e4089a4c24bcc06485931c76164c93081691c46031468e80ff25e6384472780710c5a18ac0ae83f50112378413c804f00aa09746a4840b1c95164e0b4926100e217ac2c982d901fe0574326459382d2498497980c50c3e34cc8f48638881710a420889d882d349849798071018a18b431081691a3a393c7118e111ac61654080840b011a014c0278279129e2792205c0c507d234720b4c62d06a649849798071018a187c310862302d234a47188dc71c2e102c1a282f1009e03e45e78bcd1cf216dc2c98bca82d34984316835302d216f41788655020201c4900461583b6)) (q (ReplayFast.packedGroup 6 0x101e0849338847f002c0e88285080e08fc6cecd9d1ec11b267b086c91fa908fe0e88285047e36ce7468d9d84be366e11e86cd268e085a6ccc10b2671364674686c91d4d08fe37e8d8f07ea3e1c12f81d1050a08fa6c7c1d110ba35ba11fc23d0d9a4bd411f46c980860292203c00b02de101c3648edb1a2e056c87346c983a202640c980fb23e6096c36483430376055c0ac8f18880f002c0e884071db609846b74d2f83a20a1412e8d44880f002c2038d2e9b130d841ec83a69b0b016407d8277016534be07d8d7704b609746978eec9b03487c99c4d7783a235be1428d44880f09842034d53a42a153a68dc84525563472203c00b03a20a1411e86cd25ea101c11fd01120d2042468d400b847e43440058ef91aee002c77c80f71ade3dcc12f803b014a415c33b810b1aa535be0058ef901ee35ba6bec559074d35be82b915702fa35bc33386ab03521434288915901fa10fc6be807f0082453c1f192b89afb03f41e483d108ca108c8a74d7b8e9a132a6a9d2f50f4d34163d78d0502561554349c1110be5002e8a0800b1aa6415a005c28501ee1a4c7b9825f1a9a440c029800b1af3056c34bc1012599002e14280f71ee6097c6a6817d01323fbc34b81090086029433b86730cf21a342de8b650d62048c090816d047a06a423484d91a26002c37387690e9a13b4265469381f21a4c68b4d77828e415a6bac28501320aa436486e1000a4cbc03e4d738ab2108c1b083a49adf042c6b5d2d70f4d35a621180b69ac70d841d34d5d80ae34ea6acc1cb007e355611e91fb00f9354e0a491569a9b01140e58d4b814a4d0c11e4693827e03dc0be82850132415c034810b1a96440c26486932579352e142825d03961b8e371823c847f0a140b7823f1ee6097c0788d4b1df200ec8a08d4d027e415c0c2810b014a19dc6a8d2f5267135361a68193020606ea6a5c6fd1fde010c052867316ca08f40e5910307ea45026a4c1030379351e14281cb1a8b4be411e48a18c521c441a446d189ca07021b3c36706ca17ca11fc16f1c06380411f8ef90da208bc8819141069a016407d8193016602d445081c08da3450411f8ef901ea05bc0c98e031c021b447f7894f82b2253a368c6d120ad34a61a680fb032606ea690c4ff0c891b4601e8109030a050c341c07d0d03199c1f9d2d7267108fe203914082df08fc03583f30d02461485191611c5638bc7bf828f05e2061c04b81d104821b34367931726b64d1c96e935f0cf6087419386071a42437c077816f0d061b4499d84f3000609942df863d014e1f1426d87869a4346140e88d29200e0a3c17882410d9a4d1c10b86fd0c9a3c3c0ac822b2226341416f46fd81fe1a3e0ab805125991a061f9823f0d021a3c37e916a8e4b1e7437fc7670a251bf67bb90d7213a416c07887248d1f1a0411f828707e6074434793170dbe1bf485890851eb60d14077825f05591bf611f81d1050e0fcc34786cd0d9e4d7c97a86810dfa1bfc875906d1a3a05248d846ff81e2097c36846fd9ec23e341a28d208d1f08f437e825f1eb51a0611f868f213a0fcc3408f768d77040c2324681a2d6061c16e905b02161aec782822d01e20a1c0c3810b0d761a04782413d8d7a487c09e46bb850e0fd437f91088d1f08fc0e8828707e60b7434790b11eb640cc12f86bb047a3b34366822d0e6f4d1c422468f83a20a1c37e86cd25ea4d1c10b822d0d1e1cdc790468f845a08a40c3868f0d463afa347c3f50d1e413237ec241047a0bc412f8f8c87e708fc1f986fc9a4b051c68e46fda30a428c0c3916105e20a3c0e882410d9a4bd4351906087e70fcc11f86fd213a34947824d438f3e416a69dc0fd0165349607a822d050e3492699c0591159253e02b894e9a4b45ac0c3905b255204fc0a18ffb0d420afc16f46fd847e0fcc69286fd1e4243ac3cf906c8dfb07441438d33045a3b6c766834505e2348412093170df934ce0e88287108a1ae498b824105e23b34842879f206534960e882871a4a3c8411688450d724a6c98b866f047a096c8f9901512fa05448d84d2f80b202ca692c1d1050e34941168ecd1d7e0bc40c3810b04821b34696d2f5027934960e88287108a1ae494d9317048208f4178825b1d9a40cc8f980f503164c040a18fc087e708fc69283f3230a437c8519161051e0bc40e882410d9e4b744da90071a2e056c8bf4d2982121a0a1f9c23f07e641b48b590b11a5208a467991209a53211435e921f0e063472692c04f24120b7234cd303076908fe8499149226244dc178828f030e1a647b9825f047e1b3497a90570d47042c09e4699a29244c489b86a31df2424c34c905689f713ec36746a3a2921a8c89b4cf7886e4db2364c2850d911b4614786d082e302540b84b1f80d64c72458c0ef26211f0e039921a8f7f01b496947bd82fe4b8a3ddc36924391a0e14786828f73026490747b785124dc23dac07324e11ec630b91ce8f5f0174919413582fe04d211dc07304751e9e0bf8b1e8f3f05fc6e7479b812a22c23cbc28d2631198630e86608f2b03146c047938c2e33da040c067010101f6033807c8107019c041407f80ce01fa042c0670109167630c859c8b3718642cd45998c3216622cbc6190b2d134e30d84d2899f186c26744cb8c36132a2a6c5f70a99153e2fb854e82d7025c0b5421780d6085a054c095015102b604a80ac847b) (q (ReplayFast.packedGroup 6 0xa1c36582290f2e00e41308ebf0dc704049014261850e07441148797000605f41308d2904be1b8a4a7c4e709211e5e3558d8e8d97074468d87971d7e1b2c0ad89208d971b2c0218f528f2f346c0e882870d563d4a130c10b1d1a097c130823c8d9703dc3658f488d5703dc33fc25f1a950ec6005808302de0ec484e8f5b210a074412f80f11a223b341168d6e8763002c041816f07ea3ddc86b8d111e0a0ec433f905a87633444782822d01e2416c01d807d0cce055e96b8d1c8017424c0059130810705bc6978cc702ae44dc85191611e1e01ac0e8808321be0ec411591130f2e1aac830479780b201048c584230ab20f8c1d28035041d1aae085885d01e605f49b3809702fa042c42e868122261e5c8c941218d121aac09081a7058e1ba438583468f2f0f441e7918b231e01646b943b190ba03cc0be8097076201f433392cf10891a0e0858682876303f414681d100d600e4020918b084602dc12d823d0f2e1b3498b855d265e4cec8f880850762463a42ec14720c1101e908820e8107428c716819301f60d344a79061200e050c01e80830456101c889468187ba0f8c8c7918b06b64ce490f865681070614085885d0d02020a42ecd2d00b62172696c0fb016a108c42ed19307a2462a353c43d08c9055e6978cc702de055c8988e15213a3c1407a86a71ff6015c82d81850216253c86b80fd047e34b442e91089a5b051c3409378929f064c4a746a7a13a042482d818502861a9a0abcd2f1a5a03f40ab8229045a3bb402c823f00b2349c663885d81661c0e13b8634847f03f421280b482af03f46968d2f02ae08fc7668d331f82193602b885c847f03f40ab8d2d0c9a1c0c02b823e8e0735dc3818059047f03f46a2415782ae08fa6b5cd6b0ccd08461088d91806a0e926bbc14d02a6409a0abc13f1a5a34bc0ab8ecd210a35640ac908b1b3601646e64d3383a20a140a6897d1ab2199c8458b6500b236ca11fc16f02ae08fc84246fd87ca1bf48b84d2f809e03e49014d2d8016424a4a6c769256521766e686c981ee35da35fc0f71add193607e800b07ea19340be86bf0d9204fc75f810b00ae37340e882850dc51b2600583f50c9a1afc07b8d27198e34bc6998eec8d7f015c0ad92cc8c9b193409f86c901f21afa364c64d027e03dc0e882850d923a9c0848d2f1dda01646d9826182fa1b3497a82608d9304fc0e88285009e1b246d946fd809611fc09183f387e61a22364c0f702fa1b3497a86c9021234bc99c8cf320991b266cc8fac8d7f346c75f464d8c9a345c753814f1e5919362d2894c87eb002c0e8828502de055c114822d0d7e0fd46e38dc51ec23b6c86390e704be03c4029823d26b619ec364815b1a090fd6116822903a20a1442e86fd0c9a0fd411e8ebf0d9a06140858d2c90bb0a1442e8f872022097c07880431a95217614283f5047a4d6c33d885d01e2363e7468d2999e63da242ecd111b210fd612f885d07ea3a3235fc22d04521afc6db8eda8d7f1afc6944d85827e06ea694c2290c9a33cc88e46bf869a08b41148d2902ba3bb407d8193198e349c203cd851b79055e00581d102ae03d420386bf0d963d8235fc1030d7d1b2e12f8d6e8d7f101c0ab80f500160744142816f0d7e1b2c09f81591f0e355612f803b1aa91b2e0c981d10d96363c7a9814b1f2d363e0e881930d96346c7a946bf880e055c0058d8f027e366c12f8f490d7e3d4a6cdc1d1050a1e5c11e855d0d9a4cbc6ce4d8f82de064c2038157001607443658f49108a4a6c337897d02863d4a365c0f5050a026412f86ca880f055c07a800b080e363c6cd8fd51aee096c6ae4d4581ea074414280b304b635126cdc15121f1363e203815700163564863805901ea0a1481f81850216363c12d80fd207e02dc0858185084643c402086829b1f0744371467d82d619f41204d3380b2357405a813304ee22b62738634880f055c005816f115a101c09f819301ea03147208d2f1a6644726bad211042135a61b083c6915b064c07a88ad1b1e36146b48d9b23e6096c6ba834301f603147208dbc9b3722b46b48d8f00b203ec0e88285202236ec4be4d699b1e016407d81d1050a05646e786b925364c5c337823d1b36096c6b44dcf81f6074414293150aba36746ddc66716ca36ce6e6823c9b3b03d44be80851b36409c1e791f12041363e6ac911d1ab205647f086bf209922b60c98d29115a363a6cdc0f512fa01f4020901a915b01640628e411159363e694911d1ab303d4142825d1ab108fe0c9823e8e070744142870304ba3f844be8667259e085a381c0f503a20a146ac823d1fc21b34997897c82af002c0e8828502ae1c0c6ce8d8f01e23a347c381d1050a0fd442e8d9a9b1f07441428db3027e03fc6c7805325991c0e0ab8dbb0e063b6a6ddc15702de1c0c78c840781f6064c09f823f869a06ea0abc16f047e03c40ab8f611d1a03c46888f8682af08fc05f800b02ae3b6c2038db799e6431a203c1d1050a097411e86cd21ce4bd468b815b1faa101c81f415781d6002c0ab8db700b236ec6e6c25b016536ee0b7800b02ae02fc0e88285047a1b3497a8dbb1e3136f68fb81c09b77349c6638193129e3a9c08482609b6f07441428eed04ba366a130d3391d7d055e0b7819301d6013c130922302ae02d422881bc84c3098400581d1050a08f436692f5017e345c0ae901120d2) (ReplayFast.packedGroup 6 0x1a12863c75d258942c69098d12a0e71e8c3748d1291b3028c05085ad0b622362836c4a920d311a424150618906416e16490578de21d1a826c03b00f940fe3c587730a9140b63c08598a04314c42f95011803a00b41074dcf9b9e166246ec09d014209f246cc8dd024223627f0c0a3014216927b0c61d1ec13e5e27f85249eff0b243788f7e9f231e343e34f8d86260d5a6f6c4691bda1e227c3ce1d09013dfe3d6860c9eef0a640f18226816f016c05b4ac595ae2b3c1be8ac49ee711ac247849d093e11148f74f69888a1f0a7b0c5ad04723d4e3d9933305e93c860f481eb0be53c3e0ed82269e0b01ac0e4864a9df310c41af856107753bb604d842f0ed13b6e0a5813a9d7f181c31f4e8d832a03a2179c61d05e61e6273fc05301151f063e087a09cfb47543064e798a56153a73bce5501d2027c9154d4d9a9a0eca73acffd0b2a40b2738cf4b02963cca737c14302a2418a736c073094139a6143828b1fe5399e26383f69cc7097c05293431b41397e2ca83f89cb70614085816a9caf1d9c3ce4e5581420a6c0744e538b4648d2345c3d108fe1a2c03f4e4f820e042c79a468b8d16048a726c35d0c9e19a2725c069257939260308e478ab2083a352c107030a3544352816a9c87018401b4e41850a072c12e823c9c77039c06a822700420232710c4411c4138e60bf92f702751d9626e87650a2538de924870c9c6b0ca415d83069c63472c31e4e2f836e0d5a716c5290a9538ae29492a09c53138c31a4e2389c6123a099c10d02f104b6099801f025938861b483c69c3f1dc43bf43a9859617642a743a18742008c1d44e1d8e8a1e7270dc4ef09ae14526cdc5a91b35385e39f876f0a92175c2404e1386360be2708c3990929383e23584929c1b1e2c3c0859a9c1711ac2484e098732156a703c6f724922d8a701c24b0615380629985a09bff0c5c1844dfd8ec6144a6fdc4ef099d37c604b809b1b3211a43a88ded8e82120a6f5c6030c1537a614d83409bcb1e8c30547658ec61d9439f87a5090617343054ddb9bb60b226f0c5370a6a00da6edc5cf0c15375e0ce851a9bab0c4431a4d9989b236626e8d3570691373e3c0878a9b9b0c5c1a44dc78496168a6e2c24b060d36f615982fa9b37026c04c8d9a9b774c9c3054db78ea21e943054db3887e367623180e89b3714ac2cd4d9988d213426c7c06b0e524c1494d9309001e08626bcc09b08621da26bbc09d01f603a26b9c01f041135be02d80b49ad7017410745bd820616f209bc3b5026e02026acc19502060762339c04300d203bc052813525ae19ca190c289068a0c826aac5390b4134e614483451a71353609b807e9a9735148c883d1231135161e683cf2319350e6a18edb01da3d826a1c0f301de3a32699c4e502e6007c05a4d2d809e02d2694c02502e505be052816f0351346e02a91ea9a23062c99c4d0581ea08b414681d11aa9269e0c8817890bb05fc083933909761d2c34e479784ba351a398c541134d1bf62a185f28d9f038c0dd436b86da0dac2f946cb887a0f1a35bc3e901211ab6235848e8d571e343a884ca8d2f11a4265468d8a42070a341c4ff0c911a0693c80a68cff135c3c4467d8d9a4bd4379467b8a52153a33bc2912611193607384648b7b14840e043f5857648aa196c32d01d10ec629c85a684cb11ac936403986b60eca005c039001645fa0d3c1a9014e05be33a86ac801700e40059164824314cc2d340ab8d1a19da005c039215202ac09f800b03a20a1c090825f00720fd435583b1008e3c64320919a815700e4854800b03a20a1c090825f047a4d6c33d86cf0d6203c404c806b00720fd40be86ab03524b141d880ab008e1434215840d23363c6408083e508c9048601c90a900723e1c1fa800b007234bc78c812101fa08b432641218d6e4042041d1c1086e46fa01cc16f062e020c01c9137214645847158e2f1efe0a340e8867f21be05f4077868122260484787885d00760ec412d826520c2042c10585592316464c1e8807f0cce069c2de816c834f03bc334866d0cea1ac405381a709b64782090cf7f226e0a3486f80ef0d02444c090815b00a61a5a090cf7f226e0a3485190df01de1a0480380430242053c8c94121a26e0a340be81d1021219f4179831702424b5c99c90608d03098c6a6467fa2c2428c7bf8d111e1e03b401d867f200e41840c286810d06052c8c9468182b238b4718822b22260174682467f8cfe05448c9467f851a07441d8825b021200ec076834d012e01ac7168e3120c206146a8867d0cee4c2417580a70856040c340840d08ca0c548fb43b1807603b46a540398106002c14383b101ee00e484e8f5b03a2097c11e86cd265e40cc33f8ecd045a00ec0a3807c8cff0a1c84e8f5b03a209847e080511af1098607b80430cfd00e601c82611a851b2615982f484c30a1c0e8826100761aaa130c22d01ee3d4c08581471ab23da413080411f221564105825b0d9109860a38d6b00f900e601c82610e62416a130c03920b600e47828261045233cc88443e79a26495c17a426180723ddc782892102b63fec8bb826122120f9c08084c887cf042c0be86fc84c307bc133827b136d00e6130813f0d9600e43cb8ebf1ea6011c04783e720e51e5e36581491e5a052401c813f1f2e011c04783e7236d1b2e0e882870d563d4c14381d10d5605247cb426183a2))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c6b245c381c2033c232840d00e2006c01385c31fd6407c801843501ea08b443f8d052036106420d8635239e3d141888095240a39a413382091fb934160388feb0ac20a5421a8fa901c2033c232840d01be03740328025004e026c1af816b0b1216547fb825304b64a0c0c281731f7921fe0388feb203e158414a8435081a037c013887f20360d7c0b585890b2a09647fb487f80e23fac801822d01ea407c14a840d01be009c20c841b0c6a3d1404a8fa104a23fdc12f931524ee1e6a2e1c40d082e108c21086351a8621fc8138d4301be009c04d842d1f4209442e1927f027e40247a58e751a0a3ff27d0c0dd019e0194012825b062605e40e08e691f9a3cfc8058fb900760a544584e6980ca03d4116828725060aac36f86750f36391679b817f1e6521fe06e80cf00e201940128fe71f423fbc79d80f51cd210b401d887f04b60c4c0b88179038206140bf907e90ff01c47f98fef01be009c12885a51fca097c2ca887e9a870374067807100ca0c4418781c10b863f247f38fa11fde3cec079817f1cd2026c216803b02e222c412f8fb506023f922e1c0650b863ec48058fd920523d3c07a822d050e051c0bf809b085a00ec96d45c380de019421a8e451a863f547d690071e92051c0bf822d012a00ec2e14e458ac20a5421a80df00ca009c04d835f02d616242ca82531f463cf47fa8fcb007603b4116814702fe170e03e932f0b85363e6c783c9258a038406f80dd019e01cc038802725c639148d4914323420f34232919d081a46ac20b84210c6a10d414a8561234a0d7c2de816b061e16242ca825922cd4b8e3b591818962129494388ee9b1f363c2599180a0cb41940a390e2a30341ac0a390e89b1f0f243b580e1019e01cc038806f02ca1fa425891a120d6450c87483cd02fe1194079919d082e46ac8c091a5086a1584116835f1b1e0eea6bec029003635f2928d10d24a11d96430876510a14b86012801b0261490e2ac9242a5b317fc31a52d5828e3eba7e9c073207a050c7e94e1188d6139c70852d38c0618f2968c2931c71197e32f83baa59b0c6c93452cb86be0fda95fc185257d34a606e8d28a58b038406e806f0c3e142c67752bd8f464aee37482c6a57307ec6895121a2421842055c0a70156048a95bc4dd0a29005e00b8005026d45262d891489f4b04bc0de806f1f494ad6333872107654ace9599105045e44e2959c22b256308b488a52af823a1222949c07300e201bc77b928fa20208bc89a476ba3fe0b943b5528980e6127a718c22904563c4245fd0df058d1f96039806f1e621584794476b8ed61f94943928e909b038406e850a8fcb1f5c3f2807100de3bec00d80270afe3c4410782291ddd1f963eb87e5045608b400d80270afe083c88a47e58afe1f923b5c57f0c26037406781c300de006c013820f251222fc949876b1dba38c41148f108ed701c41158857109a211c718851920821d8c3b581430dd21c44164834905624df2949c06f209e3bbc0a390c8917f4a1c2c288bea513006c01292a125264a22950c07100de3bec82c814721a54a4e943812e8fcb1f6c3eb80710036009c10787e503f64412947c7e30fbe12942c287dca51301c403792891d6a05447d0528980e201bc0a581451d314a1e03988c588d6127a45fc8bf095a12a446248bf91c612cc45f4fcf9e36052475c4fa59f4a3f3c74f806f02823ae27e7cfa500de3b627d2cfcf028e05347d24fcf9f9e050c81d413d827a087293fc0dd019e06f2718c857034621323b0ce310ec149f61a3927b8e221f2293ac30f06a547568ea87d0a4e3415c5b1526f80e249b619d926185760b7a928c07100de3bcc899822f21f949160a387d0a21b08b4115910ca487006c013820e86430604190523986d6479a91bd2a70275363e1438d8e8f7f1efc10c523384b2094c15d922d86220c22911c35b07960eca90ec1c924370a5410c4e63809e03e404546a9804600a40178035238a124a33cc56d1e1d170e14580f1261105ae1fc85c30eba1cd2052c2f104be02940b580030026398a052c6a925ba4d6c33c87b9000a0292380c18f052e1c02731c2851cc51a8e0c286a2a42f01a40c692c4a42703ec059520f88e20dc42f95209804204aa903c28d0439480607c808c854b01b42b0809b0b2a074415282190d83480436042a5854a08f436992018f1e170a152c2a5218f431c2e151fb873e01742ad51eb834637466e88610a3cb14e42e785cd1aaa168c1f582370996494417a51db8f161e042cb4e35861e38d28ecc9f9126a047452951d58fe2047440951d18f461dbc2a451cf8c460c3c31a51c988d617ca8c5c5af231546de028808e87530dfc1d484850bae176c2a790df05910ea63a187470ee61bc41d4519f86fe466e2958548a0c317342e79060a31f0cd4324518b86fa15228c4c1931ca91ce61bf8e16882b105439c8774a30b14cc8b8c2450b4545ae26b84ef0995459602d80ba8763028c05083b0a2c3467c78e83cd234542c62fd90b0a2b73bcc89e83cd227d45663bb86c70461454e89791410b2a451a8a7c3170c8d45260fc8550a26f395c28a51318f46183246cc5b311b144863d186e916c521ee05180a110f5447616488838de21eb4305487b8b5e16ac43d8121110543c604e801d014200b4107827ea1d7152c86fc7730dd9435e18988dca1a3138c70546858862) (ReplayFast.packedGroup 6 0xa400d8eaa826b04d407a80ed014e0f348bd8f1f1ef504d60ea8135014e0f34038820d227a25f48bd420d83aa00f409a807d2486494209ac13500de08340ea41358cce4b5c0ea80a7079e0194874813520d5348e0bf86a5820e4ce2120c18d2671029e0ea80a70d4a01bc106c11902c63b2c93f40a78482075408c83c901c2033c014801b1d2e08347378eab00e63c7c7be80ed00e244d420680a70cd24de49219110814f03b401e8675014d083674b86a503aa090478f820d0792046407080cf0052006c6918eab88ca43441d14d239d56490c6914eab882e1034083814301ea00f403980dd00fa199c33492d70cea490c75582871a22029c7c58eed069a16f2776c07300ca3e547c9818d1dd9083607a803d00e60f24038801b004e415483b822d02a201f4334866f0cea1b9478f8f511e4a1034054825b04ce08348254f2580e601c482a82870052006c1d285590556099c8254f1f819e006c21180b49d2f1a941208e9703a93b2e2908e6c9d7b06dc8ea4e9780e63eac74b834d069e01cc0378bf901ba033c03891f7037a04fc6a580f51d7a0f44838914d1b8646b275ec0f500e601c483b9155235e370e11682871b853a5e039806f17f201c46a58fab1d7a41dc8aa8143020e25f433392d71a2246bc90291f70a420bfc8de8e97216d3af6039807102a20f44838914d020e25f433392d7240a01cc8388d11235a01bc5fc91f70a420bfc8da90b51d2f062499c47cd83163412368c0dd019e1b42352c0730d4a43740ea86a5048201cc81e810702323f4c03890cf12fa199c33492a50cea03d401e83c900ca048c23a8e9721de0dec1bb80a7064e3d7c86a934b218a3c1404d87cd083643d274bc0730052006c1d1840d0846029c7af4e8b863635e2694c4250c69348e74b8073252623be11591108d4b09040ea814d07e7046403785c2848301bc03981d504823c5a193c09903a2193a173c04301de029a120c07300de3ca403780731d7a0f2406e80cf0052006c0a283f308ea129423f84ab1e4a0e8c477824109ca07040de82e7120d090603780731a462fe431a806f00e63af408380711dee0374012834f1fce4ce434a869b262e19ac94d86a51d9605e417f82eb06023c7c7818293064e0744120821d0b6e3caa352c06f00e63af408393390d2a19d4014801b0746103435284231d151a9602186a5015a0bac12d831487e701bc0398ebd028a04641f98e8b019e006c05a8e75102523be03780731d7a051408c85c287e701bc0398ebd020e34a4765818507e63faa471c8e3096223ba7f5c04302450bfe06e802505fd3f9e03780731d7a0374012818b030a3c7c76582ff85fe05e26a1c0290036138c6a140ab808603bc0554fe58bda12527ecc4e7092d3f5613380a89f9b13dc3af869c9f973a642b08eac841b15641064fc98392085a331c6630c213ec637882cc9e2b0f3c1e58f1483ab07547d6c4eb1cd9000e07a822d050e1da47258667000601f27d5ce6b07a239627d1c5b103fa0b347d0d0df0aa1220e4418e609ee30a3498a4eab9d2e03d4039807122023dc401f82670f3649e403e4e97845a4a4a6e1c18b255135e63e08d8a9a8713941d14ab5a50e1f7a480c3cb1e1922c62358e22911701bc5e548838052006c30085ff074d21fe6e18bb690af1364834482d91062d8a3e7c3cd00e245443e78d4483ab075494392e08ecb139c35643f78b9e0b220eac07303aa40941fb806f00e63a947d59023029614842e1c15f0fa10fde1fb81d500de01cc75280711fda1f3c80241d583aa0f3c1e683c90eca21fc0378ab50b851f3e11688568ecb07541e7902b00de14847d78fd702be49120eac06f1d561f3c3b58ea9079607543b28ea28f9f0fdc0378eab0f9e20b4037852102bd20b603780711d3201cc756856112021f9639785708f9f01bc3e783cb1d4607543b287e3096e241a3b2c06f07920194014801b21a214848f18d7d07463a547538e97081a108c694809b085a3a043b28e928f9f01bc75441d580de01c474c82951d59074e0ea81d30e0d14663939305243e4c24006933887ef14343b591810a320fdc0378eef00e23bec00d8027041e1f942b9882c8f7b14ac2d4854a8ecb0114458472f8bda127a28cc3f70ed6146439784b1094a23ba397c07100de3bec78882290ec914661e480e1019e11943b584e70d5a0dd441c84b10c220f5439787aa87ef0f246a183cd079e1f3c30887a30f561ba43b385190a26137c26b83f703de0b3444543f781c2033c03892b308ca1ef41fb82cd0fe10fde079819d00e2019401f83f722a2457c82c92a1082e0a2c0bf807d22ae35e433343f78f3e41d483e8417086a158483c921d06be0fdc2dc86b89b1f14a42a447bd80e244e48c6919720c6445420b8435052a464c04d87bc9a0b0a4c95447cf9a860f3c1e68d051b1e1dac03880271f4624543e791bb1f423ea62ac8d6a9f4701c401385731ad63e8695988608f9f10d43b587cf079e01c42b0913905163e843f4927f25413e86038913901ea4164032813f02b238e48694d438ed646043b5807300e245548c8822d10c201cc03891552322350c83b4e698dd20b32682c3c90ed603840678d0508ca39a425884a511de39d62738e0a9cd301c40398fed200a08b47d588611a8718443d587670f3e1462682c3c9258a0f341e785c310ff00a400d86010bfe)) (q (ReplayFast.packedGroup 6 0x4aa86ac5f50bee2f02459c065116522462fa85fb112137f63a78dfca19f040404650c58066008c09750b782320b22307c6030c1d42d623880368c1f0474307507f86e2363283ec6190a5a18143cc9130a0eb495c36450718636362c92586c8a0db2d8c9338d8aa0d311246c64f8b9f161f1a82bc4a70956317282ad2590c7d3bfe30587a30dd21cfc77f504ba57a18427afc6171ebd40f63d1861087ef1e1c3c487a324920fdc306502ba41e363270ece1d090d40a619c82d8a04f047449e4e0d8a5a3832812ce690f453f9e234916b0c063f9a811c0370586407e23985f29f5716a42958fab1b49406e2348d99249e1202805c3171af1401e08e8928a00b17b408b500388e6045a7fbc061041d3fce0fd8a749fdf13bc6bc4fed8046083a7f3d24d0c193f562fe86349fa701741404fada47e18426decdbd24ae344a7d5ce1f0b351f063e0860a8b3b14b42db859c9f2b07742ad4f9381be00da7c5c7a51b153df62fa85f917593dee0c880e89ebf1e1c7a8c7a31b1538e60348e389e5704744994f2587ba1282706c6191c193c7e18d86609e3712942538a3a9e3312942538c66900f01944034f1589123c4e82b82cc9ddb17dc7764f0583c60a6412c4eed8c3216a47764e579cae1bda77fc4830bb60b22776c52b1c193b2e30b86031b753af6993861096e3187430c8b709cf312942538b909caf1e946f54973894e12a44b9416b886205aa152c2850549029614480a49bf712d48f5416f81de05ba42ec14f10b9069e07781a684c30a14130497d8b5225f26f8c1091fd536b626c906c9b4b16a48cf4da38c0247226cbc4d71bf51ee614787b88f6f03dc3db47b18bea1ec2389c1990e25364e0cc817297f316a473c4abd81fa02d2445c4d91be116f60ca85bc8f3703b43cd40e1812e188404d8da5246a368c04c8d9725e6364c6d685e71cad00a631180270c42037c12c802501ba49cc942806f157a2a54085807317f200a40708d8d198e10b4445807116160a1c0c2808926424cb494b487b8b6621ea75dc04f24013ae60cc8cf8847f015c11f4cfd853233f274bc57b119d005e2b080169cdf025c04c8dbc9caf15842b8882e9baf185c3c54d7d83fa09b26a6c7710a95351619a86469a8707e42d88e2c9a5b1dbc3614d118062007c1074007800e00040088d4c9a1b17c416d43b786b60eda3dfc0fd0171005e00b87be936b0744903499380ba04c2483c4d9120d25f61c08e78920f138452048ef925e24ac255893a91c7138c2484883925e1364270899290a30e041bf8ac28fc7072414982168fc303e46964133833204ca3efc5f306ce1f5e29e80368f9f078c68647cba51e08b4477476b8c8a0d02389c4430a151b4629f84010b41171e2e386d113a207ec4f046d183ee07e44fc45c7936e27240fe89b88b87008c095452f849609e21f9d22703750d3e2d7854883ab181429491d10c190716294860d0f461dbc3cc86250a91029e2b0921a80cb03840678071079207540538065038a0f3c01e83cd20b241d478f8f5520c603b4116834f08ca103483e85612486413c7ea927724390d3e0388065014e07540e283cf20b201bc831822d02323eb483d852102be41040a687d6838b01bc08c8ec107963aec0e28e6d00de3b0408c852102be3ac40a787d0864f139c24a42b989b211a424041a78086069a120c11921a1083672b851a83a7106431a41c382fe0832062c2090ab502a691083ba80cb02a40ea81c30286029c1e6803d079e041c08c807100de0194120815f0f963eb406290d109fe1f7c3f587e10bf211a430b84d909021cf43a684cb099a10b41af818526721a5434e92c90c9e1cac1dd86070a5e074c38390d3057226d2062c0a7079e0f348dc91e31e3e0312120cecb0151031605381d5007a0f3c038915d1f3246fc8ca809506be25f43338f05248644b2054cfad014e09040e181d5028602a408c806f0ed61fa40af832707920f3c1e68883018a038406784650c6a0b84368432781ba033c19342418792029c0e183cf079a220c0ea8143018a02a408c80e101ba033c037846504821f8c3e7815f084218d4193c34f038109060ea81c30286029c1e683cf020e01c41938d4522a246ec4be8287086a158433392d70e2609046888d790b8d0c9e05381c3079e18443d5876707920384067846503aa050c08c84211c1601c40378d7d256621443eb84dd1bae057a0e2c3c90052006c19392870745070e0ea81c30232071476583c901c2033c232832780e6128473a84eb0ed6238c25284ab120d07160a283f28387070c03781d5023207142e1420d81ee392a0e2c0a91d960714170927e838b033c76581c4838701bc0ea80dd019e04fc0a08edd041a0c9c76581c2864f046493f8523092e3af2106c06f03aa050476e813f01ba033c10681bc85ff17c416f420d87920754054806f02823b746958ccd1a8608341a78634841b01bc0ea813f02823b7409ac0dd019e06ea054c1d500de02a409a8143028a3c6a09ac0a700de3ae41e7906a815301bc09a80a701523c5478d40a983aa01bc09a8eb9020e34640b480a71e3e3a24021820d081a105c2108f19085a0d7c05486951a2239bc78981851d8e0bfc31a40a980e201bc77980df00ca009c2dc8675064e0fe477f858904a6096c05480f11e1139be09a806f03aa1a9475c420d83aa04641e480e1019e) (q (ReplayFast.packedGroup 6 0x32e42528cdea79312ac2538c60a78f0c6c17a53c5a2664434784400780da001a9e1c05f025d1a4e0878692a783064c1a053bf85ca0b5a83acd13063641d29ded0731b154eee2778dfca77303741a082dca61714042514f8b9f164b4a196c32b06593226644930aa1d707f48754953a77212ac2578952a7732c8c25b8956a76f4edc25584af13154ede62484b713414ed61bf92ee9f433e84163537783fa4dda73bc44f08c639da9d9c33b0c8d4ec619d8682a4af185c30c8cb6987b0e0461e46db83fa495a137c6db04dd328693d863e990f321c26c84db18f9321e65084e1190d30f61bf8c3c88b30e041bf8c32888f116422380e8a6e74dcc2a547d78be614ee29d87d6a75f0e3424a421180c208422a7c5b10a9d37fe3d187a10e9e472c6ff84cc8f83180c3e04bf9917e2fe22a7c5f703fa1e243b89249059a0b1c08c85d90a9e12529d6c0611ae94ea61f584ca96c316c42d48b609d7b129c26e85f71d79141e28386449af735ec3b6526783fa499a9a4c1fb2691499e9338b08a52b4ea494a8642a757053c166454f86ea153a3b0c7610a294ea62958598a74f0b948ff52ef8c324bba36dc6db0eed25060fc8940a74b12941bf82b8a47f186c30c8cc28ea30dfc3a8502d8f1614ac81652159c6e0b223c8c507077e12823a8c7510f2137360d18dcc966b129491f437186e22cd28c8c5f7232125f630c85f9242a25f29d1c49d093e111428553a18966312a9cfc0e508c94e7623891349d9717d47654dfd89ae37f4265539b888613d282dc4710be51d463a88741057136b608e905b1b594e661f79205099d4e5e1ba82b8a72b1f3c9c9c2d3060d4e463c387c50c794e3630b861919d54e2e3c387c50c854e263d4877b0ac94a162758512a40b13ac3225021823a36b273cc4af2509333e2758648973f49043054b2f965e16cc2d58b42965f31ec2d68b2e960b48145cf8b048f2311a43c84cab8b9a3e1a646c5ff2041317e30c8cce96a32d442d585ad16652d4664685b316a12efe5df898c9837129c25584af130d2efe25484ad18bd2eb665584b11899268e4d18c1a97230a8c1a34b8b97162e445df84a517592e2e5c58e7909622e1a5c5cb8b09562e9a4d1c4b1181926364d7898d094a268a3eec0650fb94e1e1618306973f16cc5cf42c385820b0c01b52558bf64952834d06908514e169c285ab0b5a2ce29c2cb610b66326285bc4670bb642da93ed27d0c7d4e0e0fb82c6a16f42dc24a4ccf8c2e186c667538185760cec184537f85760cec18352b38c364aca9bdc36308114de6235849aa6ef362c9bad1d70f46176495d53738b9e22fa9b8c6170c0616bc994536fa04a18429b6c1fb13954da608c8e0aa6cf29d42d889e4a643188c990536583fa07ec548536389de4af29b0c53d0be54d7e273848ea6b307f40fd8a98a6ab29bc26b8a64a66317b49985353a4560c2414d8252a6a317d475e534f93ee135c4fa534b8c02139c8e753298bea4ca29a4c1fd151d4d1626b89c4a68729c426b8a66a66f16b45a45335943e135c5105331844615c26ddc5f51b754c8e2f78306a6430aec6d1531f80be0e9298ec6030c0a29f2574c1f715d14c6e2d485ad13c149de2d49276a1d743ac16653199496137c537531594d2137c522531394e2137c526531193ee137c4f8530f80c2017424a526989de1d443e38d971bff49a40b38dfea3c30a8c8f0530b9946136c63f53078bfa188c15d85f29f2b3e54129530589b628fa981c5fb0f0d4c060fe9272a5f34be4527525da4ba183297fc60526514bf69208deaa5f70aec18652f989ae294273ec5a91cfa466a97bc5b10f0d406e26c901aa47f0dfc91f52f18c6605cc9154a8783fa07ec543501b8702406a641c4d909c2320a977d21523354bae26c84e1172d4ba608e84829f2b14dc7ca52938de24a4a973c4a506fe1202972c4e5239d322626c84e119114b8e3b8870ca5c301841d351ad8c0a46b2962c43b09e94af62db86070c794ace2348f86a5430e0470b523fa47e1d0c24052938b9e0b1a947c4d909ba2972942c11d1dfd49fe062843b1b1949de2d68b1aa4e707dc56b4489a0b61222933c1fb15354966294860523ad495e0fd8a8ca4a3437c166524f894e28ca926c2bb05b53e1e2fc8f86a4970474495469f820e070a0aac7470d3e0552922c5cf0c19490e2fe91ce96ff2dfc5c1520189c216ac900523f8ee6466a90dc6050c193ec67d88628a40f1e2c3c0859686e316a41b840c5806a008c06245978a5a16dc2cb52058b5a16ac57d5201870214ac30c8c938f121dc41a74b37861e0aec1948308966b2cd42d885af166d2cd65ab85b319250dc62d685ab166903161b8836301890e8e2ad8581074547ae8f58a3f09be29428f5c4e109ba290a8e4c05901690b2e3ba87770de21d148e482caa3b70e041a75061894e3bfe8308efe96ff16dc5bf51c98bb6121a8dec5ab0b5232528ddc5ab0b5229128dcc1fb1c5946d637786f10e8a18a42e9848683ab16bc0ea51ad8bf636ea706c5ab1c1910161b4844108090fd60b983f4a34b16a43c351a18576467e19c8306a33b11a483e5197860e065c0b951918c3214ac2d4918da42a152a8c0c6190a5616a48ed51678df61fcc8afce6f0ff537563118dd4a26b187c2f95131a04a182a880c4e70732123a106c617041943d62e6925aa1df48fc30550dd821a) (ReplayFast.packedGroup 6 0x522c4a1860328d64ddc73e897712a6371c4c549aba91e524423b847f290e15ec4d5549188fa11dca4785e50c623484a4684eb124224f4498946b1b1637fc493548f8bfe18048ec548d8bc60f7424d548b8c02261c690898ea8ab16c4a2a5489849638d2a43c5290c0a18340e287a3058a1dbc2a65485850e0862a41c67505cd52062118d6ea8ff14a481f547d835e51ee2808524a5df16a49774cd599623c6466a5477895651daa3ccc591e323112a3bc4b1194951d62ff86011ac551ce2f18195093926ae25384af135551be52c811d13fd51b62f19288800f03d4003546b83f64ef26c9c10d1b250f9e15983e6a8ab07f49b94e17a8d612aca364de59c2e379216ac5f305aa15c26c8c0211b2126bea2a8e0a929315cc4d489490af226bca37896b28e307ec9b9546f8ae626a441085af0b5226544d685391aaa168c322864707fe066c22d8e54a8db123c4cd5403a80600daa35c4ab08d6266aa34c5090c91519e2218d54a8cb18b413c887ea8c706140be8eb0a8c3019c07a945f850a0ff2a2ec1db1ad50aa6a12822f05514dde30185b126ed4b4e27792d2a8b717ec4ff5459a79e0d8c0444d7b88d612721a7c4d908d214ac1c0834f07de35eaa2bd0d109c6515602f848ea8a714e42d1523184ce03c49184017886a005aa28c1030a4951165778aa703fa2a625e0c1f703f22f02487c90f110a07f44495425807e51127e7cfcf02a6051c8354eb79d6e054c0a390629d6f514475b4eb39d66054ca12545182923c42759ceef02923acaa08c22d2821513e0f38226a89b00c4095544b805e0e929b5d2111ad534267908d0885534dac15454498a6247c2a23c1e721195116117807c952b032454a54438cda1d2425c5441807601faa1ec01f287950fe04c80971eb150f601983a49a8305fc6a0933899c329ac49b81a31449334e51e8a3309de28c2656ccd3195a129c6705375886e144a9b9d3750b964dca9bad3750c1918f630285b70c793e467c8925aa8771914a1cc443080550de2f8849ca86b10ec2d044fb835a0ccc1aa42ed88e6127a0ebc2ed03ae13ec6d0529986260d4a906d20d253140b62fb902ca86746f42d08c9999ca16bc64c46598322027c0818658809b0d7402686569b57019c6d554318ada47baa17c18d0d4950b6219922283b30404037819b03b150ae050829901d10946216835f076507ae12a825103d61682345c03d0d1550a607e843b083602d40118402a84f14cc2d14ccf999e1452a12c147209d508e18b8cce810303d404054218a72371aa0fc4dd20c1507626f8786a8370fac2d042f785660bdaa0cc5ef05b5505e30e82b30e0d42de374861d05661c1c3c384d5216d505677985611e2d504e11b82789b8b0c446e253239b8e092c99153eb85be4be62f8849e8817072420587e29a470504691528fa51e4be28cdc5a9233514be188852e97ff185c5ff52d18c2e4faa86ac5fb21a935460a28d5099ef0a5c67b41c58bee071269cc06b25a11a1604d86848d33060469c451980d21462053c5610d32029aa08c6bd0cda01f40028218a57f025c95f52f78bee4bdaa07c4db0f1148562818644a0af48549dc4ca7a0ae31242588ca6a81b0ca41a9540b80aa023a67ec5a319fa15c2846cecf211a42cc84a903504563412a04c09d014610a2a03c49f280b4f1424e540396a6407aa00c49d27ff17c416c53fd85660c6c37540a581e20292959c4d925654fee18d8b669f2703647c953f98bde0b629fbc469090d4fd62758524a7e70afc0bc53f189ea02221d1c53707454fbe9cf850aa5d708240ed82daa0ab0c6c82a8d1284d708e41354ba5a5d62e9426d8b9484272f2c1098ab0a7db0acc9f153eb8c3a18646034bff8c3618745ff53e9872211b424a53e784ba1b229f2c2370d914f5e04f80a124554e8618d93a0a2c7028c9eb47138a161c4c0cd8308a217442c8b18f8104c64452885d10b04ba099c7bc510b9ed6097c88553e386360bda43fcbcb011221fc57a53e189ba146a9cfc0d1273d4f7e151823484274a7c109825f176d4f760ee82568c9b034c32653db832e05e26b9c0311ae54f668ab8f2d045a464a9ebc363006d4b561b1907d8876100a5f6c403088612825ebd07d17ae12ac5f6507d894e41f23c7c4090a6a0d8c2ad43a3804200d41d14705a7ae3f5c96a8ea88b8b17143c78704a7af4f54760814d20814f560a081431db94f4e13c835327a30a6c12c487f8c424a4443f53cf9b7202221b7c36f08051bae37582c6898b1bd43cc84c505ed3df62fd8f7ca79b0b6c16c93cb853a089a9e4d0a5068a421a9e2c445078d4ee618d8348a7432e4471b8d128d3f026c218869ea33b2d4c2f9510d820e05fc7254c7598ea3b9488690fc846307dc118507d89622f4a6d4c1f71a2533660cd84a09993034c0688340984717d48ce4b23964a129c5914b53857a308a5a2c07101be4ee2595cb2b16a612945a24ca98bea41f263acc752789308e15f8036984310fc232484f80ca213a4c3c987130a12d46214987895e129c4c3400380d6000a5dfc2e902d126365df898d274232a25c0cc230b6e308217cc31b24b636a417c4b7f96fe2e0263ac22f04523bca60ec473057e17ca5d6cc7527922eb2609c49d094211c41e346438c863afc66484ef19b1303e159904a9347268c6098c1d094a30924d1c9a30956129c6074c7598ea)))) (q (q (ReplayFast.packedGroup 6 0x5fc00a851907651bce9ae93c50de61d762b68f3a8de73d3c053c47d1e6e3ccc0bf94c7014d0796149801282f747bc7a2401183ca3a0423e8f3700223cec79f828701ee079474083e901a205ec1fec13f012105ee3798f4d19ee05ec04b800d1e6a065c79983fd0eb91bce79981991e6a066c7a180111e761bcc1fed2ab1e86004479d81e51d0233cc79c94c50fc505ee0088f3b00d605ec1fe921f1e660794740847d1e6e004479d875d1c9e065c69c8f428ebb05ec99c41e583ca3d0c0c981971e6e3ccc727875d243e1e9a3aec1e51e86066c7a6819703263cdc0798cf71e6a025c0088f3b00d605ec3ae83fc99ef10dc7a7475d80220ee679d82871e7d07967998e7100223ceca5680111e7605ec68280f51e7d078e7908258815303dc07a8f3708fa3a0203cc0f52849004600880791e6502162b6822680233ccc008817b01c63a0473880a901e63d2c76d921f0cda021403e83cf007e3d1c33c8f3881533cdc0c98f43032a3d340c88f3501c602a4113855d1e9e347434d875d19ed02a679b81931e86064479a801103ca078c79e830d05e226ea008cf3300f23a04738801080f301e423e8f370ada3d3c7a380a902923d2a054c43508fa3cdc1f480a91e863aac07b8f3e80f3034407182270042480a00ac4351e9d00460718e8100223c3c00a8f3880233ccc7a7856d1e8e10d40088e80802b08bc79f40119e8e3d3c2ae817b02761a7439583b9077601e400880151c96487614b94b71e853be634e872b07713aae0bd8297086a1ca628c8e390132004479e83bb0aba3dda054c29d020211f479b817f23da02347a2802106b6089c2ae80a902751af61b583c68027062c034813d26124a5c9a38013043904f6006800f027908667a7843508623d1c7a494532469029e08080a704323d1c35e87290aba36069ae91e68d7b1af490f813a8e5348742648f388433029c08082950ac210d410c8ef91cb60eec7a48f4506b210ec20b80551d5508663938729243e4a6c99c80130431029e1e483df07ca3d1c7a2835b086a396c053872700263602a63c3e90202132479c94c584523cfaa61c3e10ada38ec1e354c183020a243b454bf9e6a0bac0bc54bd81320a3c9844e4386ce390aa5dc28b1e9d52e62b683c688fb11f40ae8f40a96f0b4c7a043db87b6415aa5ac229045a3ce46798e80a967105c9bd54b19e6639c495454af879e3d2aa56c22d1e7d4d7601186e29cb715841ad843507751a8e351935d1cb5306e5c88e3727052fee28380e8933718645fd498d931a261e4c38c1b096e12c44cd54ab925e24cc253893a8c8718fc3018642a953256c4cbc5b3132d2cee2d885af1675529e2d78954a94b12bc25a8ca4a07743a476c814b20753e7e0a5815102a63e7a9b2c31126c9528e2538a20a9432d4c16c549f9246276c08e89d097f7186c30e8bfaa93b03dc3cb549b80a204c2a4cc5ff0c29525e01183c69ab7379c0e28d5aa92b1a5498b87b8a92717f41748e3ca923017c098548f80ae04c2a46c1fb12412bae0fd8aeaa9170ba416c548780b651d2a21ce4b0a3200541d953658616065c18353258a461aea980c1af0a494aee49b8a55023a27ea945d02714012afe54e8a87157d49e62d9826ca30316bc590505780aa0232812c4db101d3fae40b84e109ba203c22b882491af139c1cc940891ab3fac46b84d711a93fae26d84df11e936b61598dac9fcb0e543564efd861e4f5a770c3350d053a1e2fb91809d070acc82b4e178142027c15d830a84c74c94689425f9c2e097c741825d1d0d097e12f82631dc53a16050809f06764bea713c0a30142169a70bce851dc2099c77e4dff83f640946c54de389ce0e647f28e089bbb187c9b04daf8c4e51c26b8ca0b09b228226b6c61f0c6934f650584d71419348e2998dc6994302840518120977b14dc1028e08969f0c6c65093b8960317fc3008e251b12389a552d2790f35267e0c982d892871dbc95d85d90a990bbe2d79372838b07142f183dd093d07160e289430bfa267c3008b8b154a0bba574c10702712a962f1849d05c216f2177c1190c62058c07f8ebb12c602346ee80551c7a11fc14082ee935729e40fd89ce933f250c2f185210939262e5528bbd03f22c024bcd36515d22d3a4bac1fb139925a62ec82c69287071408c894302bd0bbe4b485ff0c020bbc54649698bfe18049804945a88601fa4a1c9450bc64a2c23f85ff0c623aec4b191ed1286378a4a2c3e9128a25a24b7cebb0bfe07bc4a14969838a04fc4b48cf31ae2041c6918695254a0fa475d8feb1a79258e2ff8053041e0774105863112c525a62ff85e31b5e082c029820f03ba127c31883e112c73aec13e494583de17fc3188ebb12870a042e342ef83f62d020e2c1c5028a053c6b6847d05dd13360fc8afc88fb03fc35b42ef838a05440a28cfe838b07142fe893a838b17fc2f286310bfa18044a1896712e625b44b5847f08ee11f42558d2112ca25d4a46860309d625a42bd896f1b1635e40e287a31bfe1d3c4b182ef0999250ea4789430c0225140fd862f13160dd44bc899f0af62614258837d1c2e115c4c849798bc218043029259265616a42d882b312f1262e300894503f6262c4cf8605290e176c995498b8c0225142f0857b130a12c44cd8d21134a180ca3593771cfa25e64bc89571b8e26824a1c4ab08fe523c2f086011356) (q (ReplayFast.packedGroup 6 0x1ddc3b987110d8e1bc468982c7124e1754158878b09aa37544918e45854608c45c8821526f938ee2d493b4958b12c427892fc86b3110c1ac401188620042428c851158a2b426fec05f218a0e9a367c0d30d9d36ae5c68ac9970a0e045c34ac5958a21441bd8ac890a321445624d9d81f602e269bc3dd0d4d34d620787248d1704243454d25885e399a33ec1d10cfa1ee267bc0cd01ae07022a4c7890ba21522665c1112169331627e843d094132fe2d785ab19cd32f602b8abc997704340c881729947015c05a44158b560df4295841523151d862778760990300d43688256977707ec1f682cc9763129c6dd4b1f963e2ec476b822b21952ec611782291da92c7e8608ed3045a42fa573c053011d09be137854a92e3066c32348f583f60acc995485f8b5e16a464247df8b5240b23aecbb315462bfc6a18bb48e6f38d41948f7705bd1cce31086348e530aec81446f3848a03a2193c39b064d19e62e891d687730ee433c86468d83187c34cc46b1c1623142478129024e0f0c5a987de8cf310ac56f842b0c0a32f434c86c10cf11b8e11b82f48d8310ac1dc833f067a23d441085af1902116c5fd469988562ec42158605197a51c433cc573197510ae69083b98c0a180c2e785cb197e332c2158cc517762b9c0fd82c70dda1dcc2a683b90af6315a1f6d0df0a990ee61bf83ed0771197e23883c3093d170e319947c8a33017402981628857180c302857319950fb62358ca2876b12ac1da43b986ea0dfc1dace2319450d661b18d8c864b1424251432189ae37f428985cd21dd0b5e01985c2844304744fb42198876106c27a417ba67a25c209cc0a308863a3209bc2bb27e5031e7978f310c763c8a054d2151b39029e7e7903a810311ac88040158bde0b5a009c10d02e500461ae8e5e80070ee400180111e763ccc00980a71d02040c79b879f1e7d00460638f33002603ac0538e8100223ce40818f371e7e051c91b94248023004c0698679002a3d1a001c0031e7652dc0084003814e3a047388cf71e66004c040800302fe393a001cf3f1e66029c0018e8081033ccc00980eb014e3a0406092a8802300447a14017a6724a9ca1240119e7e005c04b8f35001a3ccc0c58013014e3a0409c801102063cdc0a393390d3619ac19040179e66062c00980eb014e3a04033930925ea3ccc00980eb014e3a0403381390022040c79b8f3f1a4a52fc34c4013802e3d1c21e8073014e3a0479f81371e7608b400880a90442395479e80130e6e1cca009c081002e3d1c21e817b0aba0f1c1ac80131e923d3c00880730152088472a8f3d0b2a086409c83f9081a1a9c1928f4d031205cc79a43258a4239120bdc0131e923d3c00b8f47087a004403980a90442395479e8595026e3cec10c8f3f050e029c740822d0d823dc2054c0131e92026c1928f3f026e3cec14380a900263d2404d80a71d02086400b8f47087a08b40bd855d1d563d2a192c2191e7e04dc79d8287014e3a0411680a9163d08867a1818b1e65020600b82208027005c7a383250aba02047a182191e7e02a409b8f3b050e004c7994081802e3d1c21e8073014e3a0479f81371e7608b40088e551e7a0f74710855d0cbe3dc47a292cf0082199c90e80808433005c7a382191e9e10c47a4832587ba388210cc011002e3d1c039842b1e7e04dc79d82870152029c740822d240608647a14017814e3a04a578f3f026e3cec14380a71d0208b405480171e9d04de7a78f3f014e3a0409b8f4107ba0f8c7a38f4b1e8a0ed43ae422187ba3d1a09bcd371a6a04dc7a3856d0d960db482d82d11e8104de0538e81026e3d3c79f875d1e8104de1928f4f086a0a6479f80a9014e3a042ae856b044214647a4865f1e8a01041ad83cd07da04da32fd453296514667a78f3d014e3a041f585950b4e0fb456683cd1e8a392479c827b04ba2a5a1f6c0a71d0208bc79c8e491e8a0ed47a5432580e23cfc05480a71d02019c00891cd1e92026c1f68f47064a10b41af822f1e723d047a78f0f05a60a2c2ae8f431e66062c32f43ed80e2004421e80e9005e15b41f6432580e200441f583251e9a10fca1580e91e7a3d3c2ca85a510bd0c960538e81295e10b404d8f3f0152029c7408f4f05164a5c1928dab0aba00fc7878f3888fb01cc074802f078d0ff60468e3b292d0c861908178814f3cfc23e8f4f07d204041fe808d0046530c053447da97602a47a783e91e6611f479b810107fa1bcc7a6843702fe3d1c37180550a323d1472d87291e754a5e0c68f3286430bac190521d87a23d2a901cf33031652c23aec4351e960a2c05483cf0eba3cf404c92031e7652d400b52039e960f3c1698f431e6639c40c594428ebb0a2c054875d1eee52d479d4edb87ba3884365836d0b413aae1e783d11e8e47c47a240a7814e3cea3d3c5330ab51d761e780170f4d04e609c82ec8433395410c43ed887a3aaa09cc43d003e0f7409c90cf1d0104e679f80a900660f741e3855d077239c409c921f28221d7209ccf33020a39c409c417b87da36ac2ae804102f53aae1ee83c69c9f040c79b4d3987ba1f0a2b7c56f0be50ee61dc921d1e9d341615e933126c10206116808099ef52d479f43b580820d6c21a83cb0aba0ed439586711e7e03d4738807e8fc703cc0a9807e8f4f3ddc79d46f39e963cfc8f686f31e8e3d141ad83cb297611f479b80f71e66) (ReplayFast.packedGroup 6 0x41040c2810b1b9204fc7eb8f4902da37c402190f309b211a405684130822477233ec13f0cf9079e95194a082670484188825b116235ec29090d1026614340f3815b215622c428690d11af614840f3815b255a3e24868815b1af6148409f850d0cfb41ac68e92f50d5e487487441e7a55a18c431686a303ce23121e9c0ed2099079e235807323e20d8434f8165027e0b3c33e937f03ce3c841e9467d81420b441e9c3d31eaa3e3c7bc867d1ee90f4e1e986b71d82410401d816e8d6f347497a86af243a43b486c867d21a51a8e0b292ad026611ac09f9035210e3d740bf80ef118a47c41b080730d460b3c35b802d05a23ea484646b7824e04fc318862d26fe48c4a2346a38c5a1a7e2358da30ad2127a1e9c187030a41ba0a0d087206a42e485290bd02821a7a090c313024218c431683d3025a11aca378e2287e751440dd852487a70f4c2908103094250dc0dd843d06d6064c16f83dd29710f4e492865d0e09048631983d30a020c4c188862d0c624fd431b83f3199206ec09086a30d6e1c12351c63307a6140418983110c5a18c49fa863707e60d0406f80d91bd204b416b846b1c464adc5a992ad0be609ec2ab87ae87e70c441e984fd0c5a18c4319831327ea04841f994ad0a024a3409694650d4604b4a3e831b202e053432e8f22a8cb43b47eb86a30636393a1f9c52107a718b4318863306260c449fa812128ca5144292819d07e6064c2508d7b025a1a8c1e9947d943e2874727927087a70eac9dc831b1d061c34837811d0e5a050c1ee83d3145d1a8ea1f8faf0d463f0a9fad47d27ea348450b547d9a42299a9fad47d09fe13f49fa8a5b295b11ac71192b721a204ac08785f3118a525e2b491eea8fb514429281bb032651a49fa8d7b14b54fd69459270824324c449381211a4224f2090c92927ea048423586ad1c1651be24f92b7093a0b5c1ec812b088a043c3e1412186360acc30d85fb125e13649388121033a4ee445086eb0e161cfc15c85470afe24d2090c92f08d2136418d861b0a4a13ac0bd873f0e9e1e1c09082b9099624ac2078451125905ee18d87c524b6181c2bc8936824324bc23484d90c361bd439f874f0f0e0bd415c84cb046e0dfc1f58591126a04840bd53f5925224ec7a787c1033a4fd26edc3490e161c3437487a51bb549c693888568c1f287c50e8a2913da183c49454658c6618c431694510a4a06441f9542fa8de24ea853c4a713e542660f382dea12f37a413d508f8c6218b4a175089943212945105081a3963afa81bc5ef1e752ade18d8ab6a05f163c11e4ec5a1324204847902f0f3e3b12768d0972112429c81b879f1da150ae1b587c2a7db06fca1594650b524fb449a5465825a27f4901933d1fad4fb609691d91fae068c5114995932a30d42548982932b1294256899482e303c40b84e579cae4fb2a30c6310c5a15bc16f5457956616a455b4f4f9e9e37aa617cc290b5230baa21c313145151060d18a0ca87f282408e8926a85f15bc16d542b94d216a453654258a663072a08d28726fd50366b7827aa7e724ac9eaca19034628ca9dac7a704e2509a3e0c31b0f811bce2d184610de54ebe1f4815e83c717942f585f103c54e660898176a6ff049c0948036a43b05f490e4f718b5e3dc27a1c6071e853a360d18e8ca5cf1374973426b8b5a09aa9bec62328c94d8604c94608d1b065434640a5830e0292965c42d259510ae286842aa6bb139c9d74213a58e084a998c0ed28814bf60a2942ea5d701c4a1544fb85c213ea967c095287d4ade2359456a55b03f4a4044c58c3a1312955c4db273135460838d508e27110c38952958b524a5259ac4dd16693af630d8ebc92fb16bc4be51b58bf246d2953c313281935f62d88d7c854b10d415252a1828a4f5243fc62310fd4a5e1898280a4f70af49b0526381f635ba5dcc5f50bf62ee21ebc3d70d4d48de07d80b4a4630174931521d81de06a290ac15b236d0d8e02d8363083a0e92904c3612559480e49c81a3144d379626f8381094e379269ac5f5094e34d28e8c5f50f1236ec3b885cb231534d6234879d25661d5469a84ca9d1b4ee49ab8e8ca1df13746558bb0a197397c14045d19b76182c2e891d0a18304a41cb8492a17f3ddc18350b59a864b8c1a5503b834612a495b41ed844607b26f6c5f91bd940b693d925aa05313946b64fcf85760cec16c4fa18a6238227b8c4e125413d7e2fa8f5e9c5318047144f4fa6ae4ee27a6c33d0c8d3d2e18983509e9347b40af4f47845248c27a2c5a90b622c727a1c52d0b6e15927a0c5f70bf2311279fc5390a7a096269fc0991a7d3cf66b989929e770b6416d829d289d3ce62358e0b091e017c1d28361093d3cde19482bb05b13cd65ae851916a64baa799c1fb1dad3cc618b86e29daf17ec3c586290ee61bc47554ed58b6207f43b786e91d5725a42a54e818a4e168a287c31b1d9637ac3e087ad0a1e3a02746c4b51bd53a0638893b89ce341cc6f54e67896237aa72fc20b269a083a72dc7310b4d393e08e8a1c9c93344c166811d1411248e16b8543248e48223a8c2b31f410c2e2fe85850af22484495893703f614a472485a90b5e16c449c892d12460c2c16386ed0ee615341ba837f0eca24ba185c2b10566249c1258dd506220c2c27284e726fe059c4998931125e24f425284ef0ea1392649081fb0af224dc2fe85fb1c5a))) (q (ReplayFast.packedGroup 6 0x1174264444b8202091422585a72852032c13d84510991112e318862d0bde1cbc29c92388553013c1898311010605bc27f80ad09fa18b4154844b256e22c4462815d0a7247c2225c31102de13fc0278313010602b427e82a90c1e13dc3978539078e1144225907d048a169227bc4fd0b4245c422380ca8553046418886310c5a0aa427b84f908ba183c33983c70a6230743304673893e1cbc23986619326156a307c033004604c227cd49108e63074a24849e89ef4adc45881271bc20572154c289141e27ac6ff89ba85132aec5b98c07180616a4a38404f86260ba4027421f8bde40120d5c3130b7a05ba0c3c21f053200dc103940d0ab505be1888083026618cc318862d28a214947369437241612840b7843d1af603a40ce8d2120b635c47be8bff030e0b7c18b845d078e22841a4870d0f4a115c2b994331b16285a0c3c22508ba1b2a041c04f062618cc280930105d1013e319804f0a021494a1b899e809f013c18883130c6618c431683f309fe2d14041846b256e434445882d702ba2d4c397908f1e75020e027800b0622249c50484af1429013e18883130c6218b42e181ab030e00fc0c485f1057e50dc24f81e709fe13f404180e9009e058a01fc01b004a01bc01f41e782c2526c0b241ab836a04040b2418985b20b6c14e8d210681061e23592b721a222c4943812702ba14ec81b41338c5a0c4c0998189030e06ac0a090d10232348451482c90de21eb46c58a2a83570ac46d1415d9b4605745a94187830e04ca0d4d3c50e5d062618989ec830f22c4235849d0e5e13f4a4b415d86c223120a0c8b108d6127c1ec8361093a15e49e24133862628740a086310c5a04cc250943707ba0dac2bc86ca8283002c18984ff028228744948a2b095a183c2c28a1882830c4c50e93a702670c4c005845d145212ac50c41218cfa1aba065d1f906de127a056c07100e6037c24f834105fd029624f93ff053a3432027c04f00460ef4046404f86220c4c0528519010e013c9e28225212e0b72052c0d916a6079a041c3130622056405283411bd20a7416d82bf010502960ac86310c5a4fe416e8c1d25d6020ea47899304f5013603085591b1100fe098816280170c4409085c3251a002c81a90a5027e1434189825b2156013401f80831d9e03d415480a5031604ec96f869a814b42ac85982d3212a08b455586611539020e09f815d02b6421c7e180f7020e3502026c289050e42cc1699094807f0c4409085c3251a002c81a825b007e3b3c0ae815b210e3f0c3398f5d2852050201fc3110242170c946800b206a429409f831301ea00fc85982d3212a1e7c1169087255216f40c690ba807f0c4409085c3251a002c81a8069027e0c4c18b818b279204ec0da85bd25ea39b485d84a1286e482c21e82df02de4bac85c909f085e52f2005c00b024218cc01f93011cda514409f850d0942482c0b79195232602b4831400b824218cc01f93011cda1494a288167027e14341888313009a128490580a5087a05bc8df90792312062468e91770d361a7494d875f1a420d0414e91570016020c8e089b50b6e13e2052ce6d027e128421e91890196061c83d8189085e02943ad93610265061e09f8e6d094210f48c480cb030a347434e921f0ebe02940c393611e5e05748d441878862470a065d17920ba02b60c481aa809b0484319803f0a4a04fc286825b009a50a413a8277015a061c06584f7035245e40d5905c89ef44b482781ab898e10bc7e68d1c835304fc0e587b90d9a4cbc97a80791a3a04ce760815d20d5032e8bb912b20f2072ca4a8d1c815b46cc8d88189098e10bc27b875925ea3474837404d824218cc01f93011cda514409f850d009a46cc0c4906f0942482c68e816f0d3a46c43af80a5898e10bc27b404d824218cc01f8525009a50040788289030e0484319803f260239b42929451027e14340ae84a1241610f405280ad019604cc0b7d1cd22e248d2099d3d920f23cb43e69156815b41ec7978dc322b902960788289030e4bac72980ad019602948bc40cb812e131c21780cb257e019c76040ada0f2020c95f404d851204fc7cc8f8902ba3d5474780f5257e10dc7cd403f815a00fc7c481210a4200fc0b78164807f02b429080970266048409f804d00ce06a40d58f631fae50a413a8277291e4ab487c90d92192438408290f3039600fc72680788357143409080ad009a04fc0be80f30d6e3d5468e869b25ea487c94d86af0cda06ac7c08079068a3dac7c7827105a63de47ba822d10891ade2908121009a01d40af8457197919f697a8d1c835301d408c815e809b013409080ad027e1abc97a8d1d1d8205bc7aa404d8a1a048429080ad009a04fc33e904102fa06a407b90628cfb04640568521024204fc286818502be05bc7b181a901ee3e020b7c7e108a23aea026c13f0d6e347497a921f0d5e01340b7815b1d1e09d413b8f0703963bba0b7c00304ea09dc7fe81cb1fc501360b786b7030a042c0348097027e01340ad8fd701ee06a2026ce8f285209dc9568f2d1dde0134793416f9e22056c80440ad8a4204cc090813f0a1a0c4412d867d015a05f490e816f0d5e010c01d92f51a3a1ade7d7815b1d8102b627f8bff0a4213ac09f90411a3a1a5490f92c90cea4a9433680ad02b63b743cd9331081a0f2435190f308220f3487c91f921ed1a8e91e9490815b) (q (ReplayFast.packedGroup 6 0x27ac18880831416001c506804f140a0c442298a070b02283c2d78ebc814b16ac8d6404f8622020c4dd8a0b08d21fdc3fd8007141a047c08d943f027e18cc1898a03009e34f4318862d238e1e8c39f848125ce0dd41bd8377141e15cc5038a11276a284c65482b1056a0b14329864f0d9a1a5457480a5085210ec81540a584b609d413b9047208a0a846d0408386222822027c6330622001c08c8e0b1412129c506400ba3c61682003c3110626348400380dd0159001e0038579014a3df4027813300160c6c690845d08c6115c227861d030e020c1448225093a032c24f84eb0a42057c3f084c90ae605ea112c579062618cc15283f301d213ac112857301220ba41d08d79285e40347ff8fe91d3e08b442842898a021272041c04f0266002c18d800708c6113c2bc83130c660a2415282a90a02020c29242a98bda0fcc0748499044a15c2152c3130c66035c1f984eb09ed0a2622b844f000e15e40528f7d009e04cc005831b08c6187431985c3051200b4050801d013a15cc107827a85130dbc2f6857901d208942b88573093214940ce84f9190e50cc4504187814a001c690846308ae113c0968cbd0b86061c2f884730262264c00e845101d2062611282de830f001c22b844f014a183c2018573025a170c0058cbd0af23df402781330636348430e86310c5a49ec24e849f09d635ac0bdc45128c215a413d82b11af208dc64394331ea502960038457014905be2b992088017001c22b800b014b4adc458857324122312005cd2108c6115c22780070af20c4c31980a50a4a020c00580cb24161682041c0830375002e00586330a4a067473680070af211740bd845719123df4231844f009e187409985c301d250dc1128a3d05be15cc18b8a830956228465f8c7e814b002c003857908ba05ec22b844f06220c4c2808521051202b40c480cb1aaa36cc0528225059e05bc3f2417b91a223cc255891e814b1484275845d08ae15e46d9822505be0a7c2f882bf046e15cc154817b014a32e46758c9d19a233a41f78faa82f7313462b8c69187e0d3c63940a5991212ac1da8c7f196632dc1f78414800f029428084fd000e22c48f788c4814b19cc25040078c660c4c00381870b7a0fca003c311062618cc7cb8525198a1404231800708fa0d0424f85f105be4bac35740078016331431984570196118c292850109d611747cb8187025a0294027813306220c4c003817b093e1cbc2f882df062e37a42d38319089619f47cf80911d4e3a6ca318ea51d3a3a641528eac8cfb23bc185c57f126a0c2c492444b9af2187495d933f285e181c2db857f169e47648dd814f0bee220c9c54319801618cc231845708ba3e5c49e81ab198a032c0968091063105ee662863308ae032c231852509d611747cb812d0c6218b4365802306da0dac04585a102f606ac49e83199f3e3a9c5338a4d07de2a020bdc2b1025a05ec167867c82f70c6c16e82e9053e08dc17a86f50e1605ec9dc82f39f3e053c141c1491d21001e141800b198a18cc22b80cb08c61494280845d030e0294027813306264bac14e80910b4a19f4319845d08c602442928501198a4bac22b80cb09d604b416882e902de15fc24f846705e61adc225831905e23a6c7fd8ff91fea3e7c00346b78c663e5c0d542f3825a0c6c22592bb267e4764303852d0b6e4af494a85f705e61f12225cfd11f4e40547509013200205240be8007885a0f3c00341878626061c22585bd0ce5112e18982f98b7a12820c3c45d05f2061c24f42f98d963604307815e830f18cc22e8525274e17c42398186814b0be446284a1093e17c4239852108ba02949d381878552112c2c340a585f2127c2f883130622128428084ff014a061c16f8de909fa115c06585211d72231409686b71f723f147ce8fb31f6a3efc7db8fc102fe0a9235bc2f90942140427f83130622127c2f880a5030e0b7c27e872f08ae032c6f485a708ba118c2908eb9118a4aec99f80911da216dc0d540a5893e4ffc0528340830f002c17c84a10a0213f424f84ff08c64bac038845d08ae148475c847108e61cbc462804f02660b4c35780d9030e161c1d08609274e024409686b70e1a0c6c0d5470da10642b47649031215e11fc1e7885c8d6f3eec7dc83451f651abe0388db31e1e0bee04e827a85f31abc188800b0ce6140494684ff09d610f40278133062618c4316852108ba11f4365836b056247c4458845d0d96183c22b8d8102be1adc17482cf0afe0a7c11b82fb0dee492438692bb0356181c17c470d9f7a3a4c5b183d11b551ade0af867da3fe19f2357c00b0ce610f429091f108ba36040b788b105a247fc0b2867d814e23ba23ec46308ba11f2339c49d08ba11c43654661a3da059227cc34926ae362a27bcd79107911461888313212d112e27e816f0e5e19cc2ad8cf302bd0aa6a488f488313079c15f8188851313fc49e8a5b095e2a0a0d5d28b14b5020e0c994372915013e00583110c6218b402793a7010606ac4938a09095a161450241aba74e11ac95b90d111624a1c24e849f05ae0f6427e8b530f8505be318862d09320f74a15408386221ff2027c3110ffa0c4450a804f06260c44041816f09fe02b40d584fd0c6218b415490d102be3d2408080e908960a2422885ef0e5e14c491c445186220a24228855a851335c41448a0f142616a47af44518202) (ReplayFast.packedGroup 6 0x61e3fc8a0b0ffa11ac69e81872882249c7058127025208843d186e905920ac43eb8f7284431fe43fe860b1bd6181450b86c11421061e6ed83170442447416486030dde061c50b42218b9e182c3d587670a2a386c2758649142d073e094846b118a05741b085ef21324dfa0b6c605176902b625388568107001c31986310c5a27dc3fa87f1010612d425884a7124a27bc4f98e0b0d5a3f941c589f926fe09944f8837508d6075493d89fa810727d400389f7062227ac18989ed269e09dc5008083039e2492041d03d0c6218cc189804f000e0c444f589f513da27dc13b8a010fe21fd439f885713e61b047b9404f82da001c0418609062609d45c5804f037e0884304831313da24940d180ac809f09d4003860902da020c5c58313009e046431983b5033a057c4fa8ebb13da27cc4f789f7238e09dc3d18a010e7e0ae41ba837b13e210a41f5920506410eb60bb811500660eb21dac083000e18240b68b8b269e013c18989ed13ee0fb44fa4275810609d41f889f484eb001c041816d076a08849a7804f06262de44b381a31d1a12d413a8bae87e3020c1da892501061824003816d076a08844b9934f009e0c4c4f681a307db09dc13a8a0084432e9c110896a876b05b40038083076a429c4fb43b5800e020c4fb8083076a27d4189808313da013c041827714010ed608c800701064d3c18989ed04ea06749d743ada7324a3407281990946065ca3083c6864b2d4c01b85411b450a962fa92ee844b16bc8e84133803a512a041c11906220c4c319862d010604cc112846b092a3f949f4839f100622cc2358b531b4632346f0821f251a03940cc8289878e128a112c313010628741898083143e11a400394a30266013c159822503de18443d1873f05720dd42ad87a70a62289c6548a24844b0c4c04180072946303c02741338106013c00383130266528c51189bd03f6303a099c13302db18cc9b441338626020c50e40a5863613e2041c6330232020c705804f0c3a029409989c302da2954302860d0f461ba468981fb0b02294a0b6c7911026205c003928f078215dc39784a114a6142479985a90de6295a099c0070c6604640418e0b251e013c0b68a5d138e04cc23f82250f4618342e5860514d615dc53481fb07da344a112c0070dd2344c0fd858114d104ce81e8469056618742fa86e90e7e1e1c68981330571073e0d1827482f71d8c38581a3044a497a0b6c0a5240a129c26e8109a4821842052c119000e18cc0528e0b021229c42538a5a821304643198e0b009e04242538e8b09de293a084c603009e0c6c00381190c66382c94782b30bea294423b8d8b0c3a1e8c3d086f50f0e1e648e582f50c7e08dc2c78e8114d9029602782b30c3a17d4003825b014a042440f8a710636180c7a787c11bd61e4c2798e711cae05f43d187ad097e1bd43c384c50e220bd40e7858b1aae0a1407b8d3e821318440278007014a09dc15981190f461ba468986331c16296c15289aa814b0acc40c881b14ba299c18d8f4f0f8237ac2788e57034206943d187ad02120eb40b64083809e0acc052817b0106046c144832506363d3c3e08deb09e2395c13b81a1034a1e8c3d6809702da20641d6c6f50e224b7417a945f1aad0c9651e8a6708d20a8453c82a588d2184482587a303de1cfc15c83750ab61e9c2988a81195229f2150c66325cd0a26041817b014a001c31981191c164a3c02782b30c3a0a24518861120964d443d181ef0ede1bd415082a50633297c17bc1fb13890a963198e0b054a298c005c53300161e9a152ca610c221eac3b3881d100e0c44318862d195216ac2338a410a0e0a941c7839d078e2d4c19285f3251a087c6f042a5800e4a3c318862d0ab617bc29a87c3250a126a150c2a914c636942b98a5e8513020c403811f0236029400386330232382c947804f05661874234861120964d443d181ef0dea1cfc3a78e6f05720dd42a3828906ee0dec15282a105ee14c42ad42f7855229d43238645062e13ac17a859109950aa63238f3128a50a9630881ef0f4617d412d860519521e6429381cf0ab6209c329865a85430c44319883114e6291c3d3855b0bda14d429b86cb20d20c94058928d043e00da144ca350f4e156c51c8531195228da041c17b014a18cc08c8e0b009e293c13b808314b509de27787c0810705ec05286110f5a1c443d186f5009e0acc82580490f42001c31981190106382c947861d26a220545178811149e04fc12d827503420694323831705ee0bd41a3810903960a14091868916ca192c3b4902f07e213b41d6843884eb18443d587671ba20896a118514830f1d9c667417b8c660464705800714a2001c31981191c160294947804f0566187452e84690c224d443d1873f0572412c099c37503de151c53487a70ab629b42988ca914d5029631981191c16001c0528a3309562942052c6330232382c25384b1145d020e08c8609000e18cc0418e0b1319020e0528083034618240038313037e02b617490e8814b201c041804f0566187408c86330c6218b4498892b09ae02b449a80a5125e04cc95d8531238e1e8c825873f03de0ae41ba855a826711a4935904b19521e8c0f789390e7e4e5c3d340a58faa11ac24a93e91c220e7c4968b530be632342998937014a24e2056d48d2095020e0038f2b023229443198e0a809f18cc08c8e0b0622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c7bd465388820dba284c007050104ee284813a8c1f025404d8f5a8bbb110c1b745c386220c1a2c8c4e3092d162e8e284948a8f416ca014525a6fe124a1c3c47f00960e1a289cef92671142621a8ef880a7014c10744f98af20a2227bc9932922156a279c059041d13b626f89c6898b185c30e8c08847b0744146823c88fb518c761817f1d5d092612485a288ef0c44125827c87fb0f84a61856d006a0ff4069822688a330e463c837f192110e629481fb0a991056839860a87ef180445641a98352482a1f9c4ab094e2c921d6d267155207e40fd8b0884df138451742218b620a8c0fc826e839f073c64a85b316b1073e2d885af167105565b08b590b5a3392057c5292315013e88085ed1c11001e02781cf02aa001c52c86331ee5001e0aa8311009e285430e800726aa088405783ad14ee3ccc4e643ad815e0554188804f142a1874003935504420eb40f790b0875b0554027800714de02bc53283ad06ea4acc2c08f1a875b055402783ad1496299423482210bf61e9c2ad8a7f0bda477c275849c875b08842fd8155009e001c1888a150c3a4d5405787890e820fca057c0af0ece1d140aa804f14ca001c53793550c6618c431683ad14ee0fdc3818271284e29fc2d58a4b0b023c6c15c8375085241a4289923508e213ac25143f782aa013c1d68a77015e1d145328469000e29bc9aa83f3149616ac53f87a70b020dd478d848087e70fcc08c804f02aa299441c883d0622001c53786330b023c6c15c83750f4e156c29a9069016211f46f043ad815e1d140aa804f14ca11a40038a6f0b5e4b9c5258453147502be0aa804f14ca11a41108311142a0acc30e81cf14f617ec057841514ed02be37786f904420554188804f142a0acc16381ef015e292c2d5800b14fd02be1f9811902aa013c41c883d062218cc2c083ad015e1e9c2ad8535043e41a40588de0815f0554027800714de160478d822114ca11a441c883d062228549aa837509021cfc3b183f71506141c3238317067a0cfc36480e9046e02bc13d43f382aa013c1888a1504420fcc3778b62882b20e441e85290b5e177452586071506141c323833d067e37021f9c007009e05549aa8a650e8a29bc42b8f1b04420c4450a82b30c3a49542298a4b0b5e160453b43b589de496a185c0f11c9505ee4958dad140905569d38439082a001c3198311039e0a2494783f304420c4c0df812d08ee11440aa8a09125e12cc0bd86e916c639240fd857f23b105ee0d1870b02f60ed20aac31104420fcc31981cf0512105421c8477000e0c4c0df812d08a20554185447d875a087a0aac4a5034601ec810811d02a911de4dd89211b5a270a228c451034611dc254811d1fad11de2c28a2e88a31614495443987e610540038633039e0a241108313274e10e42c28a30889715fc52f4439949e06fc09689310346047421c4415800e0c440e7822114ba18cc1448415141910e62568fd6882b294420a93a7126649c42568585146510569d38f2a87e70c4c50f86330626013c0e783f314520a2450e43f3800e0c4c1f984150b0a422220ac04f28850fce027831314520c4c188822114064e9c803927087db186c30e8b6a8443088400381cf062618cc2c289ed051227dc4fa89ef13e611a4252857f13f24b9c3a3873f0e221d8c1fb8a01274e191c6e68924851316142bf83ec82ef15fc4fc411582ee4a3408a803301ca0a221f6c46b0d5a127c79c838d28090c862fb92ee8443013c4ff41cf839e013c2bc8a64839f013c00382210af615e4188804f0626073c190880709ae20f449d8a3b07da29642348f1b07e61d8c1fb8a83250a19121fbc4d709de144a1f9c73f25ce15cc53b43ed8c6618c4316869886430c84259857914750c860d1832106920c5c3238579142a4ee454143b594124ee452d432189ae1c3c3b38e1b0a2a13ac3228579150508862bc8a6e839f15e4514408388d6020a0c3c3610a0e0f1a041c48f118a08846bd404f8106013c0c38b630de21eb40ae8007039e471c52884ab0c21073e041804f030e2d8c37887ad02ba019415980070c6618c40e7882520da3dfc3088a710c0a12dc53586c11265073e041804f030e2d8c37887ad238e05760418187009e001c18986330c6218b4190815d076a073c1f686ac87e324b42d7893487db0f6446241cf88d62d8c374870b100e202451884d7039e497c1f6892a839f20244038b630dde1d9c18b831b147a192427581cf105a145430293f30d8228da0e7c80908d612d4705848f039e24aa1dac04f01060c84003928f20c2061c5178b630de21eb490d857b14a905761908083009e001c1899335076a418450c8a1d0106013c0c38b630de21eb40038313266a0acc30e92550c6618b4356839704ca4a1c51185af0b52486c45a8c17182a14e40ae43ed918a35ec0ea848f06c249ec9e241e782c2079c0188473021e19449e643b5800e0c4c99a83210106013c31983b51fca28621dad06114390c860418187009e001c5b186f10f5a486c53580070af628ca13ac5f507ed061e0038311141a0c440038d3d0106013c0c38275094e282213ac3111dfe2822110c3612789061e1888313030e280a0eac46b1c1623149bf8361091d061e2358311000e020c02786330c6218b43fe87f9030e12d42588e0b091e249c502837504ca3f941c58a07141e4dfc0ea927b1421) (ReplayFast.packedGroup 6 0x1ee600d919c8f3b006c6f0479b8036408a3ccc01b270d196600d86588f1b006c8b1432d80360cb2223c01b088d1d6600d8e768e9b006c5a942c380360b0a398c01b23111bde00d8e548d9b006c6bb46ab80363562074c01b01d100de00d80368bc3006c8e24029a76600a2289c24b00de1912157c2af159911662d8918085e716bc2d48c3a85c71384516417b9f0e17346dd403f895e0bca014ca2f00520b8c51889ef14664e9c0bd4029945e0b8c0148a31146a00fc207c5b113ad00fe51d8ebd146500a61718029146a28c401f924f147500fe00d803f0b5228e47f0840f08b2116c20c85a50c8a09144b88bfa88b316a451c80070e65103e00d8fe10bc2191c32285a3286a066c14d8dc0869f096414d8646807f136401f42f19aaa161a171c4570051042e26c8a30807f01c49a88a3a805335140148f41021630cc5e88c31186e00fc61d8ac30b521364171403f981630cc26c88bd0c8e191418b819b00de0a6c0f58c35274e260c4ca81a3007d0b8e038878924921d620f5c01b1b6504d614d861f03d60514684410b80523d040858c41188a136c2d7813518920b8c2bc8c4685c72f4c60683ef0b5e136c03893a7130a191427f8c4303461ecc70688a10e9a0bc4955413597a6191403782370c8e0c5c09a82b3170d04d60388f52821700a47a0810b05c604d49008c52826b0e042d784e10e6204d42bc8c6a85c70e042d784e1030a191c322831700de0b8c1a783810b5e363c2a88acb03f62e3a1a7c2370eda4ccc36489ee85c72f545ed84691b1e1dd43a2848723fe0b945b3811d12ed042e628846909c21e645ec8c1118a2191c322831709d601bc11b810b0b9e0bd437c93a71a421d9c4c4903b18b1042e32284eb0c8e0c5c5ec846900e20b8c08582f50a4e1be42d0875527510b8e1598b8c80df169403785a2805300a4516418580361914323819b0c3e14e46aa945328ce47e40a284031caa15c467e82d5004652643188db082171e3435586f707d60bd411b85a4805335140148c51188231542d7845900e2348462784a721dd00a67a0807109b6103c2d780290216312462583ef0f3a1d5432284eb09961734994410b8c8a13ac2d7834f0c8a13ac26d807118e234d46908c5c8053103c2d784db05c63d04038810b189618a437d8185188e19146aa864728a613ac1f58317046e00a42ed82f4830b01c497f410b881e0e8430f83810d9a157429c86451aaa191ca1c91f9028a066c01982d502f23994a498d7f1cb2367c21a813f0216061428946cd881e3d041c085af09b601c43c4877123b6363c2e58c6d0d9a348462d440f85c63d046228469081e1e666328791a40a477a207cc6708d2136c3c8840f18c619146aa864709d60fac18b84cb23ca36da207c4db0c0a103c3cc47919e321e42207c46909b649ac3d1873f0e9e0ae4207920509951e660388bb10f23348462c42e397b22f7c5ea8bd3070216bc17192b28eb34ae45c24731a40a0d3a179cf7120790b8e6908bd6828b1774322413580e251fa06fc39f23f6125206ecc4b187a319a067c5f3014f006c39840718c3628c2037c53f287100fe932851a8053186c8ee4027871a4d7a00bc0f5002d006e00d91ff004e0b8c00d4025823a20b200dc807004a006c1708026804b4a1c22e80288037117406e80cf004a006c01f813f250e3e9201fd287007e1f42032c2291a1d00a6410883923aa204c26e90610fe1009e013802900ca01bc0388eef0f9a3c42038c07100ca08b43c840718052019403891050f9a44e2014c029026a029a013c027100e006c3ac820e814f201c0a28029014e01bc013879b0f320bcc06f479b828a0194038806f163e3adc0a981491d6608a475a47999ad6160c1744791828a019403887910296445411591388f2301c4823822b20a105160a280290b0a1f723acc5830289057604d80972065051601482e9014d01ce2ff91f680cb0194039886081bf01bc7cf8eb1028a3a52039c585109d0196053860905d200a63cd8799014e0b94448802910c2211c42c885b2436181429487a10f721d6493788490c3a0acc3838467251100a605382e5107200a4013801b0f36083c03287ff01be01cc038921b0f461eb43a787110f22128446292890e5e13ac47284670be223dc16f84d909960c5c1f58d791722244443b926f02ba09e42d082588f2300a430287b90f821fc2014c79b0f32029c172806500522434447891528e251b42d885af0f2221f446d87a302ba1ba48e992b90eb249bc45247cd80e201bc11782291df51f0640380a70eb249bc172852903f61f042a585af08a6237c47a88988f831ddc3b986f10f524ae490d88a88f731174403479b8b02201a3c8c0730c22362c48c84a1118a13fc3c888e88f3315ec4034791894e20823afc61b281d1d6e2948bba8eb301cc42684a0817f02fc03f46cd8b5e3792097c5af0a52324a053c0a7025e2ad403988c5007d04be09780a70fb611d401f412f80de04bc08c816308ea4752097d1ff014e11d4097803f0fd104be73684eb00e61cbc23a941f104213fc01f807300e2009400d812f0fd6403c7f486cd0fce15847c540a780de029c06e80cf1b091d1e78589011e211c3629493888de708bc77d46cd80e601c42b846b78536078a357d1b5059217542ed8e1c8d33189c78a467d867e51a2339c0510119198e4bc898a8cb7)) (q (ReplayFast.packedGroup 6 0x1002631d47928ee335246cc61727210ece21a83b290f7318c6328cb090db236443d886c98cb0dec1bf8c9498c70df41bf8c7c932f16c44cb44dd89ba24ba62ec3cd21c9316e2fb918c98b324bc26c893098af389c2a344018802169a62ac61b1bd931461b5849e989732941bd8c8a988b0df41bf8c76988722c41b388268a7714ec2b84c3b8956042c61d47998c4214e480f8799006d310631085391b4530f69e8937c98773d7c4d24c3980660e9a61bc8df0ab5308e9a08b0a982f14dc2ad4c1589ce10a2608c4e3244d303e8a1814b20a5303677b83cb1de9302ea2994270b0d1bce3798e3125623bba379d1390de64412603c05f074d2ffe8fb8d4897cf2f9c77d4bfba2fa45ec1e68f0897cf45441e6915497bf034c07181bc97b70f441e78d4b045e44925ecc10101210dce2f7837297a717dc71d48e9a7960b6a361c6c30469042e49784b702151e763ce88e897632ec46f14bd1a04a20725dec4df09b629725d8c8d70732139c9f4906900b2006c5de8d3a908b211451f40a99e9a02a25cfca0709b6282a5c7c9f509b227ca5bcc9c509b2270a412c82514a52dce46b8de31c12049c094879c96cf0acc61145498c1a1e8c3d2876f0a912d962eb848696c3378c1cc8bbd040e006a13fc0a1013a09fa422c5ab10892d4e2d58be686070c0c3234b4f93e2136c4fa424786220b04123922b26ca004a5a2c37506412cfe25784b514a125ae2d685ab12a9259e4b384a712d5116622c8e7c95cb2b4c3af8ae4966b0d2c0a6823495ef14c46d1497fa00e393c4bf4abb81a6078c13c4a87950e2afc0fc8af68d6716b455d417b8b6613841bd817a84031acc1004b2ba49627ba593c02918992c962d589d89407280c52048df8a62237a35bc5fb282d19e62e48678827b030c09e468d82061a32307c0970c1d0c0e18186b6964711b49ae4b218bf642da584c2871e8d2b8630c8dce8d83180436045498bee1522566c06725b51e6e311879a959717d4a2d440b80d6102a561c6171f211d8626b8760957713745d84ab586264f4a3efc6190fbd19e631286788d170544345413d818204f2556c0f729810a3e94f8d0883af0a3c0eb4aab8c3a42c21f9c3f316552aa62d48b3492fb13844be4a9f83221b3254eca23126a068c53443f396460fcc2588b3e95130df463d499186fe0df44c849a5895612dc4d24a6b86fe0df45f14359811248d41ac84a2944b135c52f4949896212dc4a44a1194c6136c5244a0389ae290a459c8b314a926ee52b84e1149123be18988ef11f926d665a84a719b522a6a5288a889db13b44e049ab9906294a4d4cf4524ee309a4cfd31b26cd0cb6187832c926724cc4e1499d81f609f24c5c98b164216ac594498b8b5a16cc61d498981fa09f2401c6011005260e52f84db148905ee0bd85d38ba612024bcc21328b125de188897391de09e209bc13705bd25c67bb827892cb00dc3ce905a926f11cca03485987222162499c4e1138124662ab854690b314c41cf88589203240424e49158bfe1884a1249118336142a486cf770b4524060cd93a291ef2d442538b2e91e716ac4fe48efa39209f2474c74d1b452396235849091bf14d40d448db88b6112407448cb81aa03940e048bd867e141432448b59bd61eb438887a30dea0c6c73893e71aad22ce2708a46915b16ac1f79206915326a4253899c914b16bca0e48a1857642fc16f48999eee3c3c13c48919b522b82447c16102ca220e02890ce90fb4d24551487781a2035428548618626432a42ec33f067a2142248c6010be618ac248485b935e00da42cc6010bc21ee2428c44d08c203a2427c33d01d1213602b828090930cdc19c80e8908f17c4251449789ce125c248848f071a504224bc4e708da1784a08839b092d13ce13c84f304f921163af8a4e907312bc255896485c712ac171482d8c06135c2778b9e904f4adc1d288b0864b1884192482589b2297a410cd131c6e355a40fc6170cc9204e19980e890230f04462480986224c8a3ccc4710fa909be171826f18610cb619687988a27386c18b819d253111661ba88b0881f10dc94142fd805228f2012c4af0049042e0858a2e85e701847074029a76600a2144c5f7207d01be0378646805300a41798a350af2348414487f905fa1fe403889ef145a26fc2d781fb21610bf60388b6717a22ab42d78f328513139c14442f39a8a04d651d880910260bcc188840f1012204c17983110c6600a409a86011196262459385b30b5a30dc63286d108d6191c70582fd0b0e3774a0842f38052187c1fb881108b2144c17948118052187c1fb8c370b6616ac593851318c92026014861f146a204c404881108b1202630f85af101228b240bc3750232383a409ca3513de51c44df4811862a0fda404c00707ed04d66908a3b143228cc8a78dfa80df04d40374807847227f2401c46b0fa91ffe2f084908ff328cc26f8a2c8fef034c8fe41bb81aa03940dd47f19d661fc4864814b20711fc67598ed28fd71fac54f4179a7b651a40bc47eb83fa2a223f4d2111fed1f9e92c8b8e8b17437c21c401b8036162a32dc01b0cb5151e00d85468a4b006c29241d580360752192c01b06491f9600d92308fbb006c79a47db8036396a360c01b0d8104e600d81388faf006c665453b803614ea3eac01b0fad02a600d80a88fa3006c8e647cd8036390a3e0c01b2941) (q (ReplayFast.packedGroup 6 0x25eea2a8a0092a724cc69a48f787020df459348599dca0f3488d4845969e4bda421c3810aa120e66d78ba48f9f13b469a47cb8e660dc23c7cf5f28e24c423acc4fb14f11b7ea3889d08d6b311462546a39a7a2b4232ad4a9132e529a2e9c5af0b6627820d8c62103610dee2b68846850b1384255837b050913ee2b9800a874711cc9d142f985be26947e741b199421e9c48a81b88017002c2c081b08407160410142e388d61492142c5f5050a1e8c30585c919550a1639f85d282170ce419b8758802b331413c400b8216001c1d182f9001625c4304828505d249340038281013a1f840b480150ab60b8c32a4015800e25c427d80148d070cec45046558bfe156c02d854689f74f4413c42e3957635ba085c10b05f235dc3048b3f0b0247ac35a86a2821735dc17c85810bea19546a98953276e042c30c84fb05c61a0c9d885cf0c0a0c5c7b0883912f639e45f846558caa17d43088c710d451ad647b86548d474d4430d861914c51956597898b0c221e8c592873f0b5a05ec52442f98b020be227dcc5f263a0d5e2fa860d18e24ca2171c5f50c1a4ca43d289bb05c6211217cc28511be156c35191ed23e20be40af4355934a0b7a0a2c5f3028a1682199c7cb19b63baa142c5810509079e17081b703cd0a166a2804483db12c40f6420388d60e44a0341ed896e26c20dcc39f07221e720d8cd7b118a4f1446f83910ab503fe1998350808b01146bb80ff0ae60a1207fc045037203fc235857317fe0454319835306664e8a07fc1b91aee01140d890d1256e22c4101812b005603fa0d8c4e3061e0ca459b8353036233e447189af21b906e602284fb03da1b7a039cb510962262a022c355062609e40228d770c120d5c4c681b906261e3c1d18ab527a2022403941b986260a04194835103720d4a1abc31305021f845528db3186d0d563048d77008a1cdc2fa835723d6329c4c68b8b07e62f5c17082b311be3d8418b83550366156c68d8db286af35dc0228d5303da263c7af8c3b04dd07b617081ec83d30b8479b40458ae6011207fd40b0a624dec43f885901fe07a20f6c1b7111d07a615e81ec81ff4a443e7825703d20b7a022c0451aee03fc142c843050a0d5c18982791e9636c460b93d086af0b84189828117fe2ad49568c16850b0c4c552820281ff011407f82850caa2ffc65a83568cab0114101828581fe011414284fb008a1b7c28fc4e301050a1619a8655010503fe17080451aee0a145e28cb5231e0cd47a6861f0bfe0b8435a8da106a6367428f846b01fe513c67e4bc585c2011465a8bc49b43193412a4cb58c66045623581151c152f16170828517fe2f141a94bffa44a1aea5e2c285008a0ccc36fc46b27451ad6311830f06522cdc1a982ad83222ffa142c2e1008a080e868846b022b0b5ca0340f186524f42022c1151aee2f14022831304f20a1410180f0850b0b84078c3a3156a2f7c12c40459aee2f14078804504070e8c9e685ef057e156c27b91ed02c503c617080459aee0e8c12b83430f7e04b42a2910b293e000c7f18ffd201201140e5828501e20ab437086df0d6a4c5c10191211b412f1639b8843861e0ca415d897105bd1cde71a832905760ae63e782de822b0ae46bb85ff0ab6179c2f785370e6e04541898279244e4f442918352822b17fc15c855b0bde179c2f68f3b0572156c2f7873705c204b4421821f251a140408a484385723b84096855b0a6a14dc3df84630122018c01b8feb10da3b2c4214aa585c238ba15cc4631ade4a5c6bb8ee118be1a8c1ba8bc50572322455281b702c12f166bb8ee118be0dd417082b919122a965e286050c161e8c39f8aa4978b4aec65a8eff17890ae63018deb0f461cfc15c4db3931a1a8c17081629aef14cc6bb87a69b630c4c140926306ad36b619482de9b5716cc7af4d9fa55a4a5a592cb2513c9361625584809aef4b542d0432f865e191a699cf5f140120e641c8baa837317fc8e7831324c606c40dc834d0ab634cc2f783089ad70c5c3644d5d973212c45c24aa5927a28049578a5a87a72a941e94d598c660a02642c61b14cd320e82b80ff02c1174e2e98786966309e465180d304b126967bb93928573320c6428b2f05722cc42d58b4c931f269462684af131d354e4c584ab165d35268f18e009a8312ac15c4d3d8b5e16c45454d358c06185c6c593290f462b4497b85af15152b4654985b315a1033e31080ce9a1f0e8c12b4d098ad21cba67ed10b0de626da3b5c53f0ed61692674ccf90939336e3e58ef704523c3266ac8510b0d334630f8539243215c2667c3ff01d1332e9b281728dfb484437e4c99a37a3262662c61f1e420d3a59fcb3f295532e653284db149532c60fc8c5a825f0e040974ca58b02119264acbdf06a5321659785b30b5a0ae46424a25944a29a2009c24b0025037643d80dc992717dc6a94c91a522191a0cbd28d032e066432447d78fae1272645cd5d20d1320e2fa8dbb0c1631c64dd89070f4a2112085c2e302152cee59d8c708ed750e4201864901ca1daa640c5cb18b531f6294856480df01bc3224c7993b613644ee4b338b5e16c45994c779452068c5374c71992e16cc5ad4c6d8c2e186c6684b198b5e16c458c4c6b8bee51fa009d22b233e004a634c0e304a6467a633c4e70e6531962d98a448ba317242e84c5d9db2317487143738be20dca200c53f1902) (ReplayFast.packedGroup 6 0xd47f6476b8416090a37fc5b119611b8e1ba854c847b4d6c11e45d3895612c452845d18a8a171a2e6d41b22d5144e9a289c68a07277426b89de88bf08dc2d1445986fe35021f8ce2d21021db21abd0c11ae90cfe00a813583de0bba00ac4fb002a2914054c0a907e204d419f801509f64c5422c433f802a13ec8688119126d04d609a80a9002a13ec1ab9315067e11665348a5f0c364d4499484b10c0a28d44088a72867f0cfc1f8801509f618244158953000e14bc22c852f1e9a19f40c28cd487e313ec00a89f886af02a427d82430c4218047148007062a0aec22e8c42850b001c71440a986ae02a4142801509f6265a1abc0a9002a13ec4d583f11ebe48fc1ab801509f629d42e68a7887e302a409ac01509f616ac53a40a9815204d4142c01509f626ac5348a53094e4d4430d8a5e826b02a427d801513563d7c4158a5314f20a1409a845f146902a627d833f0152174c00384fb048600544fc8a6914a6129c30887a30dea14bc50782b307e229e43238f4d062e1b8c3b540a9867e005427d89f912a6001c29780a908b3283c53c83f1a82641c219fc24309f6005451142a9800e0c5213acb31050104d645e86450c8e140c427401584ea0aa400a83f108b1005609a85a91492005409a8976802b04d41548275002a0cfc1f8d47109da2a7a19fcb6926222e6430e932926a218145428b9c802b09d4300813509f616a41f8833f06e2326c235800700290cfe1f8813509f61824526880f1e9a191c19f85d119a9116609a89f087e316c42d483f085530aa409a8d2114990aa613a81350552180c22c8a48855304d42c4824313e21524a2a852f055109d609a851323d61bfc4f88a490c3216a4190935128e209d423f8ace8dff1e44289813523d6290c5268a3f094e184432287ab09d61bfa3c8c5890a2647ac3c845139072144c6908c888a2720e409a851327622932289c1350a2629242d48933064120e628981351072189c54d8ba490733d7c2d48a488a2704d42898907147d144e09a88390a2625de297854992ee27c2289c5130a9224ce50389f1147e187413a847f26a1144e28980a9917a3f8405448398b121e4609a8f5f0b621e4429789d88f233d7c2d883f1826a090c154cd8b0f5a1c443d186e91436281c4f88d57277241c4a358d1301ee351a09ac135276604d415483f1169e515426d89dd0c0213546ea43f1907224ca154c2a9154a16bc69942a9936216bc7af94710a920e0456e41358b5e0aa409a8791155e136c5cf8bbd085628443068e7d0a560fc2557c791026a2a962d78a9e8f231e4426d84e1149d1e4609a85af28e215241c089c28b9b17342fa850d0f220ee209ac2a9048613ec4fe8b71155e2acc5a785af0c120c84994837d026a20445524ab3974a0c841c089f2855316bc15494711566136c4e24ab38b5e0aa4a38854907022a7c4e147b98a721ee2154cb4f155e16bc2fa89eb0c3a4ca431485cf0df60aa45524aaf8b5e2d3c6994aa58c0a27ea54fc549102e09d24d8c5af174a3d7c4d88548951708dc9e3476b8ed6168a2a4c5f50a92172c2e4903e950b3574253881117290896258822494070a6c2d148f391e62e6a422c37d0ea1174632288451aa908962d7822506fa17424bbd45513b1223e1be8c468cc3198445841e7836e079c447495398ca278249bc98304eb09d42e485d51efd23de2a288f692032ef450148ad806624da236c60118cd009e2368026908b110c06547cb88ea4fb23c7c61911591d66235890081a303444bb42a1894e0a8236fc3cd1cc1090e6a2824287e31e8c3d083751641090e12183f10f9629344e785af28e1144e2d78a4c87e3090c3ac43ef89c22112121c3ef0f961b7c27d88fd252e08dc4a9824307e21e3c2d78aa513810fc66c587ab0ece1e8c37a93151ebe29a41f88a0f14be12d428986c88487090c1948b372532489454f495387de2a2c4a9878f9ebe1e3c276495395162a1436f92970fc21f2c2d485af138251ac5f486df05c2254a552d46b140d2a2e54283ef1b161e8c37a84fb262a3d7c4cb84fb0f961b7c94b87e105c223f411b8f4b12a60c5c3648ab2950b1b7c4ddc2e106523d2a4cbd1bb14e921162d7930287df1f2c36f929713762a1454583ef154a1804422899713812a96301892d154a12bc08e8025226207ec5574aa597c651ac56743ef95161b7c3e59297150a1f846c587a5062617d42d78aa50c0221147148997258a2b9466383ef13892a962d78a9ba8e224cc7af4a8b8dbe1f2c94b89bb150a13ec5458601108a265c4e44a8ba3b241b45074a8586522cdc94c92370322007c0b949bba52e1f840db8cbd02bd26c61c08bae8f971f2c5004997862623f494b8e291e0a1f846118bca8f971b7c3e589b12622265a4d8c31311fa4a5c3f089b11c524bcc5e58af5161608a44dc49b1974a265e9b889f092a74a5c47e8f4b1f1a31d407d87311eee15aca1a48458c4230423e5c4fb13f11b7e27d89970dbe1f2c59d945528e22a6a3e7c67919024ca23e5ca010dbf265c27d8953108a1b7c9bb87cf13b216bc3c746df89c64ddc30089b1151651ac58787cb0dbd26c69bb89b70b5e4ddc36f4845932e26c46c587a30c2e21124d8cafb0b5e1b7c5424953932e13ec4a989b126ee1b7c2d789d8936320e46c587a30c2e4bdc4e8499789f629e427d89e10c06185c63289832651)))) (q (q (ReplayFast.packedGroup 6 0x450c38289a30ad244f411f8ef307a219d40148bad131a046401d8df51bee37e44a98ab5249a0b740ce8193283234345c583411d06060c3398c751406515a382d143008e47fc4c6803b12a60b6c16e83310d5650da33ac569186e011c55a89928ce74a3c92a82b105b5164e3398ef28ad32ad4023949087af4cc4a478f6e847f00ec3394047807615a402386a718424de2023c3d70b2645041e4913d06ba11d40a986ad047e3dbc0238411070a1c5438f87210ce20944998913f07be3bca2c9d1430ad200ec21d846507ae0dbc8fc848f047e3dbc89f83c9227a054c1f48ef3228e4cc421a86670e42488a1ebc3e30ad200ec1eb913f2286017c0a9939f0c9a1f448a08abd1ede0b9c0468ef28ad300ec6fa8df9081a1d94211839300be122c1cc8f6f07ee001c6ba808d08ab43f40a98ef3226631d413383d2886f347484842e7879e0d7c21692b52661054e0a98c0f1de5054e1f48152830740443c84153827e024401dd1472286054c89e913305160404779806701fa3dbc01d80950206433407583d10fc6199c1739145086e060c3b442e7820203f47b78103219a054c89e8ef300760f443f1866722660a2c0808ef300ce03f47b780950206433407582e70b250e76182912e85cf03f47b78103219a0e743348675019a37d46fc8435086244fc8a0836923f2103422a82e71c423fa424c85690d261f921cec39d0cd1054e899828b02023bcc03380fd1ede00ec04a8103219a03ac0a9913f086a450c1e787e30cce164e3b4851182fe414a1cec6752266164c87e4153a2660a2c0808ef301fa3dbc01d8095020643346fa8df92286054c2889053073a10c48f19140873b05fc1b080eb019a2b340e18c75020a1c141ce451182023bcc08190cd2286054c899828b00ce03f47b7809501d6451428884370306253239ad2e31a851c4e0fb93a08d9f45646a14351953e0d42214cf4d01d108f65958a2e822f06ec367865b022d05d60a183d282e3084c04440bd8c561884311840d04b602f47828175040a156413993d108524e3c1f5923519e633d49768bcf152a2f2c5588cf1086a011c589817082eb18b42f3855b08460a0205ec62d04f218b413e85590c3e103412d8713253a33cc8f48089179e2a545db8cc719de02f41ae8d2502ea2c2c39a859504791c4e12d929d19e6022454a8bb717962b1c663817d01ee33c405e859508620a3458546af8e2616922fcc5f90d5d26c639993f10c691a663a28b648753047434c83a8931717d42c085731846262c993470d95aa2e840fb8b388e031814386921a8cef0084a264353813219da183cb371c6a0934194830f060e19641a945c5852e10dc380863b0b890c1e1878e35049e0aec6aa83071b59100e29985a1291203144d880d508b6100a4d8c621061e4b64a4480c505763bf44d880e50832100a4d8c53313623052577d44515de2f049ac8b0695df2bbc5e08b589897066c37b49658bfe2592623c62925264ca247ac6e90e7e0b242ed92e884d70a8c135440f863623d4052907128aa1ec46bc925d01ee060c148840e988b0c5c40446d98576170a135c1f704d61b646d44b8d8bee17ec5c64c439dc630ee88883cf2229165e2d5859697c322c44c748479726344c5f044f58c42315a138cc150c8e16042b98e210bfe17c42f5884709ea509c1388c390935308e3068d8b184530e68fa93ee908f16042b98e210886211a611c60518dd3056062907c87eb0c4412583f498234fec5ba4b7d840e081401b4b1b99e647b42ad499d933a4a62584c5730b02388255fc28704523f220e4c1c9161208a4a42496792ce2afc5be81f7163521de43b84a096832d049398ba897ff0184568c05b05011fae56887ea97f3180c9944a8b8bb22a2c740478f89b61e3a2c5c58b257119ee0fe867a97e317ec7d84bd783fa0acc5fc470589324842141c7a30e9e17320a7c7051f3e0a0c950814f1d610a0e7cf82831d292f167839175079a45ca5a8cbdb16a20f2c7854bbd803e30e25d3d20f08052e7e68b8280973331a40b9935296e317842494b5199b6444259fcf851d120f347c14b3b80ce01b478b4b31a0ca051c1e6906690b3216488c400b9bc6002a219d13f08664512146c06b03a307441468d3e964b1b341404b219eee089c0698972860f3ddc9e58306933b0c4c4ce4b178a6e08142ad46a985ae1aa24cec99d12e52c3e15d854695f70afc80141e7836e079a330c52d15c10e760308036871f0e3c1ce874c85970b2c2a841e78cc2079a452c5f711492b9630b861d162d2b460fd81f915f113360fd84cc92a307ec8c8494193fa07ec4a041d588d649ec0ea487d90fa4d240fc8afe928327f40fe8a96927f250449f81fb12a12ad615f82da956706549ff84a2955f0b5c5914aa5a41e102254fc27d0502077407844e186fe2e52097c5f709c204ba54dc94f074a124a543c5b103fa316a447c53f035111462a284510702223a542cf2104f1004e188801294230aec19d8dc493b334ec60a49b18b46093466785a0928307f44a049778bee38aa25fc4bf2599259e2a28a868f7318843dc495382ca19cc0b049379906058a499c1952745241e13284e7010522f66888992909f007401783a7281120e632386450336236a407d19113f90bee05082fa8f231db43f246d18da2168c1278036895f259c25784b5174d1b7e36f8e6a8edb) (q (ReplayFast.packedGroup 6 0xf603f914106ba10440238fe908fe012c01c8389020e054c0fa81f3024a1a4437285688073011c7f4810700d211fc03f914106ba012c04d81530e3a1c5438d86e50c960fec09281f10ad1004601c905300fe450489f80550d2a16e4965803d228a131c8488009219a06440c680471fd2041c03f9141085a026c0a9928d228608ec89e92ad002244cc1858f6e807b44fc03f914106be10b4829803900820eec02a86950b720fe429692cb0d3619ac12883c9007a011c7f4810700da026c01d8df31bee451c8a985bb0abe16342db84c921fa012432781cd0156130484840ab80da01fc8a0809b008e3fa4083835f0092193c0e38009219a065421685b907f21624045913b031616f41a1832305d64a32045c30527a1015682980471fd2054c5744041808e3fa40a98727243e2ba201ed053227e01fc8a080471fd2054c779803d0082015412840419de644fc1e791428073011c7f4905300fe450489f842d02a61034020913d08223dbc3f08ef322b6012c01c80558e4e1cac90f8671017e1a92020c40d227e0024866803b255a3dbc0208ef307ca1284021c5211841010603f914102a60b9c8a140098ce6002482980471fd2041c03f9141085e026c0a981c3226500468a3829705220e7489d400980fe45040048431228d00268a38011227606048a1807f2282026c0238fe9052e002489e80411ede010c07780550cea019c0554055808e3fa40208f6f01de004489d82970302450c03f91410136015477980672612354482940558792011c004913d033a00ec02a8161011502ae94087e280830024956913c8013004489d82970302450c03f91410136011c7f4815308fe010477980b7001202ac7b780f3027201fc8a0835d008e3fa40258153070a1c6c1fd81228157104405540b780fe450404d9143002244ec0c0829700823bcc0238fe9016e03cc7b780ef0822520c99d40f387923aea05bc07f2282026c8a180112276060414b80411de603cc07780b681e701fc8a0809b03020a5c0208ef306ba011c7f4847f00964c2438c823f0709010603383d101e64a040204011a286451401d819b087e1bdc8978121227a0044779806707a203cc020932f228e14441a94011a28e04848a2819b007610fc37b807f228244bc2ca913d008e3fa48998cf321fa072c72082610da63dbc31c8011027310343f041218cea45140cd803b087e1bdc897807f2282026c0238fe902a603cc8a38291221a414a08bc7b7155a1b72076cebb1edd01fe03f94291edd01fe8a180471fd2054c03f90cd0876478c89e847f20a6041c055840d019501fe0908ef302a6450c03f913f079e4cc433687490cd21c5c3338721008e3fa48f1913d08fe0d6c91183b709760e1c21a870080ff0fac090807f228a065401d813908863bcc8a180a3008e0da40769091246a33e40b9928d003e044c1268163065a045a076c0ed008e3fa4345816f02ca44f2090d143008e3fa40a98df502ae0da41d9913d08fe0f7c8f3905307ae42440908df087af48d429c865907ae168c12689a687af38840518031003e044c3cc9234876700ec1ed415782ae44fc8a19053008e3fa40ce81531be637dc1ad83cb04760ecc9118435228d0ece23f80430e461c9c38b8749070a12e426f84130a2d08ee97e9221285901fe77980ed00fd02de6978f6e80ff45048a180471fd23bcc01e8153007610ec05b823b08ca0f2403f86670e420f8c01d9143227a50b469b913e8477011c7f4803d02a6103420d84171ede44f41e883b2816f3bcc03c850d2286011c7f4803d02a644f41e8847f128901e6779823b21fa054c01d8457226631d48a380f5051601e433786e5261a0aac7b7825b016d08ee1f18047007601842ac844f08ae08ec1d081331b221ffa11dc42108ca138c1d0416f808e3fa40218153076610348fc41658792110471080470076105c232857321a20e820abd1e3227904860ab8688808f011c829411188ae0052023c121227e37d46fc80470066043c088843d1a71011e0b7913d228600ec02383c907a2164a023c16f008e08ec84883d702ca3bcc02888b102610596866816f227a450c023850d02a601d402081650cda1ac490e86a11edd0f5e11d90912286011c28681530076347434e921f0e9619b425c847507ae1a3c77943d782a60f5a11dccbb2286048489f816f227a011c28681530076433411d8ef302ca01043368749097211d4096423b80a208ea020c0410fc50486023812102de22c2090c12108ae011a090c03b19463dbc1d580470a1a054c82984370866148486681211b264242090c121243910de8a1816f227a0f2c023850d02a600e4393921f0e92347425e9091002a04344c9416f82de44fc8a191ed1de60f3c8f68ef3255a3dbc02f81532662199c33692d70e921a0423a8131021a10dc8294681a286011c2868153097105be023845723e2017c0b74675a3da3bca339d147051644ca1d9d33101da1a02023c6730076011c20d8ca2808f011c1d983e91de50ece1d98f6e8ad344cc8a3828b26190ece2b4913d008e0f7489f835b0792054c99886670e420ecc8a34673a28215a489e80470792054c82983dd07d2450c89f8ef300820944393872b243e19c468e87e3212232ec866423f881a10443f08f6e808f011c8a191ff0ad244f411f8ef307a219cc46188cd094e2322339c04723fe) (ReplayFast.packedGroup 6 0x104c2b988d7082a22dc45c83b316ce222220ace850822104c2b988d70b021fd43fe809d0852294447588531186181413584b1082a21c4216c1ef0a1110a61598469195220c2209c57f10791046066850719490fee31492550de20acc1668ab903ee2c521fcc03d23b2527c0fc829c87273f641c9940a83bf077c0ee8ccb24750f9686f8d8e821f19dc1e2846b025600ac08786930f3631041f1c251187a4f3a1d3cad1074d0f7e059800704f10f6e33b805f0fad0f5e3298bec87774a3c62d43b797ce30341e883cf22990ece742889687532abc645439d8a0e1af21c4c2291dd10e1e32091b71c1d0e161bf83a886e718a464986f112d10db608e85f886bf344c506435b8f7a27f21a9cd4b0e8d0cb62948a868647141c33e842884c31634934423989ce2abc5d883991915050615181f90d9d042e39a8b90815f24ac08580af0bfa15142bc895d1242082c49f8d2112c2197430b860715ea050422b89551e720e841be8ee917b6449a0a0c95d0a8a10f48f783c712b2115c458836b0caa255c158846912ed02be27284e313222554a4f895712b209843a18773015e15e44ae410b8282248449581fb0a8a0c8c1d08991025a15e40858fdd15ce1db480e8ea3079e1b2c80c410b8af224ac0fd832313224aec21c858b0eee249c3788311058e0ac48ff823902164982191c9210bfa13946ea8927125e07ec68986ef0e8a1bb43b9837f0ea210e42a686270bae121c2bc92ba861707ec1668bbb0d321bba173c5fb155618a40f786fb27ca09e2160c5a917f1013e02784fa855f16bc26f8f32853f12cc2568a50853b270c08e89b8853331141a44297a4a216c433d429183262aca138c539111d010e081804284df136434b426189b24fda0b2c8d702c909461b484411b721eea0bdc4ab02f509362fb9200847f11c4628423b91621d6211cc2d11349087e2fa8c468427006451a41f3858213ca0f8cd1102e507ae2db905483cf0c5c36c41458bfe187c299814483a327f430c91a4838f4d3c9944199a84e08dc6b58646831b16bc2fc416f82464dca0b2c4e716c1058e0fd82a31daa1b0a0abc2e911d104967898484824325fc4f640ef9c1213ea054c40d015102e630d93508143139c27c409f89ca3752022d3d112e5006604f85810ae6011400c84570bfe118c0c086cb0aaa008c05a8e2102e250dc82d409f80321282022ccf300322c6c2b98581030217b424d402d8ab20dcc5be4019805a13fc04f80190a3a049422b80b90afe00b402284ff013e17fc8e789ff0ae629ec231850109fa03a453f80a1142a08e44f340a1a70a14b42cc877f0f0a49243bc86fb142a2a0c6898b630d923d0c0f78119062e08547058d0f053d027e22b8125008a15cc27f8c5f0afe02e404f80a10ab222c40cc88b108ba15fc0ab916101de0ba2050c0b9008a115c092939b0ae615fc22e809f0bfe13f4231851d03a247d427d818101420c5409082e9264203ba090cf1d2346469c88f91ab02c60f3c157870c8143117446f409f9b021cbc58d404588c613f428084570bfe1474090402d88ae04949cd85ff003a02740668581011a00b4003817123e900b609284570afe13fc2c0804517a2007462f802d013e15cc10484fb122e247c470891b112622ec2fd8164808b033405088ef003a00b41048045107902e605c80db01ae033400e802d08ae04942ff857f09fe15cc28e816f0242082427d416f922e247c2db891a81df15cc2c0816f115a237c27b8b1b02bd02e605c818d038e00660b78463089e115c092939b0a3a074407784fb0ab233cc4588f3d0032053c62c893d1ebe25ac49c41d18bfe179c0448b1b0336084c09087be831b15cc28e857f14f605bc0928f97031907362db8a7e839727f42db8bc682af06045ae86ca81731474227846308ae17fc05c85010243001c4d886f712e502e62c0851d089e15cc23184570bfe055c07188ad02e6048405c88df1635048614e829913624bec15440b98172048418a8635042626c2090c2bb0241055e231844f02ad071e2828f4d03d506662c08a3b04de262a0c0c6cb23e206020c6ca7f0b6e2a0a0c5c31525b106061b6855a82df15cc227845d0a42304a0b2c5b70a5a181c2d5878f0cca2b8418b831b046e4bec5fe4163a306447c1178f1c824b115c09241578a0203a20a9c4350ac2431a09cc5b30f11049629986210bfe15cc2c08d490ab6509c7008e21286a118c1b7930b0be61bdc138412383de0052090c84905bd00f649f803c820f009c42d40f3834a4f82077c5ff244d03b617081e6817f11a414140b78c0222c495b846b04ca0e343dc851e81573d3441c407f8bda155c24a407989ca3f52036d4151e3901a65738b9e80ab415415990751e3e208418d85b70b7e1bac0be82a703a1012618d87b0808f14a437f404187a247c4887403d92b625b40fb894a8077139400a40399dae203a00cc2e10fb9004606b8199043e00da004c00907ba0042004c0191de6002489e803907a2450a01cc153008e00247078fe9227a450c23f89850032058a004c019002200ec00480790d4d002601d801129023dbc21e8009219a011c2068039009a115400cd1ed003100e673a90d10d7500668299143227a00441ef803b099243f407680471fd2041c034847f00fe45041ae804b0136054c2088039071200f400c86570dca0fec09281fb0ad1))) (q (ReplayFast.packedGroup 6 0xd62067c62b08d60f0c1e2848f000e23749e7861f019e244423585e7011602741ed8490819f11ac02d862b261e022c0ad90d08117016c06d809d08d623146bd84450116033c1e181330c3e18ac9e78911091e4b1c2118826826723141e1846b0c0248448088d110f9a0b8a067cd7b118a11143008083078e18ac1b5408b9af62314222805b01b6027400f846b0c02099432883bd0dfa179c9e781570921016e462805b07b2022a02dc05b013a001c23586011c1e123c315827f04f208fc79094108117022c46280db000e3644a1e813306c2033a045c46b04ca1d944a7839b030d016e02d808b08d604ec24789af02b504ee02d808b04ca036c04e801f000e11ac300862b1b4605f41238811047e150a045c0db013a007c003846b0c02382c09d8e0f11ca18ac1cb814504fe200c0a9405b8316036c08a800708d6016c31584950502022c7318bbe8117096c1a1827905024bcc731836316162bd40b48bcb01122afc143834d26824cb4917405b800e09e4003827f035202746d1856b08d6180493d818b003e022c40180070316016c140408b95f6022c16f41a981b6066e08a85868317001c426819b013a062c6d180db003e11ac30088c5035248642a141a9813a062c6d1819b0a7a06a20cdc09d0316180411f418b830e11ac315848e830f001c13f80db013a11ac24f849d06c211149e283a5030e187c9e78279053624440cd8446830f11ac30080730fa9060e02f815a82fb2a1413a40db8b0202740be88df1b45033606680db08c905f631585e7017a027400f846b11ca123c9bd808902af32f4963408d82d2360c046411588d604540ab8391072a05f42ba87b5093d05f60ab8115013a11ac646820282af4e9c0ab8e0b08d626bc08a815b80e604aa0abc115013a007c003846b0c0218ac2468da306ce054c2be8bff1535054e2a186fd1509045604e801f08d61ab4707862b274e368c35481151a12248a08acc8d0b0606a2051d39b014502760ab809d02a6045445885eb000e18044628d7b088a002461c41578b02054a08ac09d057e0af408a4153813a0afc15e82bb0bd6007c003846b0c021d94707818304e904562739409022a125c0958fd8813b054c15e82bf02ae027401b85eb03721db41c682bb003e001c55d80b482af001c0a982bd1c8e0a020a9c00717fd0456003846b01623f4c19340a3857a0afc01b83c306f614ea00fc01f057a0afc08a8153014600dc1b488c482a7007c2f785a0822b045402e80570a11045608a82f3022a142402dc05b1c1d045600f82bd057e04542f7878d0b41045600f82bd000e045413f8b70822b007c2f78e27022904ee1c58e0e822b007c15e82bf0c4204540dc820e822b007c15e8b70821f0b1c4fc40cf95a200da00fc01f08d6383c3108da30a66001c3008271028a0e5c87880ce803f18846d185410a7e007c003846b0c022374a08810e803f18846d185331882001c039801f022a0cd411d401f8c42368c299801e822b0b7ca2e8970821f237431082d70fca2134095401f806600ac018846b003e051429286510b0a040200fc2bf0066007c015803108d6180408786ad0c560bb454d8f690fad043e019801f08d601cc54d4101857e00c40ab948a80e70514039407d98ee24ea039c07d115a00cc015801f00621f5c176844528ea040423987b900e635cc00392ad153d040623982bf00664f3c646936a80e701cc03e82ed115a007ca3a810f1cc60404688857505d1043e03e8073025a043c00f802b006611cc1769475115a1ee415f8405074a2bdc5738170821f007c0188399041d01f603984730066007c0158031011e01f4603943d0c02139c17687d7022a1ee4222810f0c4618b49e78db927a213cc43f410f857e1804176847309ce486408a410188e60afc55a81690add01f62ff8073003e023c019812d091a0bb408a88df021d01ce019801f005600c4a08807d028a48f45de80730202056c09d87d6820311cc15f80311bbe0402039c01f005600c403980bd1ae505161ec82ec80fb00c401580332822007c0f7807d02b60bb43eb83d902770bb42228473057e00cc00f802b00622ef44569475122a237c646879b07c5040664693cc80fb2ad400f803100560bb43eb8445286101ce2ff838f123101b61af89f68013104400283b30646187c2ff80fd00da154c6a2800880db156428440098c8e307419d81b90c3e13a40c540058ae63d3400282271e1e305a002d26d0c8e16041d98411030e0014a1392f913360cd42b982db115a16042bf864505d2237c0c388c51efa4a3c27583b30822160400292f9284e0c8c08181010bfe4e742ad913516fa07bc233815f0232002416689f7160a2e2c39240099efa4a3c37786f10e8a0024314807327090026947848314a22cbc39240058646040c07e810101d615cc7a685ff1eee0c0c2c48647276624540a293db059e01bc004825b027626fc62e916117f60a2c15586e1265e4d1c10b821b000a01b4598807c82770d3c0a98f092142436c8be905f230605f42b081470275054e59d822d050e3b1c23e8f171e3a025c0a9434f96762cfc8b08bfb012a0a2c116847d02a63c5a181cf950c3e142458b8207069e0aec4568964830f0ecc19185730a0e160430f85ff030e0f1c5848035004614d41b5855b0412001c4c485a10605104605583b39a8a328441b881d0822) (q (ReplayFast.packedGroup 6 0xdc00680c1012e026c08c810d059a02cc8f98af101d242140ae8ecd2146051c00b40e98c020004310859f0d2502ce0498001049e00dc086860f0b3e4c82053c09303c2029c05992cf021a06a401b40a78002024c04b809b013242742d3810d014d02ce000809307fe06a401b810d01661f6418680d301d10786273809303c2078c20e81a90035078e04d809922120b147fd41e1812a02647b282c5000506a6000809300621504368419781c6000404981970bda11bc368419781c61ba41648119129d062e0498001083a062c3008301060a1ee41aa418b838e025c04d90a924260c140f041798be20ac4164811916460c9c161413d80b6038e0718814826f189c26840e784d20a8c42a40e38136025c3a78d991035038600a80f88187025404c92788003000441a403389b61342000c033000203e4091818a8067000407c8097013600cc6cd877f0f061e943b887551b1618348cd83750eca030c69088f11b3210aa061c09b01324a3c7764033800203e406180b9110200cc07c8001018602e4440890501c218443d1874f012e026c6cc88fa81c303e42538032818703e406187a31b16348448e40c38e9e1bd4272800101f2025c04d89fd0352515444088fb1baa366430088ec8067016c4764001906a000407c80330efe1e946c5860d1226181413a40a381f215dc04088cf095623c2019c0f9000200cc41780a30a4e172c2ec860d0f461bd43a78573038e025c04d809912264f1c45188f91b324c8447340a381f20004019882f013602642cd85ad0ae6244c43c8f5101c2071c04b809b01321bd43a78e1311460c4447c8d991b2e239c71488fe8067026c04c859d10810006000800f80320022000c0010f461bd49d9823e80034ecc0008033012e026c04a80991eb2086484e40019e0a000400780e3067a04da007cf0504b2078c01893db05bd000678280a301f21834302882f01ce095479f8001246a15c2000c25b001e000406180970136422c849821d21461ae4114820081cf03e43068605105e025c04d80e7032e424c09e9032814703e43068605105e028c0bc81dd1e0a4f7496193d104e6038c07381370c1e065e91a907f0ae105e630f80970136025404c8507006636547ac909d0e062d746c6403381f21834302882f0a0e187c04d809902f2044c176803308e648d41e08e150f85028e7a692c3032e18bc07c860d0c0a20bc30f8093012e026c04a80991eb2427402c841f01462a920e3c0f9038e080c14380f9049209fc0e388010316362c6a2891c849309fc40081c701f2025c04c83071b1635141244287850e362c4894287840609fc4008097013222346de832f114509fe0e3880101f2362c143827f1a8a2252143c0f9038e362c10188011a8a244a13fc1fb01f2071c6c588011a8a2192101c1c7040603e213ac573105d092644a82479b7a22ba101c573243620ba0e3c8010f46080c3be88291b36091c0e387f2848f0c1c41a423f911a39bc451423b87ee0052101c203065238d415d84030572086e2ff8b3706520c3c311929913760ab2101c2030ff5085e433874f0dd21b5404b809b012a02640f7826d058e189c2ed820f89a2227a101c7a30dea080a0e3c6f522bd059644d8165113906a64fe8e6f114d062e3de8e1f1b3503e63f9818b01f21fbc41d8095013200642bc8829105e16c46be81fd0a52353436b418b9036208c41d80f90fde135c30d8579105e15fc196882881f3016c3f980f91076206c4118815038e4e9c3e940f983161fcc07c881b09b2205207cc83b01f2062c26a864509d617f40d48dd50ff506a604b809b1cde06a437c81190eaa238c23384d31035062e07c809701361914275818b0eae133c40d418b831620ec2fe84e31baa459a101ce6f0fe5062e07c820f0fe620543e9811d03524ec43fd40f9908203e441182030ea61e040c588351b360064414418b81f2062c41142038406206a0c5c81b04061d540c54203812e026c6cc805b1029062e41d93a70fa6062c400881b0bfa038404b809b0df21bbc38782030622375440480790a5e1fcc2718317101a348c0f78815069220a49d5901a81f320ec0c580970136026428688011082206c0038d9709de1d5c38886fb04060aec10b883504963714357831701f2497c3e942179036026c26b883b01323bb42bf8828841f4e9c41d42038316025c04c87fb1c2620020f0d19921ce0d148bf40f985ca45a2074c09301d2025c04c92cf21361b3407c82d31d89077e3c08dd681c3032407041c7823a12a444541a99c0e39ba0c5c613107502e60c580b912f5066e2a2820a8317180c30b85b126ee071a05cd455031616c49a780b913e9062e0c5861f04b6151425384b1096a00a449289f30c02099423583570029062ea2a89f6830f0cac5ef927482fb0cc4409416986c24c7a0abd2ad0a11054e02e884c828b4d34140413ba7a2325412c4133841e0784124409da7ae077c01b405b88d6027406d805b011604cc2f387af092104ce02d8601003e027406d808b019e04cc23587e882671ab4707862b1b46204449140cf81b6066c02d80cf00c3018402e8e0e819f11ac30080cf01b6101c02d40cf8116016c06d801f08d6179c31580cf027615c4099945d092904ee02d808b08d618ac06d8ae702d204eca2e82d328b2125209dc0cf0bce15c2099c5e701aa39fc0b4857105a6) (ReplayFast.packedGroup 6 0x115c0c58169002e362c00480190c22065c64481a9187e31cc1268b26835312ac63f8cb711ee0a920cbc01900b622c4108801482d3005c00480190c22362c51a84ab1966434445888c508ae05a20c5c57b002e04e698e860c802f3484004c0091a8a00243088d8b032e070c02d80170352062c0f6892b096a318200bc1c30c1a18146c583c90af6071a004c6110c1a17246c585f50012065c02d81c30102013c0f781e1096227dc5aa8c8f2626005c09c41e18012070c30686051b16071c00481970386013c0f7808100b618342e48d8b0bea15dc61f8b932686005c09c8b2c838f160463741c3832e016c308860d0c0a362c0e184b1038e15ec5af80b919c5071e51a80b91659070e66b80b916a906a648584b111a1065e308860d0c0a362c3048bad0af626d2004c6110c1a18147a680090cfa065c0d48a51095600a42bd890310a106a633e80091e9a184430686051b16129c2588b270af623ac428419780b6002430f846b02f2187c323833b062a08ea0c5c2e10fba013a0bcc60124224eb49298492802f49243d2801682df087c2e485d52655045e15d8dd509aa464451c824b26ca0fd2000c001022d05b6000840e82cb0004205415d80024b020adc0010385048e0009216821b000471c40f980021a1a071c001267502de0009308807f27bc01f81fb137d00fe07189ef28aa00fc30080f90076056c1d880b7002900fe0868b87007e115c5c2410d827e04346c587a3047a39a2086c13f0a8a00a4626898f023a4dba07cc0f903de043409184e30c0205740adc5450052308c0ad87a282bb016c57c415b8dd2344c502813d9baa275a09bcaf9108e4ef45864123a8aa16c43f3410d81f204fc11e81ef0a8a00a461187a31cd227ba07cc1ef0a8a038c6aa876d08ae41f2071c13f0a8a00a407187a31b1618444c78be101d34344073d2b702b5038e3b786e906b61ef46898ed51cd22f74594811d0c460c447148c4881c33e4c11340db93ee0f9c50640c3959202ce1be84e080eb16c476b40418c2602cc31b809b0a8a15e403a8b7b15fe082c43e875d15461ddc15186c7008208d203ac0e323fe0b9431b809b079215e4059887d00ea036c2d88e2d0eee1bc416382b10186344c2a2820b0c26348407080e7054630ec0b140e7928e12cc56f40e3816621f403a80db0b6238b43bb86f11a2615141058613222a038415189c481c34ecc5e440db8c6e02cc06d8a8f10fa1514105809b079247fc172895900f60e1477783871679036e31b809b23fe0b944ac84b31a422d1a061c61f0bfa0e7203ac579176a184c05986370136151460f8b4b03fa082c57181630546010603a91150082310a059c81d0cfa02cc060c8db0c3e17f4323829b000e34a413e40b39a42016c30f800709d23f52053c4ad0709026e533809b014728c42c28a6481374ecc04d80a3171200a45ea8c3309f6006415981ef189e0b1c26f86e715564ccc2d5819918a5028e05180a70b022eca053c0a3014e16045fb40a78246344c37887ad014e0ee430640a79a261bc43d680a3056618348258605094e160464f88111981028e0518b6b067e2f92051c0a31fc2217432340a38c3a028c42f816e81472e5c2d780a308562d3c99440a3972e16bc98893290af605b204dc09b08a600a204dc581146102660078028812f18343d186e91a26282a04ac1f1166d024e08e88f480a70514029408b83462942019c0191931006e5ef86aa801b13c42df8f8a800303e400687a30c1a18144178573000203e400687a3038e18342e58d8b012a006c489822110c9006e00080f9001a1e8c3068605105e184469080b911fe129c25888e7102200a2000c0f9001a1e8c3068605105e18446c580010036221c6908875094e12c4437881110d1006e00d80f9001a1e8c3068605105e3484019857b0051006e07c800d0f461834302882f0c22362c02d88f109563a5a000c0f9001a1e8c3068605105e18446c58001012e026400d808b112a028c27d81ef1a46091a045c0f9001a1e8c3068605105e15dc07c800d0f46022c30880db1a42230425388c681173484019c0f9001a1e8c30884b109561834302882f1292022c528401b81f200343d1860d0c0a20bc6c588871a4215dc43a91c710d1005e92282c6801b1fcc07186f50daa000407c8095013239bc006801710ce35f411f8533042e03ba00bc017001a038c37a8001006607bc00d823f07321e9a00dc0e3001a005c01986f51cde006a019c40d0dea39bc07c84750e9e1ba404b809b059a0b1c08c85d90bb6173c0b2823f23ae189c1074017801a1bd473780e30002226c00b801f10cd006e0fd884a802f1bd436a800101f2025404c8d7d018608fc0f7853301dd00363a786e90daa025c04d8095013204f4006801703de0b1c2ed801b018609b409b88d28037025c04d886b006621ca00bc0e1001b1ba40e3800d03de0b1c2ed813d0daa025404c801701ce21ca00bc74f0daa025c04d809501321344313826d0fdd00360718001027a00341cd87a70daa025404c88291afa1fba006c0e3004e024c37480e302f2139c09e86f51cde1d3c3b780010b12025c04d8095032e17642ed80a7049e00346f1801b06ea005c00182c50a9a3d5c47c830509a63db42e28f66802f139c0498001014e093c00d85e1012e026c0c5841d1f820b14845400d812600040bc80a7049e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc3789383056207e416684d5248628640858163216a050418b814d042a4efc495403f8afe28d2014ca3b005200fc0bd82130bea01c400487a3026e1e1a0bdc9ef147605ec1028a3482f7006401fc1d1251e016c014803f146a07449478a3b00121e8c37489ef0ff2275c5d8811902f60b320e8ca3b005207442fa807100121e8c3c38a390b5a275a0e8c03f005628d201fc029147617d403880090f4a00fc3c481378b5228e201fc207147500a60e88a35147617d403880090f4a07ac01f8137041e1e242d7802908ae28b2014ca350052275c51d880513de28641088a051012334c80542118c0605b2107ca3b146a081e4f782059b5e26fa09bc1d105f900fe0e88029147a28ec0e88029146a07ac01f8a33026e074400f820505c2161c7a58f8d1aaa514c0d9843b0e61081651d81d1005228d40f5803f130e08f441689bf1bfe2e2209bca3b03a200a451a81eb060e00243d186e9026d00fe18380090f461ba401f892b05c206dc7c681378fd604da0f5c0090f4628d476a89ee83a307444f780c5003228ec00487a30dd226fc9c185db0a6628f451882831465074601589d682f707dc4df40ab9a4207440bd928f015618640f5936d13f902ae69081d10a8a05ec00487a30dd202ac94785f50f0e16a44cf89fd139607ec95c82c714260ac419d831105f10746007817b00121e843d180ab1a424a3c2fa8a5314ea29cc30c852d0c0a1e1c98d89f914be11a435b8a0f06221a0a0bdc609018a02ac3238fe110ba161a055c00f1a424a3c2fa817b00121e8c0e88a75105618643c380ab237507460bd80090f46348494785f503a205ec1028d21251e295c4a889c2840b05ec00487a30e7e1dbc2bd802908b23694531417b9a4215ec01485d3251e00243d1876f0e7e05ec102820706fe116424085d705ee1532103cd2107624a3c52882251e9a20e451f42059a4227dc4f980090f461dbc1d8837f0542175c2a68f4d03de20e400a417b94a627e400487a30e9e1bd41d885390af600a40bd89e11422168c6aa8a0f046e0fac36483170c9213ac1378a5e82f700243d1873f02f602ac52241ed8bea1e1c0f5c6250c3205bc4fe41e383de01b20efcc79171e515441241cd971e0fb43c341998bea1e1c0b783ec82af14a42968ce4818b00ac0624145853a2482070c5ad270627f2005cfa116e6139c0058399075103667d68514817b267c3c3406b8cc601b202ad2e1074d011650985ad13a500be4fe85ad13a100b618d800705cd00ae00280190422055a002c145003203542bf8005017a055c102820703de15cc015802d07d600bc53d89ff26324b442fd80450dda1bc43c0862900aa01ac64e85ab19d501ae53f859703d6306202acc051812165c5f540458bf6344c6028c0917d6165c2d581de805f0fac0f781390f461ba43a7806d005e0b1c68985db0b9e025c8b58a16805f17d4968931113fa27ac0358786805700ac01780d701b223540708341008a17d40cc82b105bd011653d88ab123e246c44981eb117500b60a2801901aa15fc00280bd02ae07bc2b9825b00b64a3c7be804505620afc01683ab03322a0c53d8f7d251e4b444ff82c70dda1bc43bd862903da073402a4199a5a204e43d186e90f0e0b1c4fe89eb00d716ac5238ba316ee01262db804880ab181c2b185670a5a01ac4fe8c2d00aa3012022c573017a055c10280071642051400280d505be3324022414582ae188c10b40059a46055c2ac8019000a15fc06a815703de16040a28199142a28a45419075046e302a0ccc57f13fe051606a81450ae6055c1028555040e07bc2c0819913d6078c5ba8b83096220b45bd41e393de12c4500827713e9066609c87a30dd217fc16382b109e905162bf80d502ae15540f78573003227dc506806d0dce1bc499987ad033204e41598c2519be117c9e340bd828a02f4188918503c502f60a280bd0bfe074c70041e382ae05142aa8d010b4505160ab855900320014107801901aa055c0f78219017a155410282070ae617fc003805b251e005c0a281e3056223742a341e380121e8c37a86e9058e27f40f18b7f0b6e163c9e38b6e843302f40ab82178aaa081410385ff042d083e05e81570aaa081410385ff041e085e70b8b0e841f15fc10789fe84231564002420f8afe28542bf80d5145215fc0ab81ef0ae629ec2ac8019041e33740f5800519bd07ae30381ea841f15fc0ab81ef1a261b9c8e5857314f600642088a8314fe4d8c53242038b0222b2100c3110fee232c32d81c106720c220abc58102ae30da0f6cad50b562bca0f1cf8b13ee13bc5bd804916d5051600487a30dd2280409dcd13142d02d601080b5028903562c0821b062600640f18b17027619340f680d5087625cc700825882770c4c2ff80bd03a604ec6948e0105c20d420f6c58100321aec0f68f8c8277078c58b821b062600642ff80bd03a634a4700813b04f907b62c08313003217fc35d8465253203f496382cf153e2e9c70041e38ab2367a0f0cebb252d071e08180430d4e12820e1c3130bfe005494b80bd1a5106a61318232832f186c33f416989aa3f54643407583fa01d2062ce01018a3284a1386470cfa50ec14d88da802f00243d185f50f0e3d7c6424009802e18340b4931d001235540c5819708ae0f5a0cbcd55093e115c8fc418b88e20da424f418985760cdc0c441698012) (ReplayFast.packedGroup 6 0x2774188824b1c0646843578ce8814302e452f4079809e282c00585332642002c4fa928f149e01e401589dc80f3000c2998581005203145338e670f561d9c25887ad0e2203cc77f811f023620643d1873f0dd2188415d8ac50be6119c4e2848127060d2c5c88377056a068418e815c80172ee400487a300f200ac93f800f18be002c3c38a630b5a277204ac02b24fe08e41cc8bb102522762005d28f12020e645d889d900ba002a03cc04f141627d49d980950c4e01e204acc5f00121e8c5dc878714be16a4531404f93ea013c0f78094812f1bc43d68008809f013c04acd130de21eb40048a64809f299405483190a8a013c2c08573251e02ac014813914ce12c456287ad0636029428788b50f261c4440c8a61068e06840d285b7051616d407c406580ca297400c8097014227d404a861314ca351453386030196005c0ef88b106ea39f407a8b48812f000c97280a10b1227d404a861314ca00243d186e91a8a299c301801503de0b1c04b82b1061e38d40ee8d73173102864fa80950c2629946a28a670032037c18380a101eb00243d186e926ee22445fb40df969a4ddc661409581ea037c04a809f8006027a04ac0df01ea2cdc3098a65002a4a9c0c880190129037e3098a651a8a299c06f80f501aa2ecc22b861314ca35145a78b970b5e005a07ac06514b902865a48b1128d62a3a049cca10141019607a89f501260c1c3098a651a8a299c3018065012d03d64fa8093060e184c5328d4514ce037e301809703de070c18c40a1922a14cc23584e701be0c92049c9f50a1a184c5328d4514ce024c00b928f1202016c9a5850301424ddc51240cb8c4e185c16093368143184c5328d4514ce180c04b81ef00160052049c6270c2629946a28a670c2e298c16085ad14be03544ee407994be51c42894071823a293a032c9dd03ee271202fc1fb07090106020844a809b07e49ef403f997e325c3de8c9a80370ce40f8400380060fa401f8003242a006c6ad863112de000a01fc029007e000c0268e3f079647b471e404d80060ff42f282da807f000c1f48cf3000617fc3188ebb0502171c6f3401b92c6000e08b83dd0036000c01f84570229006e00d8029007e0f442ff86010006115c1d08d7f012614846df80791cca0a2c0a580f5088a032c72e84310219000e00d86010bfa178c014803f093e07142ff8c6317160f4400183a11a6e359407e8fa307e601940504003803600a401f86010bc6024c24f843f038a0f4402f8d651ac2108c6b4804d286215740018d5a80bf006c014803f079e0f4430085fd0bc6127c0e285ff18c62e2c014829f131a3e8c1f98065160201c46bf8e651c7a0a2c0ac80a11b7e106c0848e5c807f33fc68a801b1a620a2c049843f007e148402f84571a0e032c07b81491a4e10c40ad92bf020a05cc681403f8036071467d8d15005200fc68f8d310516346467685ff0bfa1804947898d053e2e2c63185d302b221ec683807507e60194050841b1a4e04260988431020a056a050c5ff0c62432a032c63102a500fe00d85ff0c02178c0e2849f007e33ea00dcd2b012617fc3008117088a006c7198e610742521c1b08d69081a353c60392e11b0e359c03280a11bcd006e7198117012618bc2ff86310c020424206884f08ae04dc710841b0aba15b46a78e05045a07246f3820b1cbe096c02e83d3029e04fc00d4137822e04246c38e7b0516116c20680f50bfe17f4739835d0b0e10c404984450aba15b40b58e050b2a079470c8c4b1ca1042601480f50126045c22284eb0086372c73d8d870516051c084805f019639cc21892bf02b6369c0828172821317fc2fe860110f64a3c08486b4822b00a42ff86010742045208bc5e3093d045636f83d1079e3962032c56d00c9028613381748133117401440938bc61272032c09300ca342c1168dd280cb08bc03240939a2a37641158dee80f334541e88e248007357c0e4800280e317fc3008d8880bf18bca39947a807f017c6b14029805215e451b8071026e05ec12d803f0c0e024c1a180790a5a16dc04c8b89029a28d45c685a90fbe3a1c3d988d9103e130c383818f03ad026603c8137137e05344a88a3480f301e451c4093807e181c03c817b026e00a42bf8a35171a14a404c80a113fa16a45708093103e08dc0f340a1805226fc2bf8a3512a228e204cc03f00f216dc51c40939822207a01fc029007e02645c985fb00f231cc09b80710b52024c3c5407980f20502049c773237226fa03cc09300f2045c50c407980f22864049c613005101e6014857f146a18840bd813700e227bc4df80931e66001c2d780791459024e4f78343005215fc51a81fb012602849d3892b037e04b411e93d51f8d024e014857f146a04dc0388f330b5e05ec61a8115274e30c449589950346024c3b1851a822f045c003817a822f00a42bf8a350a52181c0bd8099026e00a42bf8a3503de01c462d85af1a222e3431085fd13de28b408b807908da28145178a3119a60c6c1598469158505ee4df814d146a05ec57c813700e2011a0bdc0290afe04dc0388a35065a275a0a6c57f0051050604c8a3c826f04dc4f7413d8c4e3afc1f8927d0f8e08a43bc8c7c826f04dc50280290afe28d415989bf0c4e46e40fd88be826f04dc26a80290bfa04f209bc9ef005215fc51a89bf1a861ddc3788da9140a00a42bf8a351a86)) (q (ReplayFast.packedGroup 6 0x2642a2809b0172115c3b5409b813627942a285c713a2026418380090f461ba468989d2813700243d1876f0ba21ef204cc0bd0a1a02e44e880bd013600243d180d90c3a22942a48099062a139c0a0850d017227543f6821113d1036604c80bd0a1a02e44e9409b817a143405c809913a602f428680b9015627a405e850d0172026400487a30bea02ac572928f0f0e16a44e880090f461ba405e850d01720acc689946b0136275205ec09903ae0c5405e84e501b21514098899e81b3026400487a123961e8c06c80df03fa34842fa8ae50f0e1bd400589d3056627544f484bf27c5037e05e84e501320c5400487a30ede037c8cd813113f9037e04c80090f4617d41ba88b10399036605e8099062a00243d186f50dd21dbc3de854b0bb20b1c4fe813f13d627b45458a00817b00243d285490b5e17d43af800a8133066c00a8457013202f405c89da817b0aec05e819b002a310448340bd80121e8c374876f0a8a02f400a837103de3aac1ad40bd88ae002c30d80090f4615142fa80b90a0602f2058cba50f0d026605880090f461cfc0058459013102c605c81d7094e11d405589e9105a002a042c5af108501c645e8014806f02ac00580090f4a17d43af801713562e9426c8daf159d00c60088521002206dc24e85e900620aa406f4031802206bc67494371af612840da81b700121eb438887a30e7e0674018820b022100c6005800711ba48b44248317077e0d240148a1d08b2288a008c03103a60044038924d03d206243948223006e0702038c01103a601c40d680851a1a4e8a042c03103a615b48f484a080e3004401881d5251e074c00487a30dd2067446587f727820b6416e93ff05520af432880290ba6021414884a30d9a13ac0ee80d903c60a02008c03103a605641708071002217c44999436802333dc3fb93c10cbe232c9e7801100420b7c01b81c1032a02142504037810a21da008c65f0e9a004416f8223006d01c601881d503a6067403882bb0c464a3c00487a30e9e002c00b899f0af614e401480a903ba119c0f280a194f21734534407185760b8408182008063075494781d300121eb438887a12396067430481df000e02c446580310142228407d831708ee0d240058017185e3fbc5c08642806300c405887f7044e074c05887f72782232c17f849d032a142a018c0b10fee077c0e98021006200d415e819303b60b7c03893c083270af405887f71196077c003819311320b7a0c9c193164902c60ef82e1036602c401082bd05b63ddc30a83df0a1102c617081df03ce1464003801501620a020f3c2e103ce0afc9e641e7835a079c0e9803708e24e8a0f3c1df000e23720efc1d303be002c0f28a7909de29a20f2c0b903ae13bc4f441df83aa074c00487ab0ece06740ef80b903c9077e94780090f5a1c443d587670f42472c3d186e90c122784534851503be32b46598ba915ae18f41a58da914ea28741838bee83cb4a3c4ed89df03bf129c28a41dda51e174c06c8a6903af02e44ef41d583a635ec235893283a7187c6a280ab00b611ac690817919ee005427386c1120d07464ba89fe8393133452941c5a766070e18a814081b7036c57589f6834b1394082418f8916301a0bdc4d9260905d60ba817b031e097489283cf224d063e8b783cf178905ee0ba83d1079a2f1412e912882eb05ec0ba825d1e0e0f2c781417b9dd2097478041759dd60f2c777416d9f963a920b5c3b70de60ccc5a88bdb07960e220adc1fd052d000e00181d282a7000c128414d80062a920a5c00303a905260018cd08283000c6b6413f800640a2037c00300dd04de0019228826b000c8e9413180061cca094c0031a09045e00182d4822b000c147410d80061a4a084c0031ba90416001922681f3000c79040f780060daa07ac00306cd039e001921081bf000c8fb40cb800618d2054c0030be50296504811d13d5028e36d8b408023000c0188c1d0746004490540a1800e385c42488a0813b41f47004079817e270a032c4b11059017e2fa8b9b11e61d7a027c391073e1d32012c4b30051002e0058a65274e0092020c37f0051002e001805f009e00243d1804100ca02ac5338617001614341dc881914be293c9bb83ef13ba29042728dd502da282a020c00b008201945c780ab0016005c2d78457172d0196005806500121e8c03c801503de02745a78b970b5e1f3a04ec6e90ede39a416381190bb21b8c2c84025804a24c204dc7ad0e221e8c37a93b91aae52749e3407988ae002a038c31101390096012806580ca002a020c019176500964fa8071008200a40128265002a04d45204025800601c4020809b26ee2774005850d0772293c73c802509aa37546b840718082028a02fc01900150106020800b0a1a27d453283b9096e182c3d1873f00be01c4527911d0bb612141bf80658032297a02fc00b027e434407388b0808315fc52f800b0af227d41e489c50a3e293c256805e801727d40058079001615fc52f89c503f6297402780a11262068c0208a670c2e01947418bf1059a282c2d485b10dd2298c05289dc80cb297402780a11262068c00589c50afe297c0208a670c2e01940df811900e2161401484b300f60abc76e83931481029638582988083010400540a1a74e002a03cc4d509f24a3a027c065143d002e0328a1f14ba2994027800b00f2282c9d982bb0142) (q (ReplayFast.packedGroup 6 0xa4c0d0837702ba0f349ba8562807f01e40fb80090f461ba416385db0f5a1c443d486c5000a0a0c7228a20802f100c002400d802e003400283070802024c0068d45000a002400c853313d2277c04c89da801b006400b80050a661604062800d01de2d74049400d8c124a3c1f989db000604e43d58767081a00142c4801113d2278c4ea87ed13be3d7c00680f301361cec18e831f01c5005e00a800516ba0272001c03f08ae00fc0028d55002e18840038002802f0014005801728a60aec15885f100121e8c374857300f201ac08a857b0c8e00a4258882d00222d6c9c18bc2807f005c15880090f461ba42b98015002207bc087403b81561e8c3a780110141005e00280170a7215cc3108da30152119c01d8457016500ee0028539001602ac004857300220a0c53c4017800a188429c80a9000a14e46aa943506dd001601d8573001600243d091cb00be021403c8017012a001400487a30dd21e942fa803f0b5a065c03681f713ed001639b8004805f0ca479b939505bd005e00280d500750016042803b002e0114002802e808b021401d8017009601e400280090f461ba40228da913ca15cc4ea89e90092278a025c01700be00ec042807900fe00ac31380090f5a1c443d587670f42472c3d1873f0dd21604014800b0956350442b804b06ee15cc017811b012a16b40708a2710662a0453682b501e62e44562831d063e057204ac9e513d2277c9b189e280ff00ec015801700fe02544ed85ad14ad01fe15d803b0056188c00b80090f461ba427d8b05165e07bc16681191b4635cc29b807f0c662e6200bc05f0076005c27d81ef120200240f687a2802f021400b803b00be0254947405f803200ea01fc9e513fa36a4509403b802200ec0428a79133e3d7c4c18457144900ee042803b002229e201dc03b002229d201dc0b1007604440f7808508ae362c3d1876f0022260c01f8198807702c46c587a50022042404f84d50076002c0f7805f237605ba059c01114d102c60088a691b161e848e587a5002202c40598a0f06220aec005826125a502ce00880b314460c6c04d40b39b161e8c37a86e9002227e49de8b6303de23f411b86c9062e3d2c170805b23b102c60088a251ebd02b66738b5b180602b4614403f802223cc01f93bd16a63002056c26b1785021600780ab0c3e021422b8015050a082a042c00f2766021400487a30dd202ac02d806a810b02ac02d80090f4a17d40058197001e02ac6a2837109ce071203cc085001e273c042802b001602b403c80b1016612c40148265138502ce4168078816301e404286030c2e3f9c1f58e0113961acc4db40ad80f2143427689b71b56270204cc0bf001501e603c80858022272203cc019138d00de27480ca802302b401b80090f461dbc03c81ef0f7a1ba40088085172a31ec689809917c5021633c80090f4600442fa85af05de02c201bc0090f461dbc03c81ef01560044042803701be2e8a01bc0090f4600dc03c81ef0ede1ef40598085017a1bd400880df13fa02645b48a8b0a9a117406140998132151415d80d881bf00243d1876f03de02143de80990dd200442a28d13058e292450382b101b3202400d8e02817b004450d40b380121e8c3b7807903de00dc00880b3010a286c008807903de00243d1876f016602140558a4d0c06004403c81ef00121e8c3b780b3010a1ef404c87ad0e221eac3b386e9017a27c416389431cd229244058a43056e0ad41c1837908fe2024a1080f3062e291c92e87b10692003414581a102b902f64f880090f461ba405e40b380121e8c03c81ef0cf2004452888a5147d01e60088014806f004412180090f461ba43b780110a8a07bc3de8079016616bc01b40b3802231ec5ca83071a262f8a03cc1ef0132004400487a300f200a405983810ede1ef437480d906b6344c734811d17d226ec4cc40d9802200243d18079005202cc1c0830713e200243d186e9002202f66898a0681671dbc4a1854d0aa214a42d7857b173901e604c831300121e8c39f86e90ede004412181ef00f204c418384d50166153405e85d71b0902ce0598d1314d502f63b789430aa216bc5ca407980121e8c3b7801106b6250c1bf876f0f7a2a244a14011813217d400487a30e7e114c01480790022188c18880bd015a02ac09a85d30016116406c85a914ad036639c92570f0d02f604c801109aa0422008c0ad00121e8c3748011017a344c0fd873f08a600a4005845901562b7400487a3002202f437480d91a2607ec03c899b0582272a06cc01100121e8c37480bd1a2607ec0568b78817b026402d80090f461cfc22980290016116403c899b01562fcc5fa85a91ae22fe205cc3110576092c8cb8e0280f3026402d8078815b016c04c407988ae4a3c22980290156162400880090f461d3c39f86e90132151430485871aaa14e41f5800b08b2294452d80ad03f601e2056ca51058e176c15884d122d6059c09d8e03196d029605289268023004400580990172007c05589f71402429c4164011802202e4310809909ca04d408482a8802302e43108099034a27dc189846d0016004404d882d062e12bc1708f4a802327dc6a280090f461cfc2a28baf015a04640d582e10022058205cc0bd13fa16a400487a50172002a05ec9fd0b520264272810900121e8c2fa805b039902e62fa819713ed026e7f7800a8133) (ReplayFast.packedGroup 6 0x187c02d8007006d01960158d210c3e016c003867d1faa43c406084e880bf26a45608b1d18562f348dc90df1b5101664fb8a0d0cc62aaa021c17319f2044c021405581c2464201fc467093205ac1a98175007d010e92380a8807f2a3454b8a9115522a4a019c03108a6161a018c647066a15cc0198647006215e40018185006615cc0188579007e1914690857b184203f4088800d085a464201fcd21013100c60198d21006223547f08054806315ec01f80330c8e191469080310c9a0762018c57901c200cc059820b0c8e19140218ee50052044430f803118ea01ec2b5856d01f6045c42c8365031e0582018c33b006100fe019857901660444070857b0052191c19d803105a60b3c7a6820b0c8a1574690861f0c6e308402181d901d62c7c02c8ee321f6411c88b8067052a05fc34291130bba05240a6403180620054422803e80b300cc10585790af6038432382d30c8a010c7a681d900b2348461080eb059e0ba4088855d0c3e017c6c880f52822057a02fc0290c6e017c774837d010a021c018816300fd017e014805f2092410c1be822d0061017e033802902fe1e7c88390ff05161a141be83cd220600c419985dd02a5016601483a10186412488790ff1dd21e7c86140558af2003408880ab232100ce2bc8573022219f4224864708b61bdca29800d0a5618646908f4d11b6024c808806505f6002c02f84d70dfd000e02d8311006609e419d80550066000c02c802b01be044408f811128a6038c29481ef077501660f78055001a00ac088807112fa004202ac45300aa00ac08840558052002c019800300aa0034a2980e30a520164008852f03de15343ba8745274a01b202cc37f002101162a28f7d0c364a3c3c482890e820dfc0228a5080ab000c008928f17a500ce125800d0c32000c019802900aa00ac08880dd0a560264038837d0511015600180330052092c005809b001a1864015811b022243542d487890e8201b4022c111274a0042019c4530af6038c125802b21aa044411b800301320cec00685a90c3201e401c866103f603ba001c019013e044406c800b0066092c001403380660c44084801904f2011468892f0808b0c440f940338622006408886231c52027c068824b08ba031400680d90641000e30d8003006600e2009c01308ae004c05a805901aa03141d0804525323d2c4ce8523020a177c5e740458026435c227846302f9004e02c80550026071c94c401380b203542c3801300aa02d418983a1008a03145e780a712e61a9c09480f0814f004c18980fd153d004e02a8059016a0c4c06a83a1008a03145e780cb0026161c6aa843b264a0b847c6405580b2011418980d500aa029c94b876d019210641788059008a035405392970016186c0f780b5251e044400685a9007103260989068814f1124189841b084a04dc06580c90112002c488879480ab02d402c831301aa015401192ad10c1011618980d5008a0782009c0b500b200a406a8111062603ec4c68069199a032c058812d1d5201ec00a8013014e0dfc0f7901d252e109c1d040b5819e016605a800d00b2091409980e52532065479240e5816a00342308059048a04cc07290d702f904ce86b8850823f16bc038405988c202d400683130262435c06a827d04f225cc02c841f1a221f6a05ac45308ba113423085890626435c0be92991e960b844b981bd17be064405a9232823700ac006811109ce1ab404d8b44822b006408840038006074206dc00301b504460018a76821f000c0ab4103800605a2019c003006503ee001893a81e7000c1fd407d800601f2077c0030395038e0018a7a81c3000c57740df800631b206ec003193103660018cb8818b000c06e40c3800621ea05fc003098902f60018c868167000c0e740b1800650ba055c003121d0286001938c813b000c9c2409b80064d5204cc0032631025e0018892812b000c41e409380062422043c003167102160018ba080ff000c60c407980062732038c003149501b60018a6e80d7000c4f340658006218a02fc0031109014e0018b148097000c51440498006285201fc003157100ee0018a828063000c56a401f80062a6200bc00313fd00560018aa68027000c56d401180062962006c00314fd0026001800f02a9001631182bb0151000e0068003007e00140088009003e1e8c37480170026005403881ef059a476401880870265004e0028003003e004400991d900121e8c39f801f000e18840088135001622a442b8a528027005c00487a30dd20014001801f000e1884009803107c204d424f872f0016119c01d4013800600fc002801102322d8c16482b10026283a022cebb00a500fe008800d13f100c6018815e801b00ac001c011000627e42c08003000a031400c89f71402002c0328028800701e4006803f008a07dc001801123b2025c1664003801a000c304858700f201140fb803f01560034001803102721e8c37482cd02324eba022c00d0022278201fc00d0416005413280178c12000c2c3400d802e01e400681f7000a14cc062801900121e8c37482c700da176c00582830275005e00c8005018a003415d80170a66160400580292642174c947807903ee00243d186e9058e0ad415b85cf0bb20b343d687110f561d9c3d4877b0d8a1cfc001803f145629f441f8a5b14e20a8c5c8834b023e35040798231046a)))) (q (q (ReplayFast.packedGroup 6 0x6ea02cc0190f95015e00c920280a700647a240518032259a027c0190d19012e00c8cc8809300646f4404585ca000a021c019184d00fe00c8a1c807700644de40398032288a01bc019125100d600c898080670064560403180322c72017c01913d900a602a80410051009602a802514a100b600c81be80570154791401b80060aec2bf88091c06006c2974027817234442974023800a028a00fc57f000500762bc80028033184c001401782ee000a00ac5850005004e08693c280232874045892e801b47fc00140098b5e0022001c005000500260048c6a8007005c03c8003002600340fb806a801b00440018013002a4a3c0068aab0091004603c8019010a004400b800d003204440018099059a1bb43b991b901c615ec01380410595003e15b81648007012c001801700d6001c01d80150045000e0038003017e005c013800d009200b401d400d803a0034015811f02210036003803b003e005c159845705d6003c08885a9001a189c018802f01c6514c6aa823707d6002c06d82f509de1be437d87550f9243d42654031803e0074009831b009500be3038017003a004c22b801f05d6003c08885a90b6200bc92d87c50f921ba437a871100621b240258347277207d40fd86be805f002c277806c803f003c08885b1003e0054029401f800e000c024401d803a003e015800b001e160403585ad001a0064008806d008a007a011c0490e2601e200fc46927760fac70040038056000c0508027022200342d480171e6601e2001c0031011005615d8015061e0c1c017401d8066044200ac017004e01ac003803b0c2e005403a8110802b0aec00b806b009601e4003803b002a0c5c16f8215054617ec013801d001a16b46eb86c50461007600b82bb00d6012c03c80070076005418b82df0a6615cc48640158c2e17ec0138c1b23c22e442e7809b0e1201b48e583b50015001601a857f002a35ec4628445000a0b840768d45003a1ab431980ff0a15007600a80051a8a00d40768d7b118a11141708395073e24dc246803f01ae142a00ac03500b6005400e801f072a0e641c8940b004645940668037081205c201bc03508d6013c2a980a8804703a400fc46b00b600d400a801f0ab614c47078015006a080c095401f9ae6082409580e70c56125200ec03500b611ac31081b101ce082200ac0350b024adc01a839f0042001402d800701be02cc030801500ae383a00ac027073e008407d87a7001a095c5ec806302320054032825f00d5005600f85ad00860052002c035000a008400e8023073e4adc171803900a2017401b807d037e0e7c2b982e921c63b640c0807f21c900e60028035073e383a002c035000a3844868803901f600dc02d802700fa001c035807100da00ec2d9802515960832002c03500b6001403980590a6235cc2ad4059800a040401cc039024e001201cc037006a237c70788e5012a013a002c00708d600dc01a88df000a23146bd844500b6020405d80390c4218ac9cd848f011225e46649056807300dc01a88df08d602a415880df0232009c040805b00721e740dc818b0ab616840f7809d012500e64369255012d00de2c0803580b611ac01b862b09aa138c00584e70c36021c30993a702f206fc01a80070b0a0e1c056803900b227dc3318b331dad00e658c8967007102b6492893f0caa3b5a02cc5f70c3600940d190c91dba0eb403284ef0d4644da01cc61b18b600e429380b4806b00d40438037274e184c273800b09c61354315805b08d6001c2bc80bd00b24c1c15d80b10a8501661b88a9d037e186c12b89c900b202b427785170bf636d4581880716d902f601b80870b0a18ac23584e7017a09c405440bd8bde02d624f91f90b4102c607a86a8806b021c9d3846b004200d433b80b0816707a471a8307030e094a043c03709ce016c0598111002e01ac0fe800b0c3613545f88817010d02c62c28a9a806f382c01b86ad274e060a055d0810dcd02366738b571802309c3898aec807f1ab446283610f82023401f40378156016c235803700d502ae00b805b08d600142938e0b023201ac08885b121d500de0138017000e02fc01b40a7823a056a04dc5b10229026622e82410132184c00c801301c2082c22b83a1018a0b8488c40998482184c058409397e2005a043c5f706e5021608881fb002d00a61ea802881070ebc014407f879a00a203dc3cf005101de03b802880df0f44014406580f600a202ac4ad005101162528028808717ec079403f8296020a01bc54f0221009e01f803701364adc06c8027012a010c31182c30d3d010e01b809b008604444588375007e01240228d55001a016c0358bd7002d011601b809b01b20254013803f08d6434426a920d0c4214e4086810701f2514a021c037013622c41cc80d8807f036401b82650a3e026a01bc0bd08ae026a007c007007500261be8028800f001c323833b001235140e14009806e001c00784d5001216140068055022100c668980488013003c018861f0a0e00241e380f70c8e0b3c8ff8586801318cc30f804507ee19140038037006219f400780432702324400580291a42191c00493a723fe082c32e82d3084200fc24f4009806e001c00780311a420022022cd21118a13a2004c0e30222043c0048044806f001c7a68fe1276620e403740338b6201aa003c0070056019401940079a42) (q (ReplayFast.packedGroup 5 0x603380030012007c10585bf0b82157431d80012252014418f80b7268e3f2400c91548003019c006855d0ac200648ae804f2272000486940318aba46bc8918561230e452c3cb8f7722d900ae794856100323bea010c00515410066138890c8013002400a855d000616847108dc7121a168c31b849f0032012417f4009800600541384003802a16dc4e5801f001216dc4fe8003005614a40108053006243ac08e80708057082c4fe800500ad008603289fd02c62792004c5b7001a24e2001c5b7001a24e42db89cb0012000c2db802a8013157400180210b6e27f400480650096016410a806b1eee0eac2e1801f00ca16dc019831b035207ec02140338b6e3004002849f03f6011c5f98467008201f2004c6170066002455b4021801a023c0488d1715ce0084069827b1ab2042412c404b80b215840258efa80b3000c2db800d0aba012c0638f29278a0014862933f1d51012e002804780aa16dc52b402b800a00d40158a56806b003432e40038b6e0c5c03a80471396000c0028034808b3b7c2b08eea806b005400f89fd001a012c105803500ae01140188073007d015e0328caf16ae015408e81f71fc6220c77740458a52042c02b8b42806b00d402289b28097007c4fe800d009626cc4d08041267e1d6a025c01f13fa012c6008bf30a52015e020811d1775012e032800d0c460c4403489fd001a1574096933d02da053c07b805b078d000e31b82eb009616dc4e5831713fa00342ae801f002a0244001806300be0164022c10b12bd000e00a801f0b6e272c4fe85bf0006010c29481fb1a261bb43b980450a99000e12d800d003e27f404089b3000607ec4d6805727f9020612d801f00ca3fcc410907527fa06a4153819f051901664fe820b12823acc9fe4009803e2bb44fe800d1242042426a800500122b64569804100aa0db404f805880fb0474092402b80ca00aa03cc62708f611e41f282c8808b001400a8041007d0036022800c80eb0b4c006406b85a20032023c2cf001900ee035804704b604b400f80150076270c02a820b0b8e3f8a01dc25b003e082c01d8047025a0a8c2e38fda80d700544978921124a011c00f81f7059a1bb43b989350082452201dc0370076011c01781f7002a0b343778745007e015442b800a808f01ac00e92bb003e011c0a282a304b647641fc8d430eee1c443638b34808f0514003801f0356476430b810b216a011c294892f063e1374110812f034d01ce02080a680e3001401f406d800a0e8200cccd927d5004e0028dfd0aa6004a008c019002101ae00c812080c70064046405f8032017a030c01919c1000e057800280bb006454e405b8032) (ReplayFast.packedGroup 4 0x152007c017001a248400389cf002a047400086070a52010402a92af0e861cf43b9877b239615342b1856503fe020c244800f0c7d0066020848500f2122200bc9b9002e00640038a008033001400a801d005e003449280650032008c57e8bab0042350a011c019002a00344928065005e01044e89149004334b40264019803a27ec0028015005e00640108317063627cc020832113fa20244f54021800a00540008ebf0f8e1cb4006892500ca00a44f940198002181c0178019063604f200cc4d5021227aa009c00514b50026002803b293d000e002803b13b500062ae800d000600240008015003e00d41058edb0026248401e802100320112010c20b00de01ec89283331eee169420b806c802715740018009002a000476d801f0416003402a801300420544037807b1fbe44940028dfc804300240018001002a007c02a80130aba3b6c1058035001a011403a8ee70fe218ec0278ef08027004c0118020802700140e44001802a0024001800d0aba000400f803d0416004c76d9128802715742b08019220900060018001006a01942ae8edb0055000600180350aba3b6c01580770012007c10580030c4200342db85bf0b82181c000803100ea00cc2b0807f20b245440a180131fe100ce105912922aa41dc0288fc9028e4a6c1a481232059))) (q (ReplayFast.packedGroup 3 0x2d8a005c00514a6188c188800b0036027c081899718a9003e00f800312690026001801f13c20014006803a80070014004800f002e00440018617147e16bc799817b0015004600280091385000e002800913860014004803f001e0004303801703f64154001800514120034497809f001629440088761002a0092001c009001a000a007c009000e004a004c0170032001c0069027000a00043038617001a005c00c811d001e07ec2a280370012415409780a5125a188c1888135251e4644013933c8033005c00780150a5201045dd400f802e0034490811d0042003c31380150082363c3ba87450032176c2424021802a) (q (ReplayFast.packedGroup 2 0x1e0008006800700040018007803a29ca001c01d08ae0034002928f000229540208017257604b4016806106163f5c02a892080030004001801f0071000600680050002003c00f800323b204b40168a6914a601742548fd680030014007801f000e005c004800323b2294c53c80010042002c507831b0156) (ReplayFast.packedGroup 0 0xa801f001a00140038003002e000400e8a551166114452392bb0319)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35921 : (runProg 6 (evenMask 217) (s35921,get4 s35921 0) p35921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h108 h109 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35921 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4071 u14 14) u78 78),(R Z7119 u88 88),(R u1 Z4 1)⟩,⟨Z887,(R (R (R Z4951 u14 14) u78 78) u90 90),Z887,Z887⟩,⟨Z1903,Z5573,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6426,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z164,Z4239,Z7295,Z164⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5053 u14 14) u78 78),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2157,(R Z5725 u109 109),Z2157,Z2157⟩,⟨Z3385,Z6713,Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4654,Z7494,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1481,(R Z5201 u90 90),Z1481,Z1481⟩,⟨(R u107 Z2434 107),(R Z5964 u75 75),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3610,Z6821,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z713 7),Z4834,(R (R (R Z7693 u28 28) u88 88) u108 108),(R u7 Z713 7)⟩,⟨Z1729,(R Z5348 u90 90),Z1729,Z1729⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6204 u75 75),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3806,(R (R Z6988 u88 88) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4094 u14 14) u78 78),Z7152,(R u65 Z22 65)⟩,⟨Z956,(R (R Z4984 u14 14) u78 78),Z956,Z956⟩,⟨(R u104 Z1961 104),Z5633,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6496 u28 28) u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4392 u109 109),(R (R Z7343 u28 28) u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,(R (R Z5078 u84 84) u90 90),Z1187,Z1187⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R Z5766 u109 109),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3441,Z6739,Z3441,Z3441⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4733 u14 14) u78 78) u84 84),Z7533,(R Z461 u14 14)⟩,⟨(R Z1574 u27 27),Z5247,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u104 Z2489 104),Z6000,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3642,Z6850,Z3642,Z3642⟩⟩,⟨⟨Z768,Z4864,(R (R Z7750 u28 28) u108 108),Z768⟩,⟨Z1759,(R Z5371 u90 90),Z1759,Z1759⟩,⟨(R (R Z2766 u118 118) u119 119),Z6264,(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3858,(R Z7040 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4119 u14 14) u78 78),(R (R Z7198 u75 75) u108 108),(R u1 Z39 1)⟩,⟨Z1049,(R (R (R Z5004 u14 14) u78 78) u109 109),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5664 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3234 u64 64),(R Z6546 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4475,(R Z7400 u88 88),(R u7 Z308 7)⟩,⟨(R u121 Z1279 121),(R Z5123 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,(R Z5823 u109 109),Z2304,Z2304⟩,⟨Z3506,(R (R Z6760 u75 75) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z547,(R (R Z4752 u84 84) u90 90),(R Z7591 u28 28),Z547⟩,⟨Z1603,Z5271,Z1603,Z1603⟩,⟨(R u121 Z2551 121),Z6052,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3710,(R Z6891 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4910 u14 14) u78 78) u84 84),(R (R Z7839 u108 108) u119 119),(R Z808 u78 78)⟩,⟨(R u107 Z1799 107),(R Z5406 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2843,Z6320,Z2843,Z2843⟩,⟨Z3880,Z7062,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4182 u84 84),(R (R Z7242 u75 75) u88 88),(R u65 Z71 65)⟩,⟨Z1080,(R (R (R Z5031 u14 14) u78 78) u109 109),Z1080,Z1080⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5692,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3333,(R Z6614 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z329 71),Z4548,(R (R Z7440 u88 88) u108 108),(R u71 Z329 71)⟩,⟨(R u91 Z1426 91),(R (R Z5166 u84 84) u109 109),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u62 Z2365 62),Z5855,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3547,Z6794,Z3547,Z3547⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4783,(R Z7637 u88 88),(R (R Z595 u75 75) u108 108)⟩,⟨(R u65 Z1689 65),Z5308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6126 u88 88),Z2632,Z2632⟩,⟨Z3758,Z6940,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4931 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),Z5531,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2951 121),Z6368,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4018 u109 109),Z7089,(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4076 u14 14) u78 78),(R (R Z7124 u88 88) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4969 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u109 109),Z5586,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3071,Z6440,Z3071,Z3071⟩⟩,⟨⟨(R Z188 u84 84),(R Z4264 u90 90),(R Z7306 u119 119),(R Z188 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5061 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,(R Z5731 u109 109),Z2162,Z2162⟩,⟨Z3412,(R Z6721 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),Z4668,Z7506,(R u1 Z392 1)⟩,⟨Z1496,(R Z5207 u90 90),Z1496,Z1496⟩,⟨(R u107 Z2446 107),Z5972,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3614,(R (R Z6829 u28 28) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),Z4843,(R Z7705 u88 88),(R u7 Z720 7)⟩,⟨Z1737,(R (R Z5355 u90 90) u109 109),Z1737,Z1737⟩,⟨Z2719,(R (R Z6220 u75 75) u108 108),Z2719,Z2719⟩,⟨Z3813,(R (R Z6997 u28 28) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4099 u14 14) u78 78),(R Z7162 u119 119),(R u65 Z27 65)⟩,⟨Z971,(R (R Z4989 u14 14) u78 78),Z971,Z971⟩,⟨(R Z1975 u118 118),Z5642,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6508 u88 88),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z270,Z4414,(R Z7356 u28 28),Z270⟩,⟨Z1203,(R (R Z5087 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2255,Z5772,Z2255,Z2255⟩,⟨Z3447,(R Z6744 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z481,(R (R Z4738 u14 14) u78 78),(R Z7548 u108 108),Z481⟩,⟨(R u91 Z1580 91),Z5254,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z6865 u108 108),Z3649,Z3649⟩⟩,⟨⟨(R Z780 u14 14),Z4883,(R (R Z7763 u28 28) u108 108),(R Z780 u14 14)⟩,⟨Z1764,(R Z5376 u90 90),Z1764,Z1764⟩,⟨(R u62 Z2777 62),(R Z6280 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,(R Z7045 u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4134 u84 84),(R Z7207 u75 75),(R u1 Z43 1)⟩,⟨Z1056,(R (R Z5008 u14 14) u78 78),Z1056,Z1056⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5668,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z6568 u28 28) u119 119),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4488,(R Z7407 u108 108),(R u7 Z316 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5132 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2313,(R Z5830 u109 109),Z2313,Z2313⟩,⟨Z3517,Z6770,Z3517,Z3517⟩⟩,⟨⟨Z553,(R Z4761 u84 84),Z7599,Z553⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5286 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u52 52),Z6068,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3729,Z6895,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5513 u109 109),Z1818,Z1818⟩,⟨(R u57 Z2938 57),(R Z6333 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3886,Z7069,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4207,(R (R Z7251 u28 28) u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5036 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),Z5697,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z6632,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z333 71),Z4570,(R (R Z7449 u28 28) u108 108),(R u71 Z333 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5172 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2396 u78 78) u109 109),Z5862,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3564,Z6798,Z3564,Z3564⟩⟩,⟨⟨Z615,(R (R Z4791 u90 90) u109 109),(R Z7649 u28 28),Z615⟩,⟨(R u65 Z1698 65),(R Z5329 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),(R Z6168 u119 119),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3763,Z6953,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4936 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5538,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2959 121),Z6392,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4042,(R Z7097 u28 28),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4081 u14 14) u78 78),(R Z7131 u28 28),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),(R (R Z4974 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,Z5592,Z1931,Z1931⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6460,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4306 u90 90),(R Z7322 u28 28),(R Z192 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5066 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u108 108),Z5738,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3418,(R Z6731 u75 75),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z422 65),Z4690,(R Z7515 u88 88),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),(R Z5227 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,Z5980,Z2461,Z2461⟩,⟨Z3619,(R (R Z6835 u88 88) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z733 71),Z4849,(R (R Z7714 u88 88) u108 108),(R u71 Z733 71)⟩,⟨Z1746,(R Z5361 u90 90),Z1746,Z1746⟩,⟨Z2729,Z6240,Z2729,Z2729⟩,⟨Z3824,Z7010,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4104 u14 14) u78 78),(R Z7179 u75 75),(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4994 u14 14) u78 78) u109 109),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5653,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),(R Z6512 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z292,Z4420,Z7364,Z292⟩,⟨Z1235,(R (R Z5107 u84 84) u109 109),Z1235,Z1235⟩,⟨Z2259,Z5777,Z2259,Z2259⟩,⟨Z3472,(R Z6749 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4743 u14 14) u78 78) u109 109),Z7572,(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1584 91),(R Z5260 u109 109),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2535 121),(R Z6026 u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R (R Z6880 u108 108) u119 119),Z3663,Z3663⟩⟩,⟨⟨Z794,Z4888,(R Z7783 u108 108),Z794⟩,⟨Z1771,(R (R Z5390 u90 90) u109 109),Z1771,Z1771⟩,⟨(R u62 Z2790 62),Z6296,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3868,(R (R Z7052 u75 75) u119 119),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u84 84),(R (R Z7216 u75 75) u88 88),(R u65 Z63 65)⟩,⟨Z1070,(R (R Z5014 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u104 Z2067 104),(R Z5681 u109 109),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3320,(R Z6586 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z320 71),Z4512,Z7417,(R u71 Z320 71)⟩,⟨(R u91 Z1369 91),(R Z5142 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2320,(R Z5837 u109 109),Z2320,Z2320⟩,⟨Z3524,(R Z6778 u119 119),Z3524,Z3524⟩⟩,⟨⟨Z561,(R Z4768 u90 90),(R Z7608 u108 108),Z561⟩,⟨(R (R Z1654 u88 88) u128 128),Z5294,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2586 u52 52),Z6092,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3737,(R Z6910 u75 75),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z5521,Z1833,Z1833⟩,⟨(R u57 Z2942 57),(R Z6348 u119 119),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z3974 u14 14) u78 78),Z7073,(R (R Z3974 u14 14) u78 78),(R (R Z3974 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4216,(R Z7265 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R (R Z5041 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5703,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3359,(R Z6652 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),Z4587,Z7462,(R u7 Z337 7)⟩,⟨Z1461,(R Z5183 u84 84),Z1461,Z1461⟩,⟨Z2409,Z5898,Z2409,Z2409⟩,⟨Z3570,Z6803,Z3570,Z3570⟩⟩,⟨⟨Z625,(R Z4795 u90 90),Z7661,Z625⟩,⟨(R u65 Z1704 65),(R Z5336 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z6178 u75 75),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,⟨Z3778,Z6964,Z3778,Z3778⟩⟩,⟨⟨Z866,(R (R (R Z4941 u14 14) u78 78) u90 90),Z866,Z866⟩,⟨Z1882,Z5546,Z1882,Z1882⟩,⟨(R u121 Z2963 121),(R Z6408 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z4058 u14 14) u78 78) u90 90),(R Z7103 u108 108),(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4089 u14 14) u78 78) u109 109),Z7145,(R u1 Z18 1)⟩,⟨Z940,(R (R Z4979 u14 14) u78 78),Z940,Z940⟩,⟨(R u104 Z1952 104),Z5606,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6478 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4378,(R Z7332 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5071 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),Z5748,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3427,Z6735,Z3427,Z3427⟩⟩,⟨⟨Z440,Z4706,(R Z7523 u28 28),Z440⟩,⟨Z1556,Z5236,Z1556,Z1556⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5990 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3635,(R Z6842 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z746 71),Z4855,(R Z7735 u28 28),(R u71 Z746 71)⟩,⟨Z1755,(R Z5366 u90 90),Z1755,Z1755⟩,⟨Z2741,(R Z6252 u88 88),Z2741,Z2741⟩,⟨Z3835,(R Z7031 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4114 u14 14) u78 78),(R Z7188 u75 75),Z35⟩,⟨Z1032,(R (R Z4998 u14 14) u78 78),Z1032,Z1032⟩,⟨(R Z1998 u40 40),Z5658,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3229,(R (R Z6532 u88 88) u119 119),Z3229,Z3229⟩⟩,⟨⟨(R Z297 u78 78),Z4452,(R Z7384 u108 108),(R Z297 u78 78)⟩,⟨(R u57 Z1253 57),(R Z5113 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2264 u43 43),Z5788,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3500,(R (R Z6754 u28 28) u75 75),Z3500,Z3500⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z4747 u14 14) u78 78),(R (R Z7584 u88 88) u108 108),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1591 91),Z5266,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2544 121),(R Z6036 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3677,Z6887,Z3677,Z3677⟩⟩,⟨⟨Z804,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z7812 u108 108),Z804⟩,⟨(R Z1790 u43 43),(R (R Z5395 u90 90) u109 109),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2837,(R Z6308 u88 88),Z2837,Z2837⟩,⟨Z3876,(R Z7057 u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u84 84),(R (R Z7223 u75 75) u108 108),(R u65 Z67 65)⟩,⟨Z1075,(R (R Z5019 u14 14) u78 78),Z1075,Z1075⟩,⟨(R u104 Z2071 104),Z5687,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3324,Z6602,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z325 71),Z4532,(R Z7430 u108 108),(R u71 Z325 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R Z5153 u84 84),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u62 Z2354 62),Z5845,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3531,(R Z6783 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z584,(R Z4776 u109 109),Z7620,Z584⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z6112,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3753,Z6920,Z3753,Z3753⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4926 u14 14) u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1847 116),Z5526,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2946 57),(R Z6358 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3979 u84 84),(R Z7081 u119 119),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4231,(R (R Z7279 u75 75) u108 108),Z160⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5046 u14 14) u78 78),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2141,Z5712,Z2141,Z2141⟩,⟨Z3376,(R Z6672 u119 119),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z361 71),(R Z4627 u109 109),(R Z7475 u108 108),(R u71 Z361 71)⟩,⟨(R Z1471 u30 30),(R Z5196 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2426 u43 43),Z5956,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3595,Z6812,Z3595,Z3595⟩⟩,⟨⟨(R Z651 u109 109),Z4816,(R Z7682 u108 108),(R Z651 u109 109)⟩,⟨Z1720,(R Z5342 u90 90),Z1720,Z1720⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6192 u75 75) u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3787,(R Z6978 u108 108),Z3787,Z3787⟩⟩,⟨⟨Z877,(R (R (R Z4946 u14 14) u78 78) u90 90),Z877,Z877⟩,⟨Z1894,(R Z5561 u109 109),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4066 u14 14) u78 78),Z7111,(R (R Z4066 u14 14) u78 78),(R (R Z4066 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4072 u14 14) u78 78),(R Z7120 u88 88),(R u1 Z5 1)⟩,⟨Z889,(R (R Z4966 u14 14) u78 78),Z889,Z889⟩,⟨(R Z1919 u109 109),Z5576,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z3019 57),Z6428,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z165,Z4240,Z7298,Z165⟩,⟨Z1129,(R (R Z5056 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2159,(R Z5726 u109 109),Z2159,Z2159⟩,⟨Z3386,Z6717,Z3386,Z3386⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4656,Z7495,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1484,(R Z5202 u90 90),Z1484,Z1484⟩,⟨Z2435,Z5966,Z2435,Z2435⟩,⟨Z3611,Z6822,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z714 7),Z4838,(R (R (R Z7696 u28 28) u88 88) u119 119),(R u7 Z714 7)⟩,⟨Z1732,(R Z5351 u90 90),Z1732,Z1732⟩,⟨(R u116 Z2706 116),(R Z6208 u75 75),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3808,(R Z6993 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4095 u14 14) u78 78),(R Z7154 u108 108),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R (R Z4985 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1963 104),Z5634,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6500 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4399,(R Z7347 u88 88),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R (R (R Z5080 u84 84) u90 90) u109 109),Z1193,Z1193⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z5767 u109 109),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3443,Z6740,Z3443,Z3443⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4734 u14 14) u78 78),(R Z7535 u108 108),(R Z462 u14 14)⟩,⟨Z1577,Z5248,Z1577,Z1577⟩,⟨(R u104 Z2495 104),Z6002,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3644,(R Z6852 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z777,Z4866,(R (R Z7753 u28 28) u119 119),Z777⟩,⟨Z1760,(R Z5372 u90 90),Z1760,Z1760⟩,⟨(R (R Z2767 u118 118) u119 119),Z6268,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3859,(R Z7041 u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4120 u14 14) u78 78),(R Z7202 u75 75),(R u1 Z40 1)⟩,⟨Z1051,(R (R Z5005 u14 14) u78 78),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z5665,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3235 u64 64),(R Z6548 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4476,Z7403,(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),(R Z5127 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,(R Z5824 u109 109),Z2306,Z2306⟩,⟨Z3509,Z6764,Z3509,Z3509⟩⟩,⟨⟨Z548,(R Z4756 u84 84),(R (R Z7593 u28 28) u108 108),Z548⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨Z2556,Z6056,Z2556,Z2556⟩,⟨Z3712,Z6892,Z3712,Z3712⟩⟩,⟨⟨Z809,(R (R (R Z4911 u14 14) u78 78) u84 84),(R (R Z7850 u108 108) u119 119),Z809⟩,⟨(R u107 Z1805 107),(R Z5407 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2848 u56 56),Z6324,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3881,(R Z7064 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z87,(R Z4184 u84 84),(R (R (R Z7244 u75 75) u88 88) u108 108),Z87⟩,⟨Z1082,(R (R (R Z5032 u14 14) u78 78) u109 109),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5693,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3337,Z6620,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z330 71),Z4562,(R Z7445 u28 28),(R u71 Z330 71)⟩,⟨(R u91 Z1427 91),(R (R Z5167 u84 84) u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2386 126),Z5856,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,(R Z6795 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4785 u90 90),(R (R Z7639 u88 88) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u65 Z1692 65),Z5309,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z6132 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3759,(R Z6942 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4932 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5532,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2952 121),Z6370,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4022,(R Z7091 u108 108),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4077 u14 14) u78 78),(R (R Z7127 u88 88) u119 119),(R u1 Z10 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4971 u14 14) u78 78) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u109 109),Z5587,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6448 u119 119),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z189,(R (R Z4282 u90 90) u109 109),Z7314,Z189⟩,⟨(R u7 Z1139 7),(R Z5062 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨Z3413,Z6724,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),Z4672,(R Z7508 u108 108),(R u1 Z398 1)⟩,⟨Z1498,Z5222,Z1498,Z1498⟩,⟨(R Z2451 u109 109),Z5974,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3615,(R Z6831 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),Z4845,(R Z7706 u88 88),(R u7 Z722 7)⟩,⟨Z1740,(R Z5356 u90 90),Z1740,Z1740⟩,⟨Z2720,(R Z6224 u75 75),Z2720,Z2720⟩,⟨Z3817,Z7002,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4100 u14 14) u78 78),(R Z7167 u108 108),(R u65 Z28 65)⟩,⟨Z973,(R (R Z4990 u14 14) u78 78),Z973,Z973⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨(R u126 Z3198 126),(R Z6509 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z271 u14 14),Z4416,(R (R Z7358 u28 28) u108 108),(R Z271 u14 14)⟩,⟨(R Z1205 u56 56),(R Z5102 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2256,Z5773,Z2256,Z2256⟩,⟨Z3469,Z6745,Z3469,Z3469⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4739 u14 14) u78 78),(R Z7553 u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨Z1581,Z5256,Z1581,Z1581⟩,⟨(R u57 Z2512 57),(R Z6014 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z6868 u119 119),Z3651,Z3651⟩⟩,⟨⟨Z783,Z4884,(R (R (R Z7765 u28 28) u108 108) u119 119),Z783⟩,⟨Z1765,(R Z5377 u90 90),Z1765,Z1765⟩,⟨(R u62 Z2780 62),Z6284,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3863,(R Z7046 u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4135 u84 84),(R Z7208 u75 75),(R u1 Z44 1)⟩,⟨Z1058,(R (R Z5010 u14 14) u78 78),Z1058,Z1058⟩,⟨(R u104 Z2061 104),Z5670,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3317,Z6572,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z317 7),Z4492,(R Z7412 u88 88),(R u7 Z317 7)⟩,⟨(R Z1312 u28 28),(R Z5133 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2316,(R Z5831 u109 109),Z2316,Z2316⟩,⟨Z3519,Z6772,Z3519,Z3519⟩⟩,⟨⟨Z555,(R Z4762 u84 84),(R Z7601 u108 108),Z555⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5287 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),Z6076,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3732,(R Z6897 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R u57 Z2939 57),(R Z6334 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3895,Z7070,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4211,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5037 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5698,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3353,(R Z6638 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z334,Z4572,Z7455,Z334⟩,⟨Z1447,(R Z5176 u84 84),Z1447,Z1447⟩,⟨Z2401,Z5871,Z2401,Z2401⟩,⟨Z3566,Z6799,Z3566,Z3566⟩⟩,⟨⟨(R Z620 u14 14),(R Z4792 u90 90),Z7654,(R Z620 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5332 u90 90) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),(R Z6172 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3764,(R Z6955 u108 108),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z6400 u119 119),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4046,Z7099,Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4082 u14 14) u78 78),Z7138,(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4975 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1943,Z5596,Z1943,Z1943⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),Z6468,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z194,(R Z4308 u90 90),Z7326,Z194⟩,⟨(R u7 Z1146 7),(R Z5067 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2186 u108 108),Z5739,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3422,Z6732,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z430 65),Z4691,(R Z7516 u88 88),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),Z5231,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5984,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3620,(R Z6839 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z739 71),(R Z4851 u109 109),(R (R Z7719 u88 88) u108 108),(R u71 Z739 71)⟩,⟨Z1749,(R Z5362 u90 90),Z1749,Z1749⟩,⟨Z2731,Z6244,Z2731,Z2731⟩,⟨Z3825,Z7016,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4105 u14 14) u78 78),(R Z7182 u75 75),(R u65 Z32 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4995 u14 14) u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5655 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),(R (R Z6518 u88 88) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4422,(R Z7366 u108 108),(R Z294 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5109 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2260,Z5778,Z2260,Z2260⟩,⟨Z3489,(R Z6750 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4744 u14 14) u78 78),(R (R Z7578 u28 28) u88 88),(R (R Z492 u78 78) u90 90)⟩,⟨(R u91 Z1585 91),Z5261,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2538 121),(R Z6028 u119 119),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,(R Z6884 u75 75),Z3665,Z3665⟩⟩,⟨⟨Z801,Z4890,(R Z7791 u108 108),Z801⟩,⟨(R Z1787 u43 43),(R (R Z5391 u90 90) u109 109),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2792 62),Z6300,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3873,Z7053,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u84 84),(R (R Z7217 u28 28) u75 75),(R u65 Z64 65)⟩,⟨Z1072,(R (R Z5015 u14 14) u78 78),Z1072,Z1072⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5683 u109 109),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3321,(R Z6588 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R Z4523 u109 109),(R Z7419 u108 108),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),(R Z5144 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2321,Z5838,Z2321,Z2321⟩,⟨Z3525,Z6779,Z3525,Z3525⟩⟩,⟨⟨Z564,Z4772,Z7612,Z564⟩,⟨(R (R Z1656 u88 88) u128 128),Z5296,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u116 Z2589 116),(R Z6100 u119 119),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3738,(R Z6911 u75 75),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4923 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5522,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z2943 57),Z6350,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z3975 u14 14) u78 78),Z7075,(R (R Z3975 u14 14) u78 78),(R (R Z3975 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4223 u109 109),(R Z7266 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5042 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5704,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3372,(R Z6658 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),Z4588,(R Z7464 u108 108),(R u7 Z339 7)⟩,⟨Z1464,(R Z5188 u84 84),Z1464,Z1464⟩,⟨Z2415,Z5906,Z2415,Z2415⟩,⟨Z3589,(R Z6808 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4797 u90 90),(R Z7663 u108 108),(R (R Z647 u78 78) u109 109)⟩,⟨Z1706,(R Z5339 u90 90),Z1706,Z1706⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6180 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3780,Z6965,Z3780,Z3780⟩⟩,⟨⟨Z868,(R (R (R Z4942 u14 14) u78 78) u90 90),Z868,Z868⟩,⟨Z1885,Z5547,Z1885,Z1885⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6409 u28 28),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,⟨(R (R (R Z4059 u14 14) u78 78) u90 90),(R Z7106 u119 119),(R (R (R Z4059 u14 14) u78 78) u90 90),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4091 u14 14) u78 78) u109 109),Z7146,(R u65 Z19 65)⟩,⟨(R Z942 u27 27),(R (R Z4980 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u104 Z1954 104),Z5610,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6480 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4379,(R Z7333 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5072 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5749,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3428,Z6736,Z3428,Z3428⟩⟩,⟨⟨Z450,Z4716,(R Z7524 u28 28),Z450⟩,⟨Z1557,Z5241,Z1557,Z1557⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z5992 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3637,(R (R Z6844 u28 28) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z751 71),Z4861,(R Z7742 u28 28),(R u71 Z751 71)⟩,⟨Z1756,(R Z5367 u90 90),Z1756,Z1756⟩,⟨Z2744,(R Z6256 u28 28),Z2744,Z2744⟩,⟨Z3837,(R (R Z7033 u108 108) u119 119),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4115 u14 14) u78 78),(R (R Z7192 u28 28) u75 75),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5000 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5659,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3231,(R Z6536 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z298 u78 78),Z4464,(R Z7392 u108 108),(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5114 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2266 u43 43),(R Z5817 u109 109),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3501,(R Z6756 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z4749 u14 14) u78 78),(R Z7588 u28 28),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1592 91),Z5267,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2547 121),Z6044,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3680,Z6888,Z3680,Z3680⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z4907 u14 14) u78 78) u84 84),(R (R Z7814 u108 108) u119 119),(R Z805 u78 78)⟩,⟨(R Z1791 u43 43),(R (R Z5396 u90 90) u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2838,(R Z6312 u28 28),Z2838,Z2838⟩,⟨Z3877,Z7059,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4170 u84 84),(R Z7232 u75 75),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5020 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5688,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3325,Z6604,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z326 71),Z4534,(R (R Z7434 u28 28) u88 88),(R u71 Z326 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R Z5155 u84 84),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u62 Z2356 62),Z5846,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,Z6787,Z3534,Z3534⟩⟩,⟨⟨Z586,Z4778,(R Z7622 u119 119),Z586⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z6114,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3754,Z6926,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4927 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z5527,Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R Z6360 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z3986 u90 90),(R Z7084 u88 88),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨Z161,Z4232,(R (R Z7287 u75 75) u108 108),Z161⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5049 u14 14) u78 78),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2143,Z5713,Z2143,Z2143⟩,⟨Z3378,(R (R Z6698 u108 108) u119 119),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z362 71),(R Z4635 u109 109),(R Z7490 u88 88),(R u71 Z362 71)⟩,⟨(R Z1472 u30 30),(R Z5197 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2427 u43 43),Z5958,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3596,(R Z6814 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z705,Z4821,(R (R Z7689 u28 28) u88 88),Z705⟩,⟨Z1723,(R (R Z5344 u90 90) u109 109),Z1723,Z1723⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6196 u28 28) u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3789,(R (R Z6982 u28 28) u88 88),Z3789,Z3789⟩⟩,⟨⟨Z879,(R (R (R Z4947 u14 14) u78 78) u90 90),Z879,Z879⟩,⟨Z1895,(R Z5562 u109 109),Z1895,Z1895⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6416,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4067 u14 14) u78 78),Z7112,(R (R Z4067 u14 14) u78 78),(R (R Z4067 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4073 u14 14) u78 78),(R Z7121 u88 88),(R u1 Z6 1)⟩,⟨Z897,(R (R Z4967 u14 14) u78 78),Z897,Z897⟩,⟨Z1920,Z5582,Z1920,Z1920⟩,⟨(R u57 Z3020 57),(R Z6434 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z166,Z4248,Z7301,Z166⟩,⟨(R u7 Z1132 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2160,(R Z5728 u109 109),Z2160,Z2160⟩,⟨Z3388,Z6719,Z3388,Z3388⟩⟩,⟨⟨Z387,Z4659,(R Z7497 u108 108),Z387⟩,⟨Z1487,(R Z5204 u90 90),Z1487,Z1487⟩,⟨Z2437,Z5968,Z2437,Z2437⟩,⟨Z3612,Z6823,Z3612,Z3612⟩⟩,⟨⟨(R u7 Z716 7),Z4839,(R Z7699 u88 88),(R u7 Z716 7)⟩,⟨Z1734,(R Z5352 u90 90),Z1734,Z1734⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6212 u75 75),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3809,(R Z6994 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4096 u14 14) u78 78),Z7155,(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R (R Z4986 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z1965 104),Z5636,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z3181 62),(R Z6502 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4402,(R (R Z7349 u88 88) u108 108),(R Z268 u14 14)⟩,⟨Z1194,(R (R Z5081 u84 84) u90 90),Z1194,Z1194⟩,⟨Z2253,Z5768,Z2253,Z2253⟩,⟨Z3445,Z6741,Z3445,Z3445⟩⟩,⟨⟨Z464,(R (R (R Z4735 u14 14) u78 78) u90 90),Z7539,Z464⟩,⟨(R Z1578 u27 27),Z5251,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6004,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3645,Z6856,Z3645,Z3645⟩⟩,⟨⟨Z778,Z4867,(R (R Z7755 u28 28) u108 108),Z778⟩,⟨Z1761,(R (R Z5374 u90 90) u109 109),Z1761,Z1761⟩,⟨(R (R Z2769 u118 118) u119 119),Z6272,(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3860,(R (R Z7043 u28 28) u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4123 u84 84),(R Z7203 u75 75),(R u1 Z41 1)⟩,⟨Z1053,(R (R Z5006 u14 14) u78 78),Z1053,Z1053⟩,⟨(R u71 Z2021 71),Z5666,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R Z6554 u28 28) u108 108),(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R (R Z3258 u119 119) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4486,Z7404,(R u7 Z314 7)⟩,⟨Z1296,(R Z5128 u84 84),Z1296,Z1296⟩,⟨Z2308,(R Z5827 u109 109),Z2308,Z2308⟩,⟨Z3512,Z6767,Z3512,Z3512⟩⟩,⟨⟨Z550,(R Z4758 u84 84),(R Z7594 u28 28),Z550⟩,⟨Z1614,Z5275,Z1614,Z1614⟩,⟨Z2560,(R Z6060 u88 88),Z2560,Z2560⟩,⟨Z3713,Z6893,Z3713,Z3713⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u107 Z1808 107),(R Z5411 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2849 u56 56),Z6326,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3882,(R Z7067 u119 119),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,(R Z4187 u84 84),(R (R Z7249 u28 28) u75 75),Z88⟩,⟨Z1086,(R (R (R Z5034 u14 14) u78 78) u109 109),Z1086,Z1086⟩,⟨(R u104 Z2078 104),Z5694,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3341,(R Z6626 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z331 71),Z4566,(R Z7446 u28 28),(R u71 Z331 71)⟩,⟨(R u91 Z1430 91),(R (R Z5168 u84 84) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2388 126),Z5858,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z6796 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z4787 u90 90),(R Z7646 u28 28),(R (R Z597 u75 75) u108 108)⟩,⟨(R u65 Z1694 65),Z5312,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z6138,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3760,Z6947,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4933 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1857 104),(R Z5534 u109 109),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2953 121),Z6380,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4026,Z7095,Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4079 u14 14) u78 78),(R Z7129 u28 28),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),(R (R Z4972 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z5588,Z1924,Z1924⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6452 u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4291 u90 90),(R Z7316 u108 108),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5063 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,Z5734,Z2180,Z2180⟩,⟨Z3415,Z6725,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),Z4674,(R (R Z7512 u28 28) u88 88),(R u65 Z418 65)⟩,⟨Z1499,Z5223,Z1499,Z1499⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3616,(R Z6832 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),Z4847,(R (R Z7708 u88 88) u108 108),(R u7 Z723 7)⟩,⟨Z1743,(R Z5357 u90 90),Z1743,Z1743⟩,⟨Z2722,(R (R Z6232 u75 75) u119 119),Z2722,Z2722⟩,⟨Z3818,Z7003,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4102 u14 14) u78 78),(R (R Z7169 u108 108) u119 119),(R u65 Z29 65)⟩,⟨Z976,(R (R Z4991 u14 14) u78 78),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5648,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3199 126),(R Z6510 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z272 u14 14),Z4418,Z7362,(R Z272 u14 14)⟩,⟨(R Z1206 u56 56),(R Z5103 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2257,Z5774,Z2257,Z2257⟩,⟨Z3470,(R Z6747 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4740 u14 14) u78 78),(R Z7561 u108 108),(R (R Z489 u78 78) u90 90)⟩,⟨Z1582,Z5257,Z1582,Z1582⟩,⟨(R u57 Z2518 57),(R Z6016 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,(R Z6870 u108 108),Z3654,Z3654⟩⟩,⟨⟨Z790,Z4885,Z7769,Z790⟩,⟨Z1766,(R Z5380 u90 90),Z1766,Z1766⟩,⟨(R u62 Z2781 62),(R Z6292 u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3864,(R Z7047 u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4138 u84 84),(R Z7209 u75 75),(R u1 Z45 1)⟩,⟨Z1064,(R (R Z5011 u14 14) u78 78),Z1064,Z1064⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5671,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3318,Z6576,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z318 71),Z4508,(R Z7413 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5134 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2318,(R Z5833 u109 109),Z2318,Z2318⟩,⟨Z3521,Z6773,Z3521,Z3521⟩⟩,⟨⟨Z557,(R Z4764 u84 84),Z7605,Z557⟩,⟨Z1638,(R Z5288 u109 109),Z1638,Z1638⟩,⟨(R Z2584 u52 52),Z6080,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3733,Z6898,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1822,Z5517,Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z6336 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3931,(R Z7071 u88 88),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4212,(R Z7259 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5038 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R Z6640 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),Z4575,(R Z7457 u108 108),(R u7 Z335 7)⟩,⟨Z1458,(R Z5179 u84 84),Z1458,Z1458⟩,⟨Z2403,Z5875,Z2403,Z2403⟩,⟨Z3568,Z6800,Z3568,Z3568⟩⟩,⟨⟨(R Z621 u14 14),(R Z4793 u90 90),(R Z7656 u108 108),(R Z621 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5334 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),(R Z6174 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3775,(R Z6958 u119 119),Z3775,Z3775⟩⟩,⟨⟨Z859,(R (R (R Z4939 u14 14) u78 78) u90 90),Z859,Z859⟩,⟨Z1873,Z5544,Z1873,Z1873⟩,⟨(R u121 Z2961 121),Z6404,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4053 u14 14) u78 78),Z7100,(R (R Z4053 u14 14) u78 78),(R (R Z4053 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4083 u14 14) u78 78),Z7139,(R u1 Z16 1)⟩,⟨Z917,(R (R Z4977 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1945 u40 40),Z5603,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3124,Z6470,Z3124,Z3124⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4311 u90 90),(R Z7328 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5068 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z5741,Z2187,Z2187⟩,⟨Z3424,Z6733,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R (R Z7518 u88 88) u108 108),(R u65 Z431 65)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5233,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2477 u64 64),(R Z5986 u88 88),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3632,(R Z6840 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z740 71),Z4852,(R (R Z7727 u88 88) u108 108),(R u71 Z740 71)⟩,⟨Z1752,(R Z5363 u90 90),Z1752,Z1752⟩,⟨Z2735,Z6246,Z2735,Z2735⟩,⟨Z3830,Z7019,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4107 u14 14) u78 78),(R (R Z7184 u75 75) u108 108),(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4996 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5656,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z6520 u88 88) u108 108),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z4428,Z7370,(R Z295 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5110 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,Z5782,Z2261,Z2261⟩,⟨Z3491,(R Z6751 u75 75),Z3491,Z3491⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4745 u14 14) u78 78),(R Z7581 u88 88),(R Z514 u27 27)⟩,⟨(R u91 Z1586 91),Z5262,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2541 121),Z6030,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,Z6885,Z3668,Z3668⟩⟩,⟨⟨Z802,Z4900,Z7800,Z802⟩,⟨Z1788,(R (R Z5392 u90 90) u109 109),Z1788,Z1788⟩,⟨(R Z2795 u56 56),Z6301,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3874,Z7055,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4159 u84 84) u109 109),(R Z7220 u75 75),(R u65 Z65 65)⟩,⟨Z1073,(R (R Z5016 u14 14) u78 78),Z1073,Z1073⟩,⟨(R u104 Z2069 104),(R Z5685 u109 109),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3322,Z6592,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z322 71),(R Z4524 u109 109),Z7427,(R u71 Z322 71)⟩,⟨(R u91 Z1378 91),(R Z5146 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z5841,Z2348,Z2348⟩,⟨Z3528,Z6780,Z3528,Z3528⟩⟩,⟨⟨(R Z572 u28 28),Z4773,(R Z7614 u108 108),(R Z572 u28 28)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5297,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u116 Z2590 116),(R Z6104 u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3739,(R (R Z6913 u75 75) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4924 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5524 u109 109),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z2944 57),Z6352,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z3976 u14 14) u78 78),Z7076,(R (R Z3976 u14 14) u78 78),(R (R Z3976 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4227,(R (R Z7268 u75 75) u108 108),Z141⟩,⟨Z1110,(R (R Z5043 u14 14) u78 78),Z1110,Z1110⟩,⟨Z2136,Z5707,Z2136,Z2136⟩,⟨Z3373,(R Z6660 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),(R Z4624 u109 109),Z7468,(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),(R Z5189 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2417,(R Z5910 u88 88),Z2417,Z2417⟩,⟨Z3591,Z6810,Z3591,Z3591⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4798 u90 90),(R Z7669 u108 108),(R (R Z649 u78 78) u109 109)⟩,⟨Z1712,(R Z5340 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2694 116),(R Z6184 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3782,(R Z6967 u108 108),Z3782,Z3782⟩⟩,⟨⟨Z873,(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109),Z873,Z873⟩,⟨Z1888,Z5550,Z1888,Z1888⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R (R Z4060 u14 14) u78 78) u90 90),(R Z7107 u88 88),(R (R (R Z4060 u14 14) u78 78) u90 90),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4092 u14 14) u78 78) u109 109),(R Z7148 u108 108),(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R (R Z4981 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1957,Z5615,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6484,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4383,Z7337,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),Z5752,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3430,(R Z6737 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z456,Z4719,(R Z7525 u28 28),Z456⟩,⟨Z1562,Z5243,Z1562,Z1562⟩,⟨(R u104 Z2482 104),Z5996,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3639,(R (R Z6847 u28 28) u119 119),Z3639,Z3639⟩⟩,⟨⟨Z758,Z4862,(R (R Z7744 u28 28) u108 108),Z758⟩,⟨Z1757,(R Z5368 u90 90),Z1757,Z1757⟩,⟨Z2745,Z6260,Z2745,Z2745⟩,⟨Z3840,(R Z7037 u75 75),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4116 u14 14) u78 78),(R Z7195 u75 75),(R u1 Z37 1)⟩,⟨Z1046,(R (R Z5001 u14 14) u78 78),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5661,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z3232 u64 64),(R Z6538 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z4472,(R (R Z7394 u108 108) u119 119),(R u7 Z303 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5119 u84 84) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2267 u43 43),(R Z5818 u109 109),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3503,(R Z6757 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4750 u14 14) u78 78),(R Z7589 u28 28),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1597 91),(R Z5269 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2548 121),Z6046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z6889,Z3707,Z3707⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4908 u14 14) u78 78) u84 84),(R Z7827 u108 108),(R Z806 u78 78)⟩,⟨(R u107 Z1793 107),(R Z5397 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2839,Z6316,Z2839,Z2839⟩,⟨Z3878,Z7060,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4171 u84 84),(R (R Z7234 u75 75) u108 108),(R u65 Z69 65)⟩,⟨Z1077,(R (R (R Z5029 u14 14) u78 78) u109 109),Z1077,Z1077⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5689,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3326,Z6606,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),Z4540,(R Z7437 u88 88),(R u71 Z327 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R Z5156 u84 84),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u62 Z2360 62),Z5848,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3545,(R Z6789 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z589,Z4779,(R Z7627 u108 108),Z589⟩,⟨(R u1 Z1666 1),Z5305,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6116,Z2613,Z2613⟩,⟨Z3756,(R Z6928 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4929 u14 14) u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5528,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z2948 57),(R Z6362 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4002,Z7087,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z162,Z4234,(R (R (R Z7289 u75 75) u108 108) u119 119),Z162⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5050 u14 14) u78 78),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2149,Z5715,Z2149,Z2149⟩,⟨Z3382,(R (R Z6700 u108 108) u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4636 u109 109),(R Z7491 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1474,(R Z5198 u90 90),Z1474,Z1474⟩,⟨(R u107 Z2432 107),Z5960,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3608,(R Z6818 u88 88),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z707 7),Z4822,(R (R Z7690 u28 28) u88 88),(R u7 Z707 7)⟩,⟨Z1724,(R Z5346 u90 90),Z1724,Z1724⟩,⟨(R u116 Z2700 116),(R Z6200 u75 75),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3803,(R Z6985 u88 88),Z3803,Z3803⟩⟩,⟨⟨Z882,(R (R (R Z4948 u14 14) u78 78) u90 90),Z882,Z882⟩,⟨Z1897,(R Z5564 u109 109),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6420,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4068 u14 14) u78 78),(R Z7114 u108 108),(R (R Z4068 u14 14) u78 78),(R (R Z4068 u14 14) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4074 u14 14) u78 78),(R Z7122 u88 88),(R u1 Z7 1)⟩,⟨Z909,(R (R Z4968 u14 14) u78 78),Z909,Z909⟩,⟨(R Z1921 u109 109),Z5583,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z3029 57),(R Z6436 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z182,Z4251,(R Z7303 u108 108),Z182⟩,⟨(R u7 Z1135 7),(R Z5060 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R Z5730 u109 109),Z2161,Z2161⟩,⟨Z3390,(R Z6720 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R Z7500 u119 119),(R u1 Z389 1)⟩,⟨Z1495,(R Z5206 u90 90),Z1495,Z1495⟩,⟨(R u107 Z2444 107),Z5970,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3613,(R Z6825 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),Z4842,(R (R Z7701 u88 88) u108 108),(R u7 Z719 7)⟩,⟨Z1736,(R Z5353 u90 90),Z1736,Z1736⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6218 u75 75) u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3811,(R Z6995 u28 28),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4097 u14 14) u78 78),(R Z7159 u108 108),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z4987 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,Z5639,Z1968,Z1968⟩,⟨(R u62 Z3191 62),(R Z6506 u88 88),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z269 u14 14),Z4407,(R (R Z7352 u88 88) u119 119),(R Z269 u14 14)⟩,⟨Z1199,(R (R Z5086 u84 84) u90 90),Z1199,Z1199⟩,⟨Z2254,Z5770,Z2254,Z2254⟩,⟨Z3446,Z6742,Z3446,Z3446⟩⟩,⟨⟨Z470,(R (R Z4737 u14 14) u78 78),(R Z7542 u108 108),Z470⟩,⟨(R Z1579 u27 27),Z5252,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3647,(R Z6859 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z779 u14 14),(R Z4879 u109 109),(R (R Z7758 u28 28) u119 119),(R Z779 u14 14)⟩,⟨Z1762,(R Z5375 u90 90),Z1762,Z1762⟩,⟨(R Z2771 u119 119),(R Z6278 u108 108),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3861,(R Z7044 u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u84 84) u90 90),(R (R Z7204 u75 75) u88 88),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z5007 u14 14) u78 78),Z1054,Z1054⟩,⟨(R u104 Z2058 104),Z5667,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),(R Z6560 u28 28),(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4487,Z7405,(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5130 u84 84) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,(R Z5828 u109 109),Z2310,Z2310⟩,⟨Z3515,(R Z6769 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z551,(R (R Z4760 u84 84) u109 109),(R (R Z7596 u28 28) u119 119),Z551⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5285 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2579,(R Z6064 u28 28),Z2579,Z2579⟩,⟨Z3715,Z6894,Z3715,Z3715⟩⟩,⟨⟨Z811,(R (R (R Z4914 u14 14) u78 78) u84 84),Z811,Z811⟩,⟨Z1814,(R Z5417 u90 90),Z1814,Z1814⟩,⟨(R Z2850 u56 56),Z6328,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3883,Z7068,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4199,(R (R Z7250 u28 28) u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R (R Z5035 u14 14) u78 78) u109 109),Z1088,Z1088⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨Z3351,(R Z6628 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z332 71),Z4567,(R Z7447 u28 28),(R u71 Z332 71)⟩,⟨Z1439,(R (R Z5171 u84 84) u109 109),Z1439,Z1439⟩,⟨(R u126 Z2391 126),Z5859,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z6797,Z3563,Z3563⟩⟩,⟨⟨Z599,(R Z4789 u90 90),(R (R Z7648 u28 28) u108 108),Z599⟩,⟨(R u65 Z1695 65),(R Z5328 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u52 52),(R Z6154 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3762,Z6950,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4935 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z5536,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2958 121),(R Z6386 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4030,(R Z7096 u88 88),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4080 u14 14) u78 78),(R Z7130 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4973 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1930,Z5591,Z1930,Z1930⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6456 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4294 u90 90),Z7320,(R Z191 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5065 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u108 108),Z5737,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3417,(R Z6727 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z421 65),Z4688,(R Z7514 u88 88),(R u65 Z421 65)⟩,⟨(R u126 Z1530 126),Z5224,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2458,Z5978,Z2458,Z2458⟩,⟨Z3618,(R Z6833 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z725 7),Z4848,(R Z7712 u88 88),(R u7 Z725 7)⟩,⟨Z1744,(R Z5358 u90 90),Z1744,Z1744⟩,⟨Z2723,Z6236,Z2723,Z2723⟩,⟨Z3823,(R Z7005 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4103 u14 14) u78 78),(R Z7176 u75 75),(R u65 Z30 65)⟩,⟨Z982,(R (R Z4992 u14 14) u78 78),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5649,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),(R Z6511 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z289,Z4419,Z7363,Z289⟩,⟨(R Z1207 u56 56),(R Z5104 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2258,Z5775,Z2258,Z2258⟩,⟨Z3471,(R Z6748 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4741 u14 14) u78 78),(R Z7568 u28 28),(R Z490 u90 90)⟩,⟨Z1583,Z5258,Z1583,Z1583⟩,⟨(R u57 Z2522 57),Z6020,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3658,(R Z6878 u108 108),Z3658,Z3658⟩⟩,⟨⟨Z791,Z4887,(R Z7778 u108 108),Z791⟩,⟨Z1768,(R Z5381 u90 90),Z1768,Z1768⟩,⟨(R u62 Z2789 62),Z6294,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3866,(R (R Z7049 u75 75) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4142 u84 84),(R (R Z7211 u75 75) u108 108),(R u65 Z62 65)⟩,⟨Z1067,(R (R (R Z5013 u14 14) u78 78) u109 109),Z1067,Z1067⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5680 u109 109),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3319,Z6580,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z319 71),Z4511,Z7416,(R u71 Z319 71)⟩,⟨(R u91 Z1368 91),(R Z5138 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2319,(R Z5834 u109 109),Z2319,Z2319⟩,⟨Z3522,(R Z6775 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z559,(R Z4767 u84 84),Z7606,Z559⟩,⟨Z1644,Z5292,Z1644,Z1644⟩,⟨Z2585,(R Z6086 u108 108),Z2585,Z2585⟩,⟨Z3735,(R Z6900 u119 119),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1827,Z5520,Z1827,Z1827⟩,⟨(R u57 Z2941 57),Z6340,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3967,(R Z7072 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4215,(R (R Z7261 u75 75) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5040 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),Z5701,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z6644,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z336 7),Z4582,Z7461,(R u7 Z336 7)⟩,⟨Z1459,(R Z5181 u84 84),Z1459,Z1459⟩,⟨Z2404,Z5878,Z2404,Z2404⟩,⟨Z3569,(R Z6802 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z623 u14 14),(R Z4794 u90 90),Z7660,(R Z623 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5335 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6176 u75 75),Z2655,Z2655⟩,⟨Z3776,(R Z6961 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z864,(R (R (R Z4940 u14 14) u78 78) u90 90),Z864,Z864⟩,⟨Z1879,Z5545,Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z6406 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4055 u14 14) u78 78),Z7101,(R (R Z4055 u14 14) u78 78),(R (R Z4055 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4084 u14 14) u78 78),(R Z7141 u108 108),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R (R Z4978 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 Z1951 104),Z5604,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6472,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4372,(R Z7331 u119 119),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5069 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u108 108),Z5742,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3425,Z6734,Z3425,Z3425⟩⟩,⟨⟨(R Z436 u75 75),Z4704,(R (R Z7521 u88 88) u119 119),(R Z436 u75 75)⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5988 u88 88),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3633,(R Z6841 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z745 71),Z4853,(R (R (R Z7729 u88 88) u108 108) u119 119),(R u71 Z745 71)⟩,⟨Z1753,(R (R Z5365 u90 90) u109 109),Z1753,Z1753⟩,⟨Z2740,Z6248,Z2740,Z2740⟩,⟨Z3833,(R Z7023 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4108 u14 14) u78 78),(R (R Z7187 u75 75) u119 119),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4997 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5657,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3211,(R Z6524 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z296,Z4432,(R Z7379 u108 108),Z296⟩,⟨(R u57 Z1245 57),(R Z5111 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2262,Z5785,Z2262,Z2262⟩,⟨Z3498,(R (R Z6753 u75 75) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4746 u14 14) u78 78),(R Z7582 u88 88),(R Z515 u43 43)⟩,⟨(R u91 Z1590 91),Z5264,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2542 121),Z6032,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z6886,Z3670,Z3670⟩⟩,⟨⟨Z803,(R (R (R Z4904 u14 14) u78 78) u84 84),(R Z7804 u108 108),Z803⟩,⟨(R Z1789 u43 43),(R (R Z5393 u90 90) u109 109),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2836,Z6304,Z2836,Z2836⟩,⟨Z3875,Z7056,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u84 84),(R Z7221 u75 75),(R u65 Z66 65)⟩,⟨Z1074,(R (R Z5017 u14 14) u78 78),Z1074,Z1074⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5686 u109 109),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3323,(R Z6600 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z324 71),Z4528,Z7428,(R u71 Z324 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5151 u84 84),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u62 Z2351 62),Z5842,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3530,(R Z6782 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z583,Z4774,(R Z7619 u108 108),Z583⟩,⟨(R (R Z1658 u88 88) u128 128),Z5299,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2596,Z6108,Z2596,Z2596⟩,⟨Z3741,Z6918,Z3741,Z3741⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4925 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1845 104),Z5525,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2945 57),Z6356,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3978 u84 84),(R Z7078 u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨Z159,Z4230,(R (R Z7274 u75 75) u108 108),Z159⟩,⟨Z1119,(R (R Z5045 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2140,Z5710,Z2140,Z2140⟩,⟨Z3375,Z6664,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z342 7),(R Z4626 u109 109),(R Z7470 u108 108),(R u7 Z342 7)⟩,⟨(R Z1470 u30 30),(R Z5195 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),(R Z5950 u119 119),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3593,Z6811,Z3593,Z3593⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4814,(R Z7674 u108 108),(R (R Z650 u78 78) u109 109)⟩,⟨Z1714,(R Z5341 u90 90),Z1714,Z1714⟩,⟨(R u116 Z2695 116),(R Z6188 u75 75),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3783,Z6976,Z3783,Z3783⟩⟩,⟨⟨Z875,(R (R (R Z4945 u14 14) u78 78) u90 90),Z875,Z875⟩,⟨Z1893,(R Z5560 u109 109),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6411 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4065 u14 14) u78 78),Z7110,(R (R Z4065 u14 14) u78 78),(R (R Z4065 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4093 u14 14) u78 78),(R Z7151 u119 119),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),(R (R (R Z4983 u14 14) u78 78) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1959,(R Z5627 u109 109),Z1959,Z1959⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6492 u119 119),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4391 u109 109),(R Z7339 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5076 u84 84) u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z5762 u109 109),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3439,(R Z6738 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z460,Z4732,(R (R Z7530 u28 28) u119 119),Z460⟩,⟨Z1563,Z5246,Z1563,Z1563⟩,⟨Z2484,Z5998,Z2484,Z2484⟩,⟨Z3641,Z6849,Z3641,Z3641⟩⟩,⟨⟨Z764,Z4863,(R (R Z7747 u28 28) u119 119),Z764⟩,⟨Z1758,(R Z5369 u90 90),Z1758,Z1758⟩,⟨Z2764,Z6262,Z2764,Z2764⟩,⟨Z3854,(R Z7038 u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4117 u14 14) u78 78),(R Z7196 u75 75),(R u1 Z38 1)⟩,⟨Z1047,(R (R Z5002 u14 14) u78 78),Z1047,Z1047⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5662,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3233 u64 64),(R Z6542 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4474,Z7398,(R u7 Z304 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5121 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2299,(R Z5822 u109 109),Z2299,Z2299⟩,⟨Z3505,(R Z6758 u75 75),Z3505,Z3505⟩⟩,⟨⟨Z546,(R Z4751 u84 84),(R Z7590 u28 28),Z546⟩,⟨(R u91 Z1598 91),Z5270,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2550 121),Z6048,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,(R Z6890 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R Z807 u78 78),(R (R (R Z4909 u14 14) u78 78) u84 84),(R Z7837 u108 108),(R Z807 u78 78)⟩,⟨(R u107 Z1796 107),(R Z5401 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2842,Z6318,Z2842,Z2842⟩,⟨Z3879,Z7061,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4176 u84 84),(R (R (R Z7238 u28 28) u75 75) u88 88),(R u65 Z70 65)⟩,⟨Z1079,(R (R (R Z5030 u14 14) u78 78) u109 109),Z1079,Z1079⟩,⟨(R u104 Z2074 104),Z5691,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3328,Z6608,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z328 71),Z4546,(R Z7438 u88 88),(R u71 Z328 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5165 u84 84) u109 109),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R u62 Z2362 62),Z5852,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3546,Z6793,Z3546,Z3546⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4780,(R (R Z7629 u108 108) u119 119),(R (R Z594 u75 75) u108 108)⟩,⟨(R u1 Z1672 1),Z5306,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z6118,Z2630,Z2630⟩,⟨Z3757,Z6939,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4930 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1851 104),Z5530,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2950 121),(R Z6364 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4010,Z7088,Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z163,Z4238,Z7294,Z163⟩,⟨(R Z1127 u118 118),(R (R Z5052 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,Z5716,Z2151,Z2151⟩,⟨Z3384,(R Z6708 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z365 71),Z4651,Z7493,(R u71 Z365 71)⟩,⟨Z1476,(R (R Z5200 u90 90) u109 109),Z1476,Z1476⟩,⟨(R u107 Z2433 107),(R Z5962 u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3609,(R Z6819 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z710 7),Z4828,(R (R Z7691 u28 28) u88 88),(R u7 Z710 7)⟩,⟨Z1726,(R Z5347 u90 90),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6202 u75 75),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3805,(R Z6986 u88 88),Z3805,Z3805⟩⟩,⟨⟨Z884,(R (R (R Z4950 u14 14) u78 78) u90 90),Z884,Z884⟩,⟨Z1900,(R Z5565 u109 109),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6424,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4070 u14 14) u78 78),(R (R Z7118 u28 28) u88 88),(R (R Z4070 u14 14) u78 78),(R (R Z4070 u14 14) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35921 ok35921)
