import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301640244) (lf 90117) (lf 90117)) (node (lf 1351106279510409228) (lf 9150620994035402981440) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12544308438262509879364) (lf 882806693040783396) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3408169)) (node (node (lf 9887652990688889487364) (lf 139653278580836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855785096552530086) (lf 9371972930014716657754) (lf 855785096552530086) (lf 855785096552530086)) (lf 15101304993) (lf 3473755)) (node (node (lf 116558434312338) (lf 1008900880973856812) (lf 116558434312338) (lf 116558434312338)) (node (lf 5033746499) (lf 134702523793446) (lf 5033746499) (lf 5033746499)) (lf 17114718383) (lf 425995)) (node (node (lf 2617548835) (lf 1144030862041055284) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 7231790286609372577804) (lf 44535388921925) (lf 44535388921925)) (lf 1153055660864929980) (lf 10201415704))) (node (node (node (lf 873787397950750852) (lf 109964048269376) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 8707709974640019669132) (lf 9372062992111659581512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040009) (lf 909828290939273254) (lf 2040009) (lf 2040009)) (lf 3211569)) (node (node (lf 1187979) (lf 100059182432296) (lf 1187979) (lf 1187979)) (node (lf 104466222563482) (lf 1144039658134257764) (lf 104466222563482) (lf 104466222563482)) (lf 1876069) (lf 3457383)) (node (node (lf 12416393365) (lf 8265123224305089069100) (lf 12416393365) (lf 12416393365)) (node (lf 125908377182403) (lf 16443179078) (lf 125908377182403) (lf 125908377182403)) (lf 974947) (lf 16643981323)) (node (node (lf 55528357437477) (lf 126450951569460) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 7674584201973245181964) (lf 121509793849485) (lf 121509793849485)) (lf 17249018049) (lf 8412616101106624823320))) (node (node (node (lf 10000375941) (lf 13422641224) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381414416) (lf 9150621000632472748108) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 104576584816600607743361050) (lf 1071964475802632260) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3440961)) (node (node (lf 3288473609) (lf 1116998268757737512) (lf 3288473609) (lf 3288473609)) (node (lf 106115691372719) (lf 1103469879031496716) (lf 106115691372719) (lf 106115691372719)) (lf 15504007335) (lf 3391859)) (node (node (lf 14698143899) (lf 1026920777309929524) (lf 14698143899) (lf 14698143899)) (node (lf 12027736542807803314182) (lf 134703731163210) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 958549) (lf 136348770959412)) (node (node (lf 56628540153895) (lf 8412670160794827784246) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 828753600833699860) (lf 5302214727) (lf 5302214727)) (lf 3211529) (lf 12214255656))) (node (node (node (lf 79791760605869320014209030) (lf 136353669906516) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1466515) (lf 1026937270387376212) (lf 1466515) (lf 1466515)) (lf 15101305037) (lf 3457357)) (node (node (lf 1204243) (lf 1117012562409111592) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 134702523744288) (lf 106115691389105) (lf 106115691389105)) (lf 13355992207350703931434) (lf 3441021)) (node (node (lf 53330676293657) (lf 1117002666804314164) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027399305) (lf 828759097586614280) (lf 14027399305) (lf 14027399305)) (lf 17249018041) (lf 119853881704459)) (node (node (lf 1333091880732491784) (lf 8412634137495366893632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027448525) (lf 7231862355198526914592) (lf 14027448525) (lf 14027448525)) (lf 3227925) (lf 112161729380396)))) (node (node (node (node (lf 548875) (lf 17046683700) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 9150503904843137646664) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509764628) (lf 101166076379172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195179)) (node (node (lf 112711552868493) (lf 16643981418) (lf 112711552868493) (lf 112711552868493)) (node (lf 136352328261814) (lf 1117012562409242714) (lf 136352328261814) (lf 136352328261814)) (lf 141302345375905) (lf 3342687)) (node (node (lf 12282175635) (lf 7527091331768779194412) (lf 12282175635) (lf 12282175635)) (node (lf 124258371535043) (lf 1103496269055787046) (lf 124258371535043) (lf 124258371535043)) (lf 16040730801) (lf 13422362635)) (node (node (lf 11208532131) (lf 119853881704500) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140421) (lf 666609716973174796) (lf 51132727140421) (lf 51132727140421)) (lf 14093884496544902529086) (lf 83566373699608))) (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 9371900864724097204300) (lf 12819243183) (lf 12819243183)) (node (lf 15101239449) (lf 828759099868315690) (lf 15101239449) (lf 15101239449)) (lf 3424565)) (node (node (lf 1302667) (lf 116553870114856) (lf 1302667) (lf 1302667)) (node (lf 1581245) (lf 1103469878763061256) (lf 1581245) (lf 1581245)) (lf 13134604253569890156580) (lf 3457387)) (node (node (lf 1319065) (lf 8412724198492798189612) (lf 1319065) (lf 1319065)) (node (lf 117111747289221) (lf 134706147819630) (lf 117111747289221) (lf 117111747289221)) (lf 1007699) (lf 125351036780555)) (node (node (lf 55528894275589) (lf 139646433312820) (lf 55528894275589) (lf 55528894275589)) (node (lf 121509793800333) (lf 7453232280287582666764) (lf 121509793800333) (lf 121509793800333)) (lf 3187075) (lf 8412634115505134338072))) (node (node (node (lf 13221666949) (lf 119860458373196) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 9372062994310682837068) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698496154) (lf 114361558089808) (lf 14698496154) (lf 14698496154)) (lf 3195205)) (node (node (lf 5436219409) (lf 1026930672914726952) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117023) (lf 1103489670241091596) (lf 140200686117023) (lf 140200686117023)) (lf 16711999717) (lf 3375481)) (node (node (lf 2214846491) (lf 900825483422728244) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 6051162634893771505672) (lf 44535120453701) (lf 44535120453701)) (lf 2007253) (lf 1116992772475125814)) (node (node (lf 10847144912192639614982) (lf 9371900852629469298742) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 101165002440724) (lf 7449731143) (lf 7449731143)) (lf 3326217) (lf 14227767336))) (node (node (node (lf 109961364447364) (lf 126458467762266) (lf 109961364447364) (lf 109961364447364)) (node (lf 1387172460461588500) (lf 9150621005030519259220) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 69825498701915) (lf 3244369)) (node (node (lf 10403094675) (lf 1035953265466703912) (lf 10403094675) (lf 10403094675)) (node (lf 106115557171377) (lf 1103496268653133856) (lf 106115557171377) (lf 106115557171377)) (lf 1941677) (lf 3359103)) (node (node (lf 123705863954585) (lf 1008918473160097844) (lf 123705863954585) (lf 123705863954585)) (node (lf 99739700883462732043010058) (lf 936849886690279432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007707) (lf 10200875032)) (node (node (lf 1342130965958639626) (lf 8265096213702441074752) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15101206733) (lf 828759099197227040) (lf 15101206733) (lf 15101206733)) (lf 3293467) (lf 125355869110316)))) (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 981894677043822664) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098999269653250196) (lf 8781532974780047196196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326251)) (node (node (lf 7527046280383705464964) (lf 819749693805658152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819341491) (lf 9150612004428334268512) (lf 12819341491) (lf 12819341491)) (lf 7181475939) (lf 3514795)) (node (node (lf 1499283) (lf 8486421102795223040044) (lf 1499283) (lf 1499283)) (node (lf 46734412161093) (lf 134702523875376) (lf 46734412161093) (lf 46734412161093)) (lf 2105553) (lf 14228217940)) (node (node (lf 11476983971) (lf 1035951066443415604) (lf 11476983971) (lf 11476983971)) (node (lf 12249052440094493458444) (lf 828750301761896460) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 140754603065534) (lf 900803493190074392))) (node (node (node (lf 4630618117) (lf 136352327729216) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 9150566957436944203852) (lf 12819226791) (lf 12819226791)) (node (lf 16711950537) (lf 855785096081817648) (lf 16711950537) (lf 16711950537)) (lf 3359031)) (node (node (lf 1695919) (lf 126450682724392) (lf 1695919) (lf 1695919)) (node (lf 69823350956087) (lf 134702523547656) (lf 69823350956087) (lf 69823350956087)) (lf 125909316706469) (lf 3211631)) (node (node (lf 101715094446217) (lf 9371972904725949218860) (lf 101715094446217) (lf 101715094446217)) (node (lf 7822338331541218279556) (lf 134703328313412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 679987) (lf 900814492802809900)) (node (node (lf 94569074278532) (lf 9150449851752004452406) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854109071898132620) (lf 882806691430170636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3318163) (lf 9371900836136794882072))) (node (node (node (lf 319495) (lf 13691076684) (lf 319495) (lf 319495)) (node (lf 864788446912544912) (lf 9150566961834990714964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869901) (lf 1071967769371164742) (lf 6241869901) (lf 6241869901)) (lf 3260743)) (node (node (lf 14026940557) (lf 1035940071326973992) (lf 14026940557) (lf 14026940557)) (node (lf 17114325167) (lf 1103512759985618956) (lf 17114325167) (lf 17114325167)) (lf 2040037) (lf 3473785)) (node (node (lf 6375858207) (lf 105560230330420) (lf 6375858207) (lf 6375858207)) (node (lf 1477224663142137864) (lf 6051252706886319079432) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8523800679) (lf 109960491778120)) (node (node (lf 126456052433063) (lf 1026920777712959542) (lf 126456052433063) (lf 126456052433063)) (node (lf 130855844045002) (lf 7674728321559367811092) (lf 130855844045002) (lf 130855844045002)) (lf 3293453) (lf 15435874344))) (node (node (node (lf 221195) (lf 125359358771296) (lf 221195) (lf 221195)) (node (lf 1396180759362289702) (lf 9372062998708729348180) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 12913288357382577569822) (lf 3391829)) (node (node (lf 1220629) (lf 139646433312808) (lf 1220629) (lf 1220629)) (node (lf 141300197695665) (lf 101166076616740) (lf 141300197695665) (lf 141300197695665)) (lf 1957999) (lf 3506559)) (node (node (lf 123708011454617) (lf 1117004865827602484) (lf 123708011454617) (lf 123708011454617)) (node (lf 120410416455883) (lf 5682263784414951669772) (lf 120410416455883) (lf 120410416455883)) (lf 2105565) (lf 105563317338136)) (node (node (lf 1417261) (lf 9371900858127027437632) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 909828290536620064) (lf 14027399313) (lf 14027399313)) (lf 3277089) (lf 139649520484396)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 9150611991234194735176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745049) (lf 828759099599880230) (lf 1745049) (lf 1745049)) (lf 3457325)) (node (node (lf 253969) (lf 1008900880973791272) (lf 253969) (lf 253969)) (node (lf 12819259547) (lf 1144037459111002208) (lf 12819259547) (lf 12819259547)) (lf 15369789603) (lf 3457381)) (node (node (lf 18143619751945) (lf 8486457131592242069548) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042086981) (lf 1103496269726875696) (lf 55531042086981) (lf 55531042086981)) (lf 1153052362329948336) (lf 15033171979)) (node (node (lf 15235113123) (lf 1035953265466703924) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301387) (lf 828752500785184780) (lf 121510062301387) (lf 121510062301387)) (lf 2105599) (lf 7527172385566955733016))) (node (node (node (lf 9463472261) (lf 119860189937736) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 9371954907919625748556) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 1071957878195994672) (lf 52232909905995) (lf 52232909905995)) (lf 3162431)) (node (node (lf 2214731789) (lf 1035927976698888232) (lf 2214731789) (lf 2214731789)) (node (lf 12953575607) (lf 1103496267042521096) (lf 12953575607) (lf 12953575607)) (lf 1892455) (lf 3309935)) (node (node (lf 12416393353) (lf 900819985864507444) (lf 12416393353) (lf 12416393353)) (node (lf 8412670172896167501956) (lf 134704133701702) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859763) (lf 1116987274916986924)) (node (node (lf 1026915284114751620) (lf 8412634131997808754742) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 828750302298767380) (lf 5436465227) (lf 5436465227)) (lf 3514795) (lf 1116976278525526040))) (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499315) (lf 1008922871877861460) (lf 1499315) (lf 1499315)) (lf 15101305051) (lf 3162443)) (node (node (lf 11879587985) (lf 116555346772008) (lf 11879587985) (lf 11879587985)) (node (lf 35738356162593) (lf 1103489670777962516) (lf 35738356162593) (lf 35738356162593)) (lf 61030076604459) (lf 3219847)) (node (node (lf 1302683) (lf 954873077803057204) (lf 1302683) (lf 1302683)) (node (lf 13490495625) (lf 738665110377365512) (lf 13490495625) (lf 13490495625)) (lf 206716307161204) (lf 112157300195339)) (node (node (lf 26940786663433) (lf 1144014369366818870) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396576851988690042896) (lf 7453250302382673575962) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244303) (lf 11543150636))) (node (node (node (lf 1269899) (lf 139653010145376) (lf 1269899) (lf 1269899)) (node (lf 12416639143) (lf 9150593986731289870426) (lf 12416639143) (lf 12416639143)) (lf 1585320401457348688) (lf 3539285)) (node (node (lf 117108257235091) (lf 900814488306352172) (lf 117108257235091) (lf 117108257235091)) (node (lf 9445602264933327044768) (lf 1103492970386636836) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 17114718439) (lf 83565568262155)) (node (node (lf 1008911880453079192) (lf 1026937269984591924) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 981897982156300426) (lf 6272559594774731063308) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007229) (lf 119856968712216)) (node (node (lf 26941055082509) (lf 8486529200181396406336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 828755800930730020) (lf 1744981) (lf 1744981)) (lf 3227943) (lf 13690830900))))) (node (node (node (node (node (lf 286725) (lf 15435874356) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 1144019866924957760) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879316) (lf 101166076182564) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3457321)) (node (node (lf 9887797105876965343236) (lf 15435907174) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106115288719513) (lf 1035947768177016922) (lf 106115288719513) (lf 106115288719513)) (lf 123709890896033) (lf 3490139)) (node (node (lf 954846693886673028) (lf 1035922479140732972) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 1103486373450989606) (lf 13624713411) (lf 13624713411)) (lf 1144045712428351662) (lf 1138740)) (node (node (lf 2885984291) (lf 1008926169741606964) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 666609715362562060) (lf 44535388921869) (lf 44535388921869)) (lf 2089087) (lf 136349643374616))) (node (node (node (lf 1089541) (lf 112163071557696) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 8486457149184428113996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646745) (lf 936849888703545382) (lf 1646745) (lf 1646745)) (lf 3244337)) (node (node (lf 1302673) (lf 105557411659816) (lf 1302673) (lf 1302673)) (node (lf 104466222497946) (lf 9372063007504822370404) (lf 104466222497946) (lf 104466222497946)) (lf 55531981545509) (lf 3359083)) (node (node (lf 1253525) (lf 981879283881033772) (lf 1253525) (lf 1253525)) (node (lf 117111747322053) (lf 134703731900490) (lf 117111747322053) (lf 117111747322053)) (lf 974931) (lf 17046683659)) (node (node (lf 55528894308389) (lf 1117019159478976564) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301381) (lf 738667311011233804) (lf 121510062301381) (lf 121510062301381)) (lf 2105569) (lf 9150485864056349065240))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381381648) (lf 9371981929517390020684) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 121510733373595) (lf 114361557975110) (lf 121510733373595) (lf 121510733373595)) (lf 3522881)) (node (node (lf 5435957257) (lf 1144019866924613672) (lf 5435957257) (lf 5435957257)) (node (lf 106115691372703) (lf 1103472078054785036) (lf 106115691372703) (lf 106115691372703)) (lf 16040911015) (lf 3424627)) (node (node (lf 14698111123) (lf 1035927976698888244) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106405347334) (lf 1103512764146368586) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 958517) (lf 139646432870411)) (node (node (lf 10846928731713944436742) (lf 8486457137089800208438) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6375989323) (lf 6494019607249497178132) (lf 6375989323) (lf 6375989323)) (lf 3227913) (lf 12885426216))) (node (node (node (lf 83572548509828) (lf 139652204838996) (lf 83572548509828) (lf 83572548509828)) (node (lf 1387172460461703204) (lf 9150611997831264501844) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 14832804045) (lf 3490125)) (node (node (lf 1812111379) (lf 1144034160575987752) (lf 1812111379) (lf 1812111379)) (node (lf 106115691389089) (lf 101165808181280) (lf 106115691389089) (lf 106115691389089)) (lf 109412288176132714901618730) (lf 3473789)) (node (node (lf 10625612834976808763408) (lf 1144024264971190324) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1646729) (lf 855785093397463048) (lf 1646729) (lf 1646729)) (lf 2039993) (lf 125351439925259)) (node (node (lf 1400875) (lf 8486421113790339317824) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 738678306127511584) (lf 14027448521) (lf 14027448521)) (lf 3490073) (lf 116559775957036)))) (node (node (node (node (lf 548899) (lf 105565330604086) (lf 548899) (lf 548899)) (node (lf 130303739125901) (lf 8412670170690432434248) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832804037) (lf 882795691616272420) (lf 14832804037) (lf 14832804037)) (lf 3244331)) (node (node (lf 112711552835717) (lf 17046683754) (lf 112711552835717) (lf 112711552835717)) (node (lf 136351858475160) (lf 1144034160576118874) (lf 136351858475160) (lf 136351858475160)) (lf 1153045214430625952) (lf 3408225)) (node (node (lf 1253523) (lf 7822239236948668891180) (lf 1253523) (lf 1253523)) (node (lf 1613893) (lf 134701315244070) (lf 1613893) (lf 1613893)) (lf 1941713) (lf 13690830859)) (node (node (lf 11476967587) (lf 1117012562409111604) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 8781316788803793485836) (lf 44535388872717) (lf 44535388872717)) (lf 14093884496544902398014) (lf 1026904284635398168))) (node (node (node (lf 4630585349) (lf 125357211287616) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 8265123241897275113548) (lf 11745452199) (lf 11745452199)) (node (lf 16711852233) (lf 7453367404769078444074) (lf 16711852233) (lf 16711852233)) (lf 3473717)) (node (node (lf 1695883) (lf 119852807651368) (lf 1695883) (lf 1695883)) (node (lf 1548461) (lf 1103472077786349576) (lf 1548461) (lf 1548461)) (lf 1603345245796859940) (lf 3506539)) (node (node (lf 12416393353) (lf 1008900881645305900) (lf 12416393353) (lf 12416393353)) (node (lf 125907840311429) (lf 1103489673596534846) (lf 125907840311429) (lf 125907840311429)) (lf 1007667) (lf 7113867275)) (node (node (lf 88255274378863047984037892) (lf 1144050653250650164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132676) (lf 828755799320117260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3195139) (lf 9150503878454858579992))) (node (node (node (lf 13221798021) (lf 123158993305676) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 8412697198885266473044) (lf 12953460909) (lf 12953460909)) (node (lf 1810525) (lf 936856480941473860) (lf 1810525) (lf 1810525)) (lf 3162439)) (node (node (lf 9731940489) (lf 954875276826345512) (lf 9731940489) (lf 9731940489)) (node (lf 12819292335) (lf 134699570216972) (lf 12819292335) (lf 12819292335)) (lf 2040039) (lf 3408249)) (node (node (lf 4228128799) (lf 918839882200645684) (lf 4228128799) (lf 4228128799)) (node (lf 40136939708425) (lf 828739306377019400) (lf 40136939708425) (lf 40136939708425)) (lf 8523817079) (lf 900825487919087680)) (node (node (lf 100067236438178) (lf 9150566945342316298294) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449862223) (lf 936849887495585812) (lf 7449862223) (lf 7449862223)) (lf 3178765) (lf 14630469672))) (node (node (node (lf 109961364504713) (lf 14630600794) (lf 109961364504713) (lf 109961364504713)) (node (lf 1499191) (lf 9371981933915436531796) (lf 1499191) (lf 1499191)) (lf 69825498701855) (lf 3293521)) (node (node (lf 1269907) (lf 1117018059967332392) (lf 1269907) (lf 1269907)) (node (lf 106115557171361) (lf 1103475378200330276) (lf 106115557171361) (lf 106115557171361)) (lf 15906676941) (lf 3383707)) (node (node (lf 123708011454623) (lf 1026932871938015284) (lf 123708011454623) (lf 123708011454623)) (node (lf 99740291179273090748661770) (lf 101164197330952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 208915397509212) (lf 94568200896536)) (node (node (lf 11745468587) (lf 8412670166292385923136) (lf 11745468587) (lf 11745468587)) (node (lf 123709085556881) (lf 855785095008075808) (lf 123709085556881) (lf 123709085556881)) (lf 3178785) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 119858981978166) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 9150566955237920948296) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843413) (lf 936838887815823396) (lf 1843413) (lf 1843413)) (lf 3375405)) (node (node (lf 918828891648401546) (lf 864785690750451752) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819341467) (lf 9371972933313251541088) (lf 12819341467) (lf 12819341467)) (lf 7181492323) (lf 3375461)) (node (node (lf 1499295) (lf 9150503889449974857772) (lf 1499295) (lf 1499295)) (node (lf 55530505183301) (lf 1103486374122078256) (lf 55530505183301) (lf 55530505183301)) (lf 2105521) (lf 14630469643)) (node (node (lf 12013854883) (lf 123152416636980) (lf 12013854883) (lf 12013854883)) (node (lf 12249052438445024641036) (lf 6125057699778824273932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17181958334) (lf 1026904284635496472))) (node (node (node (lf 2483200005) (lf 139650862661696) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 9371927886321861476428) (lf 16040452263) (lf 16040452263)) (node (lf 16711950489) (lf 882806693846089776) (lf 16711950489) (lf 16711950489)) (lf 3408183)) (node (node (lf 927837191354318986) (lf 136347495333928) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 69823350956063) (lf 1103486371437723656) (lf 69823350956063) (lf 69823350956063)) (lf 15906676901) (lf 3244399)) (node (node (lf 10268876937) (lf 1116987273641803820) (lf 10268876937) (lf 10268876937)) (node (lf 8412634141899923931268) (lf 1103496271069052996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 111830139851395718072385586) (lf 918828887084204043)) (node (node (lf 125355869642914) (lf 9371810780636921724982) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854107422429315212) (lf 101164465569804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3350935) (lf 9150566928849641881624))) (node (node (node (lf 581639) (lf 136353133035596) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 9371927890719907987540) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 114355518177350) (lf 6510321749) (lf 6510321749)) (lf 3293511)) (node (node (lf 10805715081) (lf 1117004865827602472) (lf 10805715081) (lf 10805715081)) (node (lf 17114325151) (lf 1103472078591655956) (lf 17114325151) (lf 17114325151)) (lf 1876169) (lf 3506553)) (node (node (lf 10805829787) (lf 1116998268757737524) (lf 10805829787) (lf 10805829787)) (node (lf 14027399365) (lf 828750301493461000) (lf 14027399365) (lf 14027399365)) (lf 8523800631) (lf 1117002668079775816)) (node (node (lf 1035927981531652258) (lf 9371972910223507357750) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1712209) (lf 7674755343157132083220) (lf 1712209) (lf 1712209)) (lf 3326221) (lf 868392))) (node (node (node (lf 352267) (lf 126458870415456) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 8412724223781565628506) (lf 101717107957927) (lf 101717107957927)) (lf 1843297) (lf 3424597)) (node (node (lf 46732801122323) (lf 1144050653250650152) (lf 46732801122323) (lf 46732801122323)) (node (lf 7121298999747529801888) (lf 1103486373316771876) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826438324327) (lf 3539327)) (node (node (lf 123708011454609) (lf 1144026463994478644) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410282221763) (lf 5903624713299868942348) (lf 120410282221763) (lf 120410282221763)) (lf 2105533) (lf 109961363914776)) (node (node (lf 26941055131685) (lf 8412697187890150195264) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206673) (lf 936849888300892192) (lf 15101206673) (lf 15101206673)) (lf 3195173) (lf 12214255668)))) (node (node (node (node (lf 1335443) (lf 12214681654) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 9371972920119112007752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843401) (lf 855785095410728998) (lf 1843401) (lf 1843401)) (lf 3506477)) (node (node (lf 647185) (lf 1035922479140667432) (lf 647185) (lf 647185)) (node (lf 12819194011) (lf 9372063005305799114848) (lf 12819194011) (lf 12819194011)) (lf 15504007363) (lf 3506533)) (node (node (lf 153933775577108) (lf 954857686116761644) (lf 153933775577108) (lf 153933775577108)) (node (lf 97926090784102505085681668) (lf 134701986332720) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 958563) (lf 15301640203)) (node (node (lf 1351717) (lf 125351439925300) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 7010501415318493364236) (lf 114912724082829) (lf 114912724082829)) (lf 17249067233) (lf 7822320290746845429784))) (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605737) (lf 8486529206778466173004) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232909840411) (lf 107764488126532) (lf 52232909840411) (lf 52232909840411)) (lf 3277119)) (node (node (lf 3288473613) (lf 100062672109608) (lf 3288473613) (lf 3288473613)) (node (lf 12953575599) (lf 134699301978120) (lf 12953575599) (lf 12953575599)) (lf 61029808136231) (lf 3342703)) (node (node (lf 1269787) (lf 918834384642424884) (lf 1269787) (lf 1269787)) (node (lf 56630151028807) (lf 16442441798) (lf 56630151028807) (lf 56630151028807)) (lf 16376414386) (lf 116553870114827)) (node (node (lf 125355869642884) (lf 9150503894947532996662) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 6272631656766815633428) (lf 5436465223) (lf 5436465223)) (lf 3547567) (lf 1143997876692402200))) (node (node (node (lf 79790579942186610048679940) (lf 125358553464916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388643) (lf 9150593983432754987092) (lf 12282388643) (lf 12282388643)) (lf 14832853205) (lf 3195211)) (node (node (lf 14027071633) (lf 1144030862041055272) (lf 14027071633) (lf 14027071633)) (node (lf 175926223028272) (lf 882786899080019988) (lf 175926223028272) (lf 175926223028272)) (lf 13355992209000575549514) (lf 3375485)) (node (node (lf 12819095707) (lf 981894675969933364) (lf 12819095707) (lf 12819095707)) (node (lf 13490495625) (lf 7674584199774221926408) (lf 13490495625) (lf 13490495625)) (lf 206716307161204) (lf 1026937269984591883)) (node (node (lf 26940786647049) (lf 8486403099391829803072) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502292496) (lf 936849887898239002) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260687) (lf 100067101294636))) (node (node (node (lf 1400971) (lf 126459138850916) (lf 1400971) (lf 1400971)) (node (lf 12819292339) (lf 9371954915616207143002) (lf 12819292339) (lf 12819292339)) (lf 1585320401457348640) (lf 3359067)) (node (node (lf 117108257235077) (lf 918828887084269612) (lf 117108257235077) (lf 117108257235077)) (node (lf 9445602263833815416992) (lf 1103496268921569316) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040911055) (lf 327691)) (node (node (lf 1008911880453079184) (lf 1035944469373550644) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981896882577490058) (lf 6493920523659648335884) (lf 981896882577490058) (lf 981896882577490058)) (lf 1941725) (lf 123155503644696)) (node (node (lf 11068262641749675245580) (lf 1026926275271098432) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995625029) (lf 7453250307880231714852) (lf 51132995625029) (lf 51132995625029)) (lf 3260711) (lf 14227767348))))) (node (node (node (node (node (lf 548869) (lf 868404) (lf 548869) (lf 548869)) (node (lf 103915728511147) (lf 9372062987713613070400) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308434414017740820) (lf 909828290805055524) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522857)) (node (node (lf 81000834017446539126980612) (lf 136354877866086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136902151184567) (lf 9150621008329054142554) (lf 136902151184567) (lf 136902151184567)) (lf 17248821457) (lf 3277151)) (node (node (lf 116558232961156) (lf 1116987273641361452) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 1103489671985922086) (lf 15235326147) (lf 15235326147)) (lf 1958097) (lf 12214255627)) (node (node (lf 2886000675) (lf 1026940568519524404) (lf 2886000675) (lf 2886000675)) (node (lf 51132458688581) (lf 7453151215494289850380) (lf 51132458688581) (lf 51132458688581)) (lf 69826438225983) (lf 139648178307096))) (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 954875278302806092) (lf 11879702699) (lf 11879702699)) (node (lf 2039961) (lf 101166210596902) (lf 2039961) (lf 2039961)) (lf 3309873)) (node (node (lf 1433745) (lf 109955995041832) (lf 1433745) (lf 1433745)) (node (lf 103366039781530) (lf 1144040757645885542) (lf 103366039781530) (lf 103366039781530)) (lf 1603345245797105732) (lf 3391851)) (node (node (lf 10805780617) (lf 9150566939844758159404) (lf 10805780617) (lf 10805780617)) (node (lf 112713432342661) (lf 134704134553680) (lf 112713432342661) (lf 112713432342661)) (lf 974899) (lf 94560953106443)) (node (node (lf 29140078338053) (lf 1144040757645852724) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912724033677) (lf 8781388846397831544844) (lf 114912724033677) (lf 114912724033677)) (lf 2105537) (lf 9371846792941266337816))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1117004865827848268) (lf 11879702701) (lf 11879702701)) (node (lf 14765744330) (lf 130854232637510) (lf 14765744330) (lf 14765744330)) (lf 3547567)) (node (node (lf 3288604689) (lf 918844280247222312) (lf 3288604689) (lf 3288604689)) (node (lf 140200686117047) (lf 1103473177566429196) (lf 140200686117047) (lf 140200686117047)) (lf 130857387704486) (lf 3473779)) (node (node (lf 981871590588432522) (lf 100062672109620) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12027736546106338197510) (lf 134704133816400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2040053) (lf 981884780365135883)) (node (node (lf 10847144904496058220550) (lf 954863183674900534) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449731147) (lf 828759098391920660) (lf 7449731147) (lf 7449731147)) (lf 3260681) (lf 13422362664))) (node (node (node (lf 900803498022609028) (lf 123159932829786) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1387172460461703188) (lf 9371972926716181774420) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1008927827197329612) (lf 3178833)) (node (node (lf 3422724115) (lf 1026943867054456872) (lf 3422724115) (lf 3422724115)) (node (lf 141300197744825) (lf 1103489671583268896) (lf 141300197744825) (lf 141300197744825)) (lf 1941733) (lf 3506557)) (node (node (lf 10625756950164884619280) (lf 954875276826345524) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 882806691161735176) (lf 1663051) (lf 1663051)) (lf 1040507) (lf 1144039658134208523)) (node (node (lf 1342096881098178570) (lf 9150503900445091135552) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 15101206735) (lf 828753601639006240) (lf 15101206735) (lf 15101206735)) (lf 3195163) (lf 119858310889516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109963377180726) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 954873079279550536) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832803989) (lf 7674728330355460833316) (lf 14832803989) (lf 14832803989)) (lf 3260715)) (node (node (lf 774698310208405636) (lf 139654620758136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1116998273120780440) (lf 9372063002007264231514) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1859683) (lf 3440993)) (node (node (lf 1302681) (lf 8412535047308448284716) (lf 1302681) (lf 1302681)) (node (lf 55530236715075) (lf 134702523826218) (lf 55530236715075) (lf 55530236715075)) (lf 1941681) (lf 13691347020)) (node (node (lf 12013838499) (lf 1144034160575987764) (lf 12013838499) (lf 12013838499)) (node (lf 12249052440094493458500) (lf 6051225687487578062860) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 141304358887615) (lf 774702702281457688))) (node (node (node (lf 1409392645) (lf 126456722931776) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 8412697194487219961932) (lf 12819226795) (lf 12819226795)) (node (lf 14295834777) (lf 7674755355251759988778) (lf 14295834777) (lf 14295834777)) (lf 3506485)) (node (node (lf 1433759) (lf 123151745187880) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 1103473177297993736) (lf 12953559213) (lf 12953559213)) (lf 15369789637) (lf 3539307)) (node (node (lf 1253513) (lf 9150593961442522431532) (lf 1253513) (lf 1253513)) (node (lf 125908377182341) (lf 134702925660222) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 136348770959400)) (node (node (lf 125905692565667) (lf 7527136373262611120182) (lf 125905692565667) (lf 125905692565667)) (node (lf 8117504253868195217548) (lf 7453250294686092181516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227907) (lf 8412670144302153367576))) (node (node (node (lf 7231862348606289805445) (lf 125358016593996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879686289) (lf 8486484175180238897236) (lf 11879686289) (lf 11879686289)) (node (lf 6510321755) (lf 8781587035567761784900) (lf 6510321755) (lf 6510321755)) (lf 3211591)) (node (node (lf 10805715085) (lf 981896874993221672) (lf 10805715085) (lf 10805715085)) (node (lf 12819292319) (lf 1103496267310956556) (lf 12819292319) (lf 12819292319)) (lf 1892553) (lf 3424633)) (node (node (lf 6375612447) (lf 954868679756480564) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 828743704423596040) (lf 44535120453641) (lf 44535120453641)) (lf 8121147495) (lf 918844284475113544)) (node (node (lf 126455515504802) (lf 1008906379203444790) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448523) (lf 101165002637332) (lf 14027448523) (lf 14027448523)) (lf 3195149) (lf 15033172008))) (node (node (node (lf 1138699) (lf 136354072559706) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 1117009263874359380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825364451359) (lf 3342673)) (node (node (lf 1466515) (lf 1144039658134208552) (lf 1466515) (lf 1466515)) (node (lf 106115557105825) (lf 1103478676735262756) (lf 106115557105825) (lf 106115557105825)) (lf 15906676909) (lf 3408255)) (node (node (lf 106113677861009) (lf 1035940071326974004) (lf 106113677861009) (lf 106113677861009)) (node (lf 99740291233317385788735498) (lf 1071957875511640072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105589) (lf 10200973336)) (node (node (lf 11611234467) (lf 954868681233039424) (lf 11611234467) (lf 11611234467)) (node (lf 14027432081) (lf 882806692772347936) (lf 14027432081) (lf 14027432081)) (lf 3211553) (lf 11543593004)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 9371927884122838220872) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745097) (lf 936838888755429412) (lf 1745097) (lf 1745097)) (lf 3391789)) (node (node (lf 918828891447050372) (lf 900814488306286632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12684976283) (lf 9150621011627589025888) (lf 12684976283) (lf 12684976283)) (lf 15504023779) (lf 3391845)) (node (node (lf 100066162573458) (lf 9371864818334892130348) (lf 100066162573458) (lf 100066162573458)) (node (lf 55531042054213) (lf 1103489672657010736) (lf 55531042054213) (lf 55531042054213)) (lf 1712305) (lf 14630871130)) (node (node (lf 15235080355) (lf 1117015860944044084) (lf 15235080355) (lf 15235080355)) (node (lf 12249052440094493409292) (lf 6272631652368769122316) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 17114710206) (lf 7822239225953552613400))) (node (node (node (lf 4630683653) (lf 112163608428616) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 1008918473831350348) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867118911640) (lf 101166881488944) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3424567)) (node (node (lf 1187857) (lf 139646432870440) (lf 1187857) (lf 1187857)) (node (lf 1432179870104207390) (lf 1103489669972656136) (lf 1432179870104207390) (lf 1432179870104207390)) (lf 15369543845) (lf 3260783)) (node (node (lf 10805780617) (lf 1144008871808679980) (lf 10805780617) (lf 10805780617)) (node (lf 8412670170696942895236) (lf 134703328510020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007267) (lf 1026915279751708683)) (node (node (lf 1026915284114751620) (lf 9150485880549023481910) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898083468) (lf 909828289194442764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3416479) (lf 9150611964845915668504))) (node (node (node (lf 1122313) (lf 139651667968076) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 8412724220483030745172) (lf 3691421747) (lf 3691421747)) (lf 6510321741) (lf 3342663)) (node (node (lf 11879456905) (lf 1008922871206674472) (lf 11879456905) (lf 11879456905)) (node (lf 9371810785588483047582) (lf 134702523645972) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2040009) (lf 3539321)) (node (node (lf 1319071) (lf 1144019866924613684) (lf 1319071) (lf 1319071)) (node (lf 114912455598217) (lf 828752500516749320) (lf 114912455598217) (lf 114912455598217)) (lf 7986798647) (lf 1144024264971190283)) (node (node (lf 26940786663461) (lf 9371981917422762115126) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 828752501724708890) (lf 53331750395977) (lf 53331750395977)) (lf 3162383) (lf 16643981352))) (node (node (node (lf 614411) (lf 15033253984) (lf 614411) (lf 614411)) (node (lf 12416639155) (lf 8486511200076538052698) (lf 12416639155) (lf 12416639155)) (lf 53332690051105) (lf 3473749)) (node (node (lf 46732801155093) (lf 819749693805723692) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602264933595545776) (lf 1103489671851704356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1648386740300103758) (lf 10200743947)) (node (node (lf 864779649745617040) (lf 981901273039798324) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8043708269824413548682) (lf 6051198665889813790732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007277) (lf 112160387203096)) (node (node (lf 26941055131661) (lf 9150566950839874437184) (lf 26941055131661) (lf 26941055131661)) (node (lf 8265082710607389065360) (lf 828753601907441700) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3162407) (lf 12885426228)))) (node (node (node (node (lf 1597587) (lf 136351656640566) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 9371981927318366765128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2040033) (lf 882806693175001126) (lf 2040033) (lf 2040033)) (lf 3522861)) (node (node (lf 647179) (lf 1116987273641295912) (lf 647179) (lf 647179)) (node (lf 12013887643) (lf 9371981942711529554020) (lf 12013887643) (lf 12013887643)) (lf 15504007331) (lf 3539301)) (node (node (lf 153933775577096) (lf 9150539918246993887276) (lf 153933775577096) (lf 153933775577096)) (node (lf 117111747289283) (lf 134702926594110) (lf 117111747289283) (lf 117111747289283)) (lf 958547) (lf 15435874315)) (node (node (lf 55528894275619) (lf 1117018059967332404) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849541) (lf 738667309400621068) (lf 121509793849541) (lf 121509793849541)) (lf 17249067201) (lf 8043681219631762702360))) (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132547092496) (lf 9150611993433217990732) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 104576584825608357357961290) (lf 909834889216999492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3350935)) (node (node (lf 5435957261) (lf 981890277923356712) (lf 5435957261) (lf 5435957261)) (node (lf 12953575583) (lf 1103512759717183496) (lf 12953575583) (lf 12953575583)) (lf 13208400242012121219110) (lf 3482023)) (node (node (lf 1270031589404983306) (lf 981884780365135924) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12027628456416746422278) (lf 134706147213382) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 991349) (lf 116557561364532)) (node (node (lf 1368103) (lf 8043735279319965663286) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 6493992585651732906004) (lf 6376005711) (lf 6376005711)) (lf 3383707) (lf 11543085096))) (node (node (node (lf 79791760533807327459983364) (lf 126458065109076) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 9371954912317672259668) (lf 12282388627) (lf 12282388627)) (lf 14832853197) (lf 3375437)) (node (node (lf 14027202705) (lf 1008926169741606952) (lf 14027202705) (lf 14027202705)) (node (lf 175926223028256) (lf 1103472079396962336) (lf 175926223028256) (lf 175926223028256)) (lf 13355992209000575549482) (lf 3391869)) (node (node (lf 1564831) (lf 1026930672914726964) (lf 1564831) (lf 1564831)) (node (lf 1712329) (lf 828753600028393480) (lf 1712329) (lf 1712329)) (lf 206716307161204) (lf 116555346771979)) (node (node (lf 1333091880732508196) (lf 900825485704495168) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396644407632502259728) (lf 6493992592248802672672) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293455) (lf 105564659515436))) (node (node (node (lf 1663115) (lf 15301689444) (lf 1663115) (lf 1663115)) (node (lf 12282388647) (lf 1026940568922259546) (lf 12282388647) (lf 12282388647)) (lf 1585320401323032608) (lf 3391835)) (node (node (lf 83572884127876) (lf 954857684640104492) (lf 83572884127876) (lf 83572884127876)) (node (lf 4765294659) (lf 134701181026340) (lf 4765294659) (lf 4765294659)) (lf 16040911023) (lf 11543085063)) (node (node (lf 8265006124671624741008) (lf 116555346772020) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 981897982089117834) (lf 828743704692031500) (lf 981897982089117834) (lf 981897982089117834)) (lf 1941693) (lf 125354526933016)) (node (node (lf 1351106279510458404) (lf 9150611986836148224064) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 51132995624981) (lf 828759099465662500) (lf 51132995624981) (lf 51132995624981)) (lf 3309863) (lf 14630469684))))) (node (node (node (node (node (lf 286731) (lf 16643981364) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 7822338331533634011208) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 936849888569327652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162411)) (node (node (lf 95117487743109) (lf 139653412798566) (lf 95117487743109) (lf 95117487743109)) (node (lf 136901614297241) (lf 9371981937213971415130) (lf 136901614297241) (lf 136901614297241)) (lf 15101206689) (lf 3318163)) (node (node (lf 116558434312324) (lf 1144008871808237612) (lf 116558434312324) (lf 116558434312324)) (node (lf 15235375299) (lf 134701315047462) (lf 15235375299) (lf 15235375299)) (lf 1958065) (lf 12885426187)) (node (node (lf 3422904355) (lf 1035947767908483124) (lf 3422904355) (lf 3422904355)) (node (lf 42336231399437) (lf 7674512144379207122956) (lf 42336231399437) (lf 42336231399437)) (lf 14093884496544902529118) (lf 774702701744554008))) (node (node (node (lf 1409359877) (lf 119859653066816) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 9150539935839179931724) (lf 11879702695) (lf 11879702695)) (node (lf 15101239497) (lf 1071957877524906022) (lf 15101239497) (lf 15101239497)) (lf 3391797)) (node (node (lf 1695889) (lf 112155286732840) (lf 1695889) (lf 1695889)) (node (lf 104465551409306) (lf 1144050653250650218) (lf 104465551409306) (lf 104465551409306)) (lf 1603345245797105700) (lf 3441003)) (node (node (lf 12416458905) (lf 9371927868729675431980) (lf 12416458905) (lf 12416458905)) (node (lf 125908377247941) (lf 16443179102) (lf 125908377247941) (lf 125908377247941)) (lf 1007715) (lf 109960491499560)) (node (node (lf 55528894341157) (lf 136347495776308) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301325) (lf 828753600296828940) (lf 121510062301325) (lf 121510062301325)) (lf 17248821441) (lf 7822338305145354944536))) (node (node (node (lf 11074183301) (lf 116561923440716) (lf 11074183301) (lf 11074183301)) (node (lf 12953460911) (lf 1144026463994724428) (lf 12953460911) (lf 12953460911)) (node (lf 14765744282) (lf 936859785516154954) (lf 14765744282) (lf 14765744282)) (lf 3178821)) (node (node (lf 5436088337) (lf 954873077803057192) (lf 5436088337) (lf 5436088337)) (node (lf 140200686117039) (lf 134702523580428) (lf 140200686117039) (lf 140200686117039)) (lf 1892581) (lf 3252619)) (node (node (lf 1302559) (lf 1144014369366392884) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 5460866824533992112136) (lf 1646665) (lf 1646665)) (lf 2007269) (lf 1026920777309929483)) (node (node (lf 10847144912192706764806) (lf 9150539923744552026166) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6375989319) (lf 882806691967041556) (lf 6375989319) (lf 6375989319)) (lf 3293449) (lf 13690830888))) (node (node (node (lf 109960827576452) (lf 125358956118106) (lf 109960827576452) (lf 109960827576452)) (node (lf 11363716796102272647188) (lf 1035944469642133588) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332690034767) (lf 3211601)) (node (node (lf 1220755) (lf 1117015860944044072) (lf 1220755) (lf 1220755)) (node (lf 106115691323553) (lf 134700912394272) (lf 106115691323553) (lf 106115691323553)) (lf 1941709) (lf 3539325)) (node (node (lf 106113677910169) (lf 981896874993221684) (lf 106113677910169) (lf 106113677910169)) (node (lf 58829979623499) (lf 101164197134344) (lf 58829979623499) (lf 58829979623499)) (lf 1007723) (lf 139646433312779)) (node (node (lf 10994736873683535806474) (lf 8043735284817523802176) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027432137) (lf 7453250305681208459296) (lf 14027432137) (lf 14027432137)) (lf 3277083) (lf 123156845821996)))) (node (node (node (node (lf 1138821) (lf 112162400469046) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 9150539933640156676168) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295802005) (lf 882795693226885156) (lf 14295802005) (lf 14295802005)) (lf 3309867)) (node (node (lf 918813498284261508) (lf 94561490010152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 136352328261784) (lf 1026943867457142880) (lf 136352328261784) (lf 136352328261784)) (lf 6913040483) (lf 3490145)) (node (node (lf 1499289) (lf 8412580083304722071596) (lf 1499289) (lf 1499289)) (node (lf 55530505150531) (lf 1103489672254357546) (lf 55530505150531) (lf 55530505150531)) (lf 15906513073) (lf 14227767307)) (node (node (lf 15235063971) (lf 1026943867054456884) (lf 15235063971) (lf 15235063971)) (node (lf 100344237589254090412032012) (lf 7453178237092054122508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17181958382) (lf 8412490000317058220056))) (node (node (node (lf 2483134469) (lf 12885770304) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 981896876067078220) (lf 16040452267) (lf 16040452267)) (node (lf 16711852185) (lf 909820589526040618) (lf 16711852185) (lf 16711852185)) (lf 3522869)) (node (node (lf 1695903) (lf 125351036878888) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 1103478674856214536) (lf 1564735) (lf 1564735)) (lf 15369789605) (lf 3162479)) (node (node (lf 1515673) (lf 9150611975841031946284) (lf 1515673) (lf 1515673)) (node (lf 8412670172896167502018) (lf 1103496270666399806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 811059) (lf 139646432772107)) (node (node (lf 125905692565637) (lf 8412580088802280210486) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 828759097855049740) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3252619) (lf 8486457120597125791768))) (node (node (node (lf 73735) (lf 126457528238156) (lf 73735) (lf 73735)) (node (lf 12953460881) (lf 981901274113589332) (lf 12953460881) (lf 12953460881)) (node (lf 6241869909) (lf 1071964470836445252) (lf 6241869909) (lf 6241869909)) (lf 3227975)) (node (node (lf 11879456909) (lf 1026932871938015272) (lf 11879456909) (lf 11879456909)) (node (lf 17114325175) (lf 134699570413580) (lf 17114325175) (lf 17114325175)) (lf 16711999689) (lf 3449251)) (node (node (lf 6375596059) (lf 1026926274868150324) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 7453151213295266594824) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 109958276907019)) (node (node (lf 126456052375714) (lf 9150593966940080570422) (lf 126456052375714) (lf 126456052375714)) (node (lf 16040714443) (lf 7453367392674450538516) (lf 16040714443) (lf 16040714443)) (lf 3244301) (lf 15301640232))) (node (node (node (lf 106507) (lf 139652607492186) (lf 106507) (lf 106507)) (node (lf 1396180759832092722) (lf 1144030862041235540) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 12913288357932668928030) (lf 3375445)) (node (node (lf 12013756563) (lf 136347495776296) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 134702523777060) (lf 106115288670369) (lf 106115288670369)) (lf 15906480301) (lf 3441023)) (node (node (lf 123705863905425) (lf 112157300195380) (lf 123705863905425) (lf 123705863905425)) (node (lf 113813212455107) (lf 936823495592640520) (lf 113813212455107) (lf 113813212455107)) (lf 2105581) (lf 100065759117336)) (node (node (lf 783720904639398026) (lf 9150539929242110165056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206729) (lf 101165807747104) (lf 15101206729) (lf 15101206729)) (lf 3244321) (lf 136350985551916)))) (node (node (node (node (lf 1204363) (lf 125356540198966) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 9150593976835685220424) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040021) (lf 828755801064947750) (lf 2040021) (lf 2040021)) (lf 3440941)) (node (node (lf 139275) (lf 918828887084204072) (lf 139275) (lf 139275)) (node (lf 12819259563) (lf 1117015860944126048) (lf 12819259563) (lf 12819259563)) (lf 15369789635) (lf 3424613)) (node (node (lf 1253401) (lf 8412670155297269645356) (lf 1253401) (lf 1253401)) (node (lf 46734143692805) (lf 134701986136112) (lf 46734143692805) (lf 46734143692805)) (lf 17248690353) (lf 15033171975)) (node (node (lf 12013887651) (lf 1144037459110920244) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 6493992581253686394892) (lf 114912724082885) (lf 114912724082885)) (lf 17249067257) (lf 7822284261949826400280))) (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 9150593979034708475980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 936849889374634032) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 1140957193) (lf 1026920777309929512) (lf 1140957193) (lf 1140957193)) (node (lf 1432213954964668446) (lf 134699301781512) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 9003074083391570215076) (lf 3285391)) (node (node (lf 12416458905) (lf 9372062976718496792620) (lf 12416458905) (lf 12416458905)) (node (lf 8412670172895966150788) (lf 1103512763743715396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007219) (lf 94565113888779)) (node (node (lf 125355399856260) (lf 7822338321638029361206) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 936849886958714892) (lf 1695823) (lf 1695823)) (lf 3449251) (lf 9371972893730832941080))) (node (node (node (lf 40134925950981) (lf 119860995244116) (lf 40134925950981) (lf 40134925950981)) (node (lf 3557187603) (lf 8486511196778003169364) (lf 3557187603) (lf 3557187603)) (lf 6241820749) (lf 3457353)) (node (node (lf 14026940553) (lf 1026937269984591912) (lf 14026940553) (lf 14026940553)) (node (lf 1581121) (lf 101165002874900) (lf 1581121) (lf 1581121)) (lf 136354878750920) (lf 3187075)) (node (node (lf 12819112095) (lf 918844280247222324) (lf 12819112095) (lf 12819112095)) (node (lf 1646789) (lf 7231862342004387381256) (lf 1646789) (lf 1646789)) (lf 2039929) (lf 1026932871938015243)) (node (node (lf 22542605918217) (lf 1116992771199942710) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553310987325458780586000) (lf 828753601236353050) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211535) (lf 17046683688))) (node (node (node (lf 1155211) (lf 136354475212896) (lf 1155211) (lf 1155211)) (node (lf 12819308727) (lf 1008926170412744794) (lf 12819308727) (lf 12819308727)) (lf 53332689952801) (lf 3490133)) (node (node (lf 10182981044251920580612) (lf 864785690750517292) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9445602264933595480224) (lf 134701180829732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1648386740300070990) (lf 10201686040)) (node (node (lf 1008894837821472912) (lf 1008922871206674484) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 927853687049044106) (lf 6124985642184786214924) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007261) (lf 116558433779736)) (node (node (lf 24741897609229) (lf 9150593972437638709312) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 7231871364596804927524) (lf 6107603027) (lf 6107603027)) (lf 3211559) (lf 13422362676)))) (node (node (node (node (lf 1597603) (lf 139650191573046) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 1117002666804592712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843353) (lf 101166210400294) (lf 1843353) (lf 1843353)) (lf 3178801)) (node (node (lf 9961593097067841011718) (lf 1144008871808172072) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 104466222563498) (lf 1117018059967381604) (lf 104466222563498) (lf 104466222563498)) (lf 1035953273856082082) (lf 3408231)) (node (node (lf 1261025489527668744) (lf 9371900847131911159852) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 125907840311491) (lf 134703329247300) (lf 125907840311491) (lf 125907840311491)) (lf 1007735) (lf 868363)) (node (node (lf 29140078370853) (lf 1144039658134208564) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 7453223273088327909388) (lf 112713566560397) (lf 112713566560397)) (lf 2105593) (lf 8265042148516679974936))) (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227708629008) (lf 9371972922318135263308) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 104576584825608357357895706) (lf 936856486981271620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408193)) (node (node (lf 2214731785) (lf 1026926274868150312) (lf 2214731785) (lf 2214731785)) (node (lf 17114341567) (lf 1103463281961631756) (lf 17114341567) (lf 17114341567)) (lf 16040911075) (lf 3359091)) (node (node (lf 10404368998033136959498) (lf 1008906378532012084) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217785703672605851654) (lf 1103496271471706186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958565) (lf 119852807651339)) (node (node (lf 56627600613411) (lf 8265096208204882935862) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449747535) (lf 828752501322055700) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 426024))) (node (node (node (lf 79791760605864921497911300) (lf 14227947604) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466531) (lf 8486529211176512684116) (lf 1466531) (lf 1466531)) (lf 15101305045) (lf 3391821)) (node (node (lf 7674638256168252833928) (lf 119853881704488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 175926222913568) (lf 1103473178908606496) (lf 175926222913568) (lf 175926222913568)) (lf 13355992209000575352874) (lf 3416479)) (node (node (lf 1318945) (lf 109958276907060) (lf 1318945) (lf 1318945)) (node (lf 14027399305) (lf 7453250292487068925960) (lf 14027399305) (lf 14027399305)) (lf 25233924212) (lf 1026940568519524363)) (node (node (lf 1333091880732508168) (lf 9150485886046581620800) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 123709085573325) (lf 828752502127362080) (lf 123709085573325) (lf 123709085573325)) (lf 3326223) (lf 109962706092076))) (node (node (node (lf 1155085) (lf 136354743648356) (lf 1155085) (lf 1155085)) (node (lf 12819292327) (lf 9150612001129799385178) (lf 12819292327) (lf 12819292327)) (lf 15101305041) (lf 3440987)) (node (node (lf 954846693886673028) (lf 981879282806980652) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033730115) (lf 1103512761596231716) (lf 5033730115) (lf 5033730115)) (lf 17114718415) (lf 11543085067)) (node (node (lf 1008911880453030032) (lf 1117009263874179124) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1679437) (lf 7010429357724455305228) (lf 1679437) (lf 1679437)) (lf 1810621) (lf 126454038577176)) (node (node (lf 1351104630041640972) (lf 9371972915721065496640) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132995510293) (lf 855785095276511268) (lf 51132995510293) (lf 51132995510293)) (lf 3326247) (lf 15033172020))))))
set_option maxRecDepth 524288 in
private def p26695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ade36786c28c6b1b3c31a46978d9e1a5a357c6df0db9197e36f865e8c2b1b7c30a400d8d8e00322f0c6c70bc11a4636b8d1e8cb31b5c35746458dae1962321c6450c8518be322862e8c3b191430e46058c8a1812347c6910d1d1a0e34886828cef1a4433b46638d22198a354c6bd0d511a8635e86a08cc31af433046578d7a195a34cc6bd0d3116b637585ac8d471bac351463d8c7a1aea344c63d0d1119b631e866c8d0f1a1c35c46858d6e1a122f8c6b70be1192636c86488be71b642f9456b8dce15aa370c6e50ad51b7636e856a8d8b1b8c2b546bf8dc215aa299c6c50a6516b635f8532801b16b400645ef817e013c2f74d158292356a64ec07b19390dd603e8374812b01dc04a409180ee02421bbc07d06ed0dee03e837a83df01ec0f7408f80ee023a046c0770119024e03b8092896f151c25b44118a9210420a2c079028904860908d1498d300f46344c6d81ae31b2638c03f18e135862cd85809abf13ac2c04d5d82aa049c08a45ef8bde016a6adc07101c604f230cc62b0d7a18626acc2ad0435355e0aa812502293556277821a8487031412142f98cca0f6a179c2f90ae60bca6a9c1a318c535460aa8279022935360c482331a99353e0aa80b29a9b130c0e64d4b845e140a67ac03d00cd193e26680668bb300e467a409f813e1764363864f1a5934be66f85be8bab027c69785d49a93013c03a85b11a61351e08b811499930124664465b8db2196a1bcc07d06f1350606c8d409a8b09340594d4381b205da6a0c2ef02e90df603e837c8c97192c36b866507b934fe11380b29a7b0d3c1eb4d3b804a021269cc12702e934de34386b909ed34d608b826b022934c61dc804f060234c2699c04f1a630d3419f4d2b9a56027a697c6d70cca0f62696c04f069a0d0a695c5d90b86017a694c585056d349e09184349a4b131c0db4d2389b20db22efc5df013d122623b84889a43170c3344d1f8baa027a68ec1f1047d06ee0dd81c48d831b7c36085329a37013c0eb802900b5188e2e186228bb7176c04f424385b2090a68cc47707b918ee35b863a99b707c412845ab801a027c66d85aa9a2f062c10f4d1581ce33da32ac63d0ca9175e2eb809e8913027c1ee84890ba917be2f781629a27013c05b808100ba34462e185ce83cb01cc0f246038c0633e629e8cf88c07180c3684d0f84760b7a301c6bd0c060772307c66d0c7a174a2e8c60f0d0e1742686c0cf041e0942685c6cd0c81342606a8d049a0f034c682c36300d5340e3c080f510bd340611381ca8ab7156c67fc56b0d961b7c36e4cfd8d7a180a67dc227199533e62a5855a8cfb1b7c33e46cd8d9e1b322eec5dd013d19c636f86708b6b16d42b54ccd819a339a374c6eb0dd232c22fac0cb0be902a605180a9199933de0ae82770229181e36b860699eb032c0314c8f807a323a674c0d706c201aa2fcc6c70bf117be2f785c38d8e170a672c0db090e05f22e6c54304c632dc2ad45bd8db217322c5c5bd0b15182629e85bd196117f636c86088beb01dc67245b38fd6200c0d3887a8b63195404f85b30bbd16a62fa85fd0b5216c42df865319d133ce2ec809e99d333a402f4cf18d8e193a677c5fd0d0e194a636c03d18d933b6040823d0b9a1b643104ceb80fa0f3405946258b621892674c005067d339e03b8ccc99cb00e40464ccf80b6027c66785be8bcf1adc2f34ce386c6019a670c6d70be9179636c85e499bf1b5c32545af813e17642d7864f0679337604f85e519b71b642eb45eb8bd6059266cc0a304a1335e073811499ab16c42fe4cd38dda1a9636f86a4837717f404f85b10bb906ce0d980130375334611e809f0c3e333e36b85d4999b01040464ccb8312072a664c40f0205331e1188cc583120732661c0d5198300fc0334cbf8a96162465ecc5d0ab10d5601f83549977154436dc5890b7b1ba42de86378db615aa2ddc59909f216420cac5bb0c6d064e0c981950a7532e62a685589963152c6584cb78d96189e36f8626996b154c2c54cb382c20b72318c6eb0c6132c62b2858a98f70994314c56b18f618a2657c4e70b0132b612a81c104d91b0e36185328ce70fb428c45e38d9e19ca2dcc5b90bc519be337867b8dd619ea655c67b0dd61b22654c0d904a1329e299867f0d9e1b0a652c2a10546097c0f74ca38d9e18a2650c24f048e02ca64fc01b003a127a64ec22b03dd326e23c8c998d9a1b3c3464c978aa60ac41364c95802200741984c93831a062c1524c9180f6062c11681ee991b15c42bf845f1919323e1b18068991b05e4645c17702ae0bd2644c0e701f9321e15582a48c731b5c31c4c85855a1602641c0a7015e05da640c0ab004131fe29f84ab18fb15ac34b8c7b8d9e1b820c7c18d031e14ea63cc56318ef04dc21a4c7588c20ec2639c0d302aa04940bb4c7181a604d4637c35900c905fe23083b482f305fc051817898db0d840334c6b815a05ea634c0d500cd315e1ad806689131b5c33244838912120c2c0435581ae0d5403345b78ad60b6c36e86df0c7d16d637085b70c521b742da86cb18ad319e228856906ce10f4632c56b0cf61bac36d4c638a7a156c2538c618d961a5636f869483fb07f42b586190d7a1b8a62fc4610b0131763648c5b8dd61ba22afc53d0abd157629e854f0ab9316629e8c578aba149413141d3832208ac0e94c55838207722acc53d0ab1) (q (ReplayFast.packedGroup 6 0x28ea741c2a90b0137c627c858e990b169c6424679807601a2202c3150cf2101429685310952398413246798cea19e434c862f1be13a0618a8e7f8922129272bc5230a4a395a727c2c51c9d39f618984a49c1b055c7064e7b862a379234dc48f094a0e34331869a9beb37d426d4e79889a11a421e4e7785620b7273ac045012931166208b6d06963112739cb5d183a0d2c60f4e718d3a18140ee4e6f81e2099a5d5c1f9175539b60d084aa8a6707042994e6b8032072a734c3d5062230fa72dc46109ce396a733c077001e01ec00c81b70441399603b807b043e08642768e449cc7129c730c6990c553936156807700f6092c7264e5f84aa099272ec1a718c5396e03e807707d20ec26e9c491094d1c46229853d0dc21afc33b8dd28e070fdc20146f78dee1c0c07a87109cb30d9c2704e57880639561328e538c5e19e2728c00f003206c2727c59d0b2512fe25f853a9b47368c1104e4d89d2087a725c6c50d321292724c6a909b9391e24a853a9c8b003c00c81b69c87370426e4e4187ee11a46334e3f8a9e09bc71ec559032a1b52719c2650c5e38ca688c02500ba34443614e3b855a092c17d4e399bd2100271bc57f05f538d60cf8bde9c671b542ac4cbb845606440e648cb844e3312463c8d711960c4c46341998aca13cc65d4197832e066429d4e3181b20bbc1284e2f878a0c0425d83449c5b12ec1a14e2b86ee0df422e84469c5301d41e186909c4f05446794e258aa21622711c0d91c43055c05946e98dd21b2270fcc610ab1387624884a89c3738340598079054938661c183811701385e67f855c9c2b036c0668b8686d310ec1b44e13808e040a708c22904a1383e34786e089eb136427a4e0d80f608b40594e0b8b7a0202704c04b096a06da703c18303ee0792702c49b0a75092612482ad09de380e044821e9c03060c0f981e69bff0abc6fec1e3053d37ee15c8259053d37e624784a69bef16842c0410788be1602080c107002204026fac4a51be71a5c3534df184ce37be29784a88cbb13942c043398cba0e4a197c32f002a0ce26f6c59f0b0137ae12a862f04c537a633b86e09bcf095415882db192e0754131447b88d2113423d4de58ce21a54252852d0801378e193841089bf18dc35184de9bc31b1435484e08c271a8c3094ddf864e12da6eec2af05411976351865c9bb711a421f4dd980e201d46d683f70cfe178c2014dd78d9615626eac5a50b01374e36684030a4615626e6cdcd04c9374618584a49b9f126424b80209b9b14942ac4d45848a35126e5c2ab0b0136b62278dac9b9314040594dc79a160b726e2c61d03fd370e14985809b831aa43624dbf855e0b726dec56b0a3e15626ddc18b03dd36e603a80731b5d36de2ac8db58d9a1a9a6d9c67f1b631b342ac4daf892213826d6c3f70881001e028865319e233546798007038936ae03a83c50d2136a603b80cd016517b600881b08a6712f4350853282c7058c2f680809b4f01140474da586f20df4181817e867f16f432642d9867e34bc02f42b585b20ad26d1c547036d368622c8461028a00440474d9f8072023a6abc0eb1aad315e06a803f18ad367629d818f0042125c0dc4d9b896a0d5c1994d9988b211126cbc0bd00620e2c0424d3981b234e20bec15505ce05f26cac0d902e9364e05681749b23195419e4d8f88c20eaa6c6c4ff0b1d362e20783349b1305540ba4d87877a1a426c2c0cf19cd360e0ae80b29b030ba42c04d7f8b36164a6bec025069e0e2c02e8d7b9a22020a69cc1551a7135e628985809a730bbc69c45d5889a1afa28bc3bf0ba9143e28b850f0b0135de24085809aeb02c41fa4d7388c616026b8c2d51adf09641524d6d857a02ca6b5c2fd067935a60b280830bdb16f42f64d67860a0cd213dc27b0a7517862f085ce9acb0e2c041435986b201a26b1c01f036d356e0c781b6842f14442858580842b085c10a85809aa306e400f83329a931a442ef85bf0caa017c002833c8bd71a442f545d18ba2020269ec18f037134ee2e1805e9a67057466b421d805a020210cc21d0afa0862691c043019a08540464d1f98fa12a22b0c01b03710b9617285609a33036c0bb4d138ad6190c16e4305860a14ea676c14f0d2115862b082888b1b08d42c682d4997f166c2c746e383aa02ec01781f90dc532d606d83f48dd7198c37046e781a20232306c60d0dcb18ec15a46e380de33b20ddc0510375162e2b2858a8dbf0f046a445a980a616a236ec0c31a791b661de8d188daf01d469146098aca1822367c06f1a251b1e1dd8d328d8701bc69d46bd808e06c235dc565197d1ae62b28cb480bf013c02f405b809e016a02ec04f00b90186027806089c7159c27144df8ace137a270c56709c113762b384dc89b7159c26d443f8ad210fa21ec569087912a629f84a8827b01c409e41c380a2070a042c06f0109079e03981e6827f01c409f434180a60d0219fc053067d0206037808086d701d41b5433d80a60cf21a2c05306890d0e0298342839301440e441c580a207120e3c051038d0da603a8368810701bc04142678a86099a132c54304c909a62a18268880b150420244098a821022203c541080d100e2a0840284c7150c13141e980e607a21b6c07506d9161e2b28586888315a422044018a8210022c4c5650b1112ae29f84aa894b14fc25244a78a7e129a093c1271aa1) (ReplayFast.packedGroup 6 0x11c1114c999932157a7adcc9908f93d666f984e09bb711746ed84469eaf124c27984e29eab062c25b4eeb9dd615726e3cdc70ab93d4e19581af096d3aae0448eaa9ea314f42a0897e9e9f054c0594f4d84963c927a5c5431cea21c27a4c0f50ef537862b38de09e8f36d42af4f458a96318a7a1c4b504452f365e58bb908ee2f32794c97912fa3c7629f8e749e0f05843b64efb8a3208bc75bc4c70a0505ee0a9817a9bb7376c22e837106e601f4155814303da38ec755c02107da0ed4025824d0445376e1b9808b00fa050c6ed4e758ace39d2752c0eb00413a8667c88889d37100c29882649ceb12446f04e3b83d605040594e2d9116389e2b28e238a96156a6f8ccff0abd376e0f680209bb333e42ae894689bf159c26f4da38aca159c4d4495592a625444a7895519f212446da84e09b371b3467c4d7d8ace156a6b4c0c31d5535960258d9a9a770f3c7154d07818a3c1a617c0b91ad130b62ba8da29857030c75b4bfb80de3a9234dc3130d352f9e0288e268dbf030c36f417d81b205f2017c02f1df52e960a78ea09743152429d4b9f879238b25cec0bd1ac92e6e1148e22972f11346ed4b95817a35f236cc0c70db11b5e1e286d68d9f00943674b9380963ca25c6c1351a0d2d7e2d28e3a96930ac435c4759889e3762361c0b70d850b162ce82c48eab130478e474f8b3237c2399c0391d351ca62cb85908e4b023c0228f448c9f1c0427484e50c3701bc039871f0dfe1ccc38d40978c36025c037807509d21394380864f03662e7a327c4e509d21c92309c37703ff0c0c20840978e0213a430d861306fe01bc03984e5012e029c3948377003e00543274097812e186c03780730e0213a427281b303fd193e0dc81ff8e4a2e5204bc70109d2184c1bf857d0af615d404e8217012d0276009801503de02c41bb40978e0207fc04b856700ea01cc327871d0eb21d3a04bc7550e0213a464e84e50c36025c04e806f03de06e411782250e4a2e845ce8ba516922e4c5cb834d0976076416c47558e0213a464e861b0c260dfc2b7807100de007c0c58377079e2d7c5d08b9d174a2d245d18b8d17260d3414d84bb0b222e6c38e8585099a1d525afc4e50e4a1c023a7c49309c11cd625d82d88c371c043a7873501a2033406580a509d2184c1bf84e50c351d8e29684408c37025c000807500e639d404a8013008607bc6178bfb18562d7c6168be70c360d3c69d86d88e9f1c04309837f0e6a029c1bb801509d2025239ac61306fe13a404947258e4a186e0d1819f0e6907fe309807500de01cc7a184e50ec6069c0ff861b0cc60e4c18c83130eba10543a74f4580821042394c0a5014e07bc00f83768e4b1ca40d387249e8713a439b4dc58aca1b126e0c0f104d11d662a18dc08c27139430984e70ead184e27386128e6736e40d38dc50d59184e274806f00e61ccc0d3875903fe184c6dc4f4184b20a02162c2c50b213cfe0d08df89e7b089c0e84f3b803600440db4f398312073a79bc6911e6b002419e45a981a2024a16cc2d90b5107260c281c89e67011c0824f2f889e3cba798c3191c393cbe22b8848918b0c6418a88c49e5b04b41af8ea89b3f032c6cf4f2b8fc21fa418c87e29e53080c25a818b03690c1629d83051e4f12740104cbd8a9632f2792c5a50a3132760c88c9c9e473c8c79287d903461fa2792c19f03422002791c7bd0f9e069c3df4f21802a03f278fc15d05a93c7629a8193044e073278dc04501193c6617e83bb1b2e173c678833c98df00fc6374f1782ee32140ba4f158a9a123c74385589e2711541c74f11897607122f9c14b0be5383e22783f7080132f665e85869ad300b46b444859c1e11f223fc47f09093c3e0d884b6890b12142c041638172058a786c5990b013c2e21481749e1305340b24f0783f20202782c48702ed3c0e1d382169e0300b405c808281ef00b405c80f69dff10d477ec46308213bee0fc80849b031b442af42f185e2360277cc18103853bde31782689deb14545e24ef3969a2f241a68bca8dd3398425545f38dd233e20d5c1ab047e17cc3104703889e1c0a778cbf3069a2fba777c1d7180d3bb629282649dd71b2c3138e5e9dd315642d686c885d3144c2c082e9051d3b9e1568dd49dcb16947414ee38c4e09a2770c34b187d3b7e60e81d9186519762a3865c9bc7118c6f14edd826e05da76dc6cb1db3189c13145e1834e12aa07bc0830bc203da76bcc3b16cd0b66005800305b13b561bf833698770d341a78c3a9da716fc66f833c867f0cfc0414ed189da1602767c0f508113b3673082629d97188c11f46f385621ae416d86430de53b2610182509d8f0afc762c2a905ed3b0e02c8b529d8307640eb8bfc9d7f06ec75ec00b06893aee0ec8c349d7313440db4da38af2368a75bc5c50ca20d3419e8eb5800a017215ac14b056916a62d481c49d6707bc758c2591d5f0aac1504ead83020712755c3d71a7734ec3344ea98072032c0324359807e0d626c6c5991b190dd618183749d4f038c09f4ea5817633ca751c19303953a8621d813e9a5305446944e9f819a023274ec3070a753a6e06580669d330cb402384b69d2f3a4c29d4e9582e60fac2454e93879e0c1c1bb4e918d8a3a3e35484da9d1b1aa43404e8b9b4a31d26fdc2a91bf53a26400877d01ea216a00cc1cd003202ca743c6cb0d2a1292742c4910926))) (q (q (ReplayFast.packedGroup 6 0x143a7e9cd451f8a06b410d450f8736143c10f4fd180fa0c941b8845d0556111c0a0814306e635147e2821b043e06341cd829f1f8e15b40c74fcf8ace12447e6cc7d094d3f2e2ac8edb84aa3b6a7e4c2ab07d2168c6e58537053e3f1e6a28e03046a14627e2cd450042022c10f4e918ace12447484e039a8a380c0594fc38a0a163a7bac0a31ee93f0675283249f7f3b8c2ac4fbd8a5e13827ddc53d0ace3ee66f086bf0a4236c27cfc565090907fe03e802101fa07fa752cf9f1d4a3ece23181eb03da3b9c2a482ab0b0216647db8faf88323ecc7d74fb788c60054194808b1f6b0df41f083b49f5f03f47d74fb3803a0984088837d1d5e3ec605782d49f5f01f42088303004209840888f1f1d5d3a967cf81ed1d493dd60a280a7003a0df2752cfab1f5e3eac231807d08220c0c752420983da0aac231854900fa0c9c20880e900420c1c25b82091ee93ebe0748fad883203f27d5c011002a3ea60a280af06f93e9e1568df69f4b1a9c34b8e7e9f4714f429f899c885b118c191842d01d210427cfc4631f3e111a7d0c5970b253e7e1b8837300fa3d727cec2b11b8d10b62318323082210b407e4f5d828607b415584631c7600840448329076a104406e8f5c9f3702bc08a4e1b855607ac6c6859306fa0a5c1698307060614ec70d857701120fb41da4f99803a00540814f9781e209927c4c5431f113e5612a82669f2703d41324f9184720b7a7c7c5431f1b078c73a4f8b8a8639d45514f899cea29fa7c3c28f15dd3e1629882629d1b154c15885888ec70c1c1be451d8ace124c2a68ee88a371d8c28d851d09c23a3422047638c6e378433d87629b6736cc7a14d9b9b361bba7c1c15901d6051274dc5590d96189c3388e9a9f0314c42014f7f91120abc167881b04aa38fa7becedb0abd3dee15c8eb29ef32a9c54485651ed93dde2a58db69ee71b2c2af4dcd8d5e1afc3658ca31b993dc621281009edb31947a14f679d1a3d0a7b0c56316a53d663538ca304d131162798c4484e307041384ddb81ea1e124aac01d0a8a3a7412c81148a67124c6f0432583d6376c0f183651dce14cc05783e106de0f3c19285710aee11841d0839d0a32080c4aa8d8d1eb23d842a18f671cea216c2a18e7510e222044338d7910fd3d9e42f8f6710e93b8e77186ca9ecf222c750c86b07ee39e433f86cd1d413d666c18f591ec312dc2698539194e051421a8eaf021e0b527accf511e523d8473a8985133e35e44ce4f4387ee39e26c1c97d1312264c4d389a91af30fdc73c854b1b65255610180a703da01f426584d509a2127c212810100d6013401086f384c214ea192c3cf06de0f840578d8d0de625541924ca7821610d2607c4910a96354a4aac207076a0aac4aa85471af125560088357066919be4c4899313520fdc73c866f08010c9610383b51dce07b403e8021028a0cac19281eb0a2625525f0ce7512b9293e2488f59094925561558ded0b0214dc29a84d71d5e131413f82d48de70aac77381ed00fa14642cc86f3076a022c4aa8020935f13cc35d495584c207ac0758eaf12a3044416a477181ea1dc245dc1a311dd1bce1cf8f430446012c0db45339bb63b9c03e837d060e0c0c7b989550472081c1018d451ed212dc6c185710aee0e6429986f31ece07b40f581e306ca3acc14485931176150c5f089ae917707b40f58eb3105e222c43a88bb149e068c435846918111bce0f183651ea21bcc16982cd194d1bce0f681eb03c60d947578eb304a6164c4a8453386fa0c0c1838203096e08e47a585331ece0df418181ed03d63abc759825309aa1bcc0f183650a863de45f0ce7510e2293e4338f7111011bce4178be114b229bc4e286f3149d2f8643a8be102be22ec16f86411946098c0d1887c917723c445d86f311bd2f8642087d317c229f455089d10de711a43794be1862a068c6078be108ee3032299c37d060e3d2c1818203096e078c1b28f29100a3d9c6d181ed03d6078c7578eb304a615042658e750a8222bc4c2899f133225041fb84930aa213cc2994d8386fa0c0c103807d049a0aac0f583b50a1e14dc6c18eae92ab376c1be8303060e0aac4aa8547096e08247ba857107323d2c7b64f75842e0ed24aac1ed1bb60df400a81b712a93d2e29d82970b2527b61698f6292ab0d946ed8ee706fa00547b982ab03da3dd4111807d03d602244aa80b2935f150c4f682551cea26ba655cc5b1691329e4028f610ffa201c40487f30ff60fdc2ae8cab1cf127b62a18f4b13da159c2a18827106220cc41583f70a9612446538e7892ab07b40f581e302ba3abc7598f6304a625442a189551ef239d443f88811eee205a7bcc5431cea20aa4aac82f111622247bb881a92a33d444a889551cea267c4ce8f77128125464a889a7128a26a47bbc2b11c7d3dd66f683a11d72088a7b9cddb06fa00740ac81449ee311a437988169edf141c2ca4d0b85be342c2ac49ed93da39d44f54f6d876a15c477d4ded8a8a37b27b5c015036d3da61f48da49ecb168c2454f638b32164a7b0ce75131d3b9e15581eb00fa16941258f5f06fa007400a830706063d847b182231dce15dc1cc8f651ecf0a5c29d4f658b4a092c0f685931df606da773cee7076a14dc1f68d6d1d5d3d8e1258f5f00fa02241d080b31dce0af429b8eae9ec30a6c0a2815305ed3d7e1f083cf1e4937de2a28df69ebb) (ReplayFast.packedGroup 6 0x2302479c1a311e5230e0d188c2832b0aac14b81950b32164c4a8858d055e28344028889105e206c2ae82550d961b54313864304c60b6c0cd8239043528360ca85990b1a1d3c1b28a0d106220b4249854d0ab21b2c3528a6d89b613c42c74a0d85560b9414b8f29032a16642c982d31bce0abc2c689510e9e01f450685471b9607441448443054a094c29c8d8d06ee0c0c2698d45016612dc10f80d1033638b47be8853110a20743ea8a6d108538b63ff87f91cd21fda506c5670a8228342b586c50d5e190c31786990d9638b443f885309220c642524e2d85b608e410d819b18b1283640388010ff228344014de780fa11646c680b31a8a0fcc10f8da91ec929b60e083111839065674b819505ca0a5c1b285670a820aac6f38a590a8e29b26f3c5670a8221dc71188789b07395c74d47118ace15044ca8e23132d065615582e5052e3c4c1b28195100a22244458851105e1f4c2a585590d961b2436a86270c62190c3888de710351c46444854b0ab21b5432186cb0ce2197c31384730556096414f82af05ba0b6c0b082390f02108c6c1419585560a5c1728f1308e638b40ca883310621fd43e1854b0ab21b2462d86310e22202c12a84c704e220b2794c0a5016209141bb821f002a023a789c5a50496293c10d821f06ee010c00f808f014a03447a68d250a051c46418854b0556096414f82af0b1213cc299882c832b159c2a08711100e22343ea856b0c8618bc0ca8f131bce2072789c2ab04b20a7c15782dd02c2043c3c147118ace3c4c4a387110a96153c6ed810f103d3c4e404854b0ab21b2462d8f130fe63a342798f15898e200a789c2ab04b20a7c157858909e614cc4014efb8a96159c2a0855a9c5b38b474bc889111638fe2b28dd89c5b150414b82e505560d942b38a6d9c0a21fc42986e10d8a0c643318699072629b470e4e058ace37626f4c31918c312946308cf89bb315046f84a6d833601fc1104533821e133421a429785ca0a5c2998a6d0b322f86283858e94db16642a38a4f06ee0c1c7a54533852e134453681e3098e217c1b28be10a860d94299885c97c33d44299897a94db29b444482e5052e29b4402854714b207b40f582ab1bb2372c26384431116214443a88830a9637a41258f7b17c2206c0af825519f21f4c17b86c903820abc318826c9bd3222c2a5882f0ab21b2c36a86270cbe19c43218de904720b6c15782b11d66206a6f4c36509a6360a6ecc2e5052e29b4402854714b20aac1b2888b10a2152c2ac86cb0c4e197c33884d30a26360e43a884106220f54789840100fe14c41118c458336098a5f0ca4f1df60f4c7ad8cf894db0a5c263836503c615045f081e306ca131c5364be18a662212536c5670a8229b4711888694db15042994a598b4611646e54a4f879a0f3c28c4a258286111a50bc1a31bf11a6e1ea869a8b1b0afc7b14325879a0dda14bc1e305ca0d942c682970e9e0c9450b8f1d144a29b4533848f0a9a318c0d188d8944b3c74428831911121d3c78e8f151105285e3a78325144a285c5304a258a861bce299887a864b3ca419285410de63c744b789a1141b0c6478a42978b3215142c9858f052e3a5a4a8c2cf0b251bce4cd8533133116360f182e506ca16342a186f3149e3c745128a6f0aca1b843318adb14da108420e8a0d14b20c4c4a84adb8a86389a527c54314ca2984299856514be378429084cb128e298a379c58d03c60b941b28a4f1e3a150c5f08421065e10940808d0310a20c6456d86f297c33c742a18e2d1111293e2c681e305ca0d9450bc84d10fa150c2b385331bc21b84296867708020c4441e84cd10f5251e2a1855a8de737a4204458d83c60b941b28da31e52150437984210b1a10944a3495187aa0e324a3cf29100a150473a86e112d63a2433b8311081124fe3fc88010632293a379c36503c60c9479485410de6389c4d446f38a821bca49ec2591c091bce73a8e27133d16365f0895e864b267478e89a685cb0aac1928fdb064a0aac7e88fab05ca15c41cc83a1044206bc7ec81ad0a8e01f47e3836f004212bc37942e5864a0aac7ed8fdf1f56151c6e58325055637b47e88fd505ca16322a9c07d079e08d470142e5855e16642d182ab06ca25446b88145016209141658235054a0df410d821f04a60c0c0cd84c709a60b943998f7d1112154c5348a71188a283a2a9c93d111a154c54a8c45142d154e7a1867f103a18d4137c55304dd24f65468a85188a284a2c6c7fb1fbe0abc7d585471b9616642d18325055637b47e88fd500fa0d947eb82a504a614e412f825904c23d4c2c682d5004209141188303043e131426982e51b061ccc7f0893d1bb21b2c33e8e3f127e3d0c4a34fe19356268c6228960927b262c71f893c92a300741be80b112a13f7e19282ab1fa23f6614f82a304c23f6c0a24fab864a3f447ea82ab00fa3f642b883a10732087c11082451e763f7c7d58d71015e056c1be8c931ed535c60a28d709f570a7c151825f1f5606da7efc2ab0b260b4c6c68fc69fb705747ed4fdd84b20b3414f4fd99fb20c940ae82ab1fb705641514fd985560c947e88fd51fae0a8c152853704be09646e5859905aa02c4122837d1ed6086a7ebc2ab064a3f447ea8145003a09841be829f016236344a84fd585561694125821b043e3d7c1d0821506fa14dc00e8c87053e056c0a2450f8556)) (q (ReplayFast.packedGroup 6 0x37bc1f48f65080a3a047898f49034e10c44448fab105d10c62d183e900fa0d942488dd30d261a8c26d84f10a32402c418883309963d6c416440586ca3fac80688050fda22240d38431086621046818404a01b0b5c2d183e91eca12448069011086210cc80981a71ba61a4c35184db09e2146480ac0d91b260942809c7df0ed603d47918404a023057c3f781a71ba61a74321900f9a1e1f52806c8071012402435386971e46374a804cf5b0996200a71cc5411c713fae20e887e9e931fbc7d587dc9e27201c7d587f49d0320ac7d5887e9bdf0ffc0ca8def10fa201443a888b0fda22242298565034e3fac18a84d5108137be1ff819506ca37bc1b28f131d02069c7a4845310ee21e4803c4910996129c4398fcb8d263e363518f5a9e93069c2a08fce9d03159c2a087f10fce114c74886c509e61a647408f8c9e27159c2a088070ffe114c362869909aa3a043fb4def8ace1504438887f1102114c36286a91e250ffe0ca90071e92222c3f6887d0aca152c0d38dd90ab21b2c34a862704d2098c1ff8dee9db73b6c2ae4f4994da11741b8819500fa403c7a4900907d23d942d18ff510553d268079007032a40347a4901108a621e43f388150a96069c7e550118ace150436286bf0d321b347408cb91f1a3fee0d38fce9f1b1f7c26687ea9e9315041b28f8d034e3f3c22988291bf60ae47fd8c9d1e820a0c7a44f8d8a821f743f38dfb08a63e32807d00714da11740ca900f07d23d940af9011201312442af86cb0d2a4022808c8810fd2152c2ac86d50c86343c3e7500fa01a159c6ec845310f21f9c2a581a70ab21b2c34a86271c3a0ffc134500d8ace1504438888108a6388a803d0071009402e0b58ca0a0133c8c2535007832a400640087d9200e40046e950078d321b44802ccf91011400e22987fea00306843df4fff993a3d027fec10115a53fd61548ee51d2a3fd27fdcdfb03c63d646d74ff58a6e3fd27fcc22f1e493fd60b58ca101663c9415d8ff49fef0fa42454ff5845e0a7a4a1ccb90aba250a716c9ab09e6268a536c1951c5a16643a789510b1a3c3c53687e310be2174408885b0ff6069c2498fef9cc63f627a9c5550a7e156a787c5531fdd29b60ca8e2d0b3225443a78f5314da21443f68883103621f418c81a7091e095476684a894db0d942cc89510e9e16647878ff309221f8440781a704aa29b41314f0f8ace1504426887b08ae3c3a7f9c4571f293d4e2a087f9100a200422b8f529d1f3a3c3154ff18d3239fa536ca6d0c553c3e24986c514db1aa45364e2d832a3c3c2258e2d108e115442c85a31fe206547878e2d0fc61fec42d81a7108e115442c886310be3fb420e88609fdb12447a24e2d8896115c71687f90b463fb47f8c5470aa63a0c7f7cf7b06ed3fb6716845710aa21447f6841d10a53fb622b884d0a96115c3f081a71faf12446314f0f832a3c3c43185650ff6150c42f87e306ca1b143548f5b10ba3f5c263885a9faf217c2b285430d7e1a5c795c491034e129a787c1950a823f5c795885111161fb42b28f0f10fa134471188889fcf0c647f34feb8a821afc34b84a9091e132c4414fe78aca31fa795c1951fae15041b285671e56131c2688fe71fd322347e48884935f1fc44d787ea9fcf159c5068fe58a823f8e4438fe18a9a156a7efc8551eb6213a795c1951c0a3cac2b385410d8a1aa41b28fdf1fa2220443f8f139eb63c4a7efc5670d8a1aa41b2885310aa3d6c265884e9e5715043f48f2b1e953f6e0d38fd984aa098a7ebc54106ca368c40487d9100a3f5c2638fc910053f5e4028da306ca1fe44008fd18632150437086bf1cea198c34b839303ee3cc277bcef70ad53f263628fc78d523d6a7d5c2a91bed3a5e0538e969f2b15047a94553803e00542a94f7b8162029c6f34f5b892613cc26d4f5386323d2e24885671c953ca606e82509bd737ac2b54f13899621ea787c5651d73069c18c8c7e9d5724d44ec81a71f293a6e154825905720a8274bc59f0162379e1288a4e8aa70c1c1818f0e852f12dc2698330832b0aac0ca844b052e379c2cc8f6313da111c2c7829b0aa538ee6db84da9bcf0a5c1b88373032a112c51282ab1bda01f46f3844702823a5c431886110be152c7e98d451c76216a74bc44b08a60aac6f6807d1f9221d443b88791fa635142a588711c77086c248819b18c5379e0ca829700fa112c1558a2506e607b475583711c76111a14bc19508960aac14b8f6313da0b44223829b1bce39a6716884708aa2162716c45708a6212a14bc2ab032a112c6f68365052e3c4c734885f10c22094155884710c6115442c8a590a6e151c14f885b055e12447168cf89cd30aac2258ded08ae114c425885110aa214c4118a590a9614dc2a3829f109a0abc24885591c5b168c36586d50d4a190c26d82db09e208e428c821b043e0fcc221c043011d0a5e0ca836503c60aac2258ded0886217c430884710c611542a5885914b2151c14b885a88870aac2258ded08ae114c425885110aa214c52c854b0a8e213414bcdb71b5d0656155807d05ca0a5c0ca8ded08860a8c152825f04b238b47348d8d06ee00546a28eb9043539a67948f1305a938b605180af06ee00540478eb9044106560ca8e2d0e9e217c43085670ff6217472bc54d128d311612a8c449c5b065442f81950ace1fec4318861141b152c4a348c18346) (ReplayFast.packedGroup 6 0x249e53f844f1d6d248612a8ee88d0f0c646f2468187ee12442a585670a823d0c234867f0d021a0c35b86a90de2094c6d78dff196117a60d08c62872726146bc898e827b0c647f88675080103ce1c9819506ca03cc09e85e9089e159c2a086870c6e19ec7a188768d0f113c56d45e98bd2114c53c8921132e29ca2f4cadb10d904f650d813d0ace15042f48f6d132917a66bc87fe827b286c2b385411c46262a079c3651012249c44683f711e6159c2a088811d223a5435f863701e61b3433d843d1b5a0f2c0a7813d0bd21a1c65c84f6926f04ec0f18d6e924f23cc2b38541151a2a0449385b5834e16d23dbc3651bb22a8c49b89c514911746227845310c90e4e0ca87b7072617440ca8de905ca3fd622788649fe70abc129829e9bd3114c17245d183e20d945158db31bd22a442e88a369bd307c42b385411bd23db4720c5d1146137a62a08a7f1c8228f26d9ca2b15b50e4e3db819507260b9450dc44f08a6260a1c9c2ab06ca28ac50d899d12e20e4c4c54a2b889e115c2298a2a94370aac50d898f12d2260c1c9c3f70725286e2a58a1b092236cc549cde912cd286e2a58db313091ede0ca88090f6e0b94479c44f08a629ea3dbc5670a820d941bc83b70f6e2a8c5468a49089e1afc34b88f31e611ede3db8a931fe628e23dbc45314361edc6c1c0f51b05286e0f884530ace150478e86bf1d22328c3668cb909ee1ac42fe81e5030631623dbc4530ace2a0451f87b707ee38e41888423143537662b38f2f1bb10e4e18c84010cea1a6433086a91e620e4c6d7819b00fe078c1104eab95162a8475585690c513fae33d8f429fcf3a5c7b48fe587d20de27b4ce971ed20de23f4c1e30fd13f762a98f7b06f93da62308f691ec936d615485a500fa11841f48db51dca3d9405880af1ebe14dc1738ca5053e051400d81ee9ed33a5c1be8d711ed13d264928f4312593ade2b3854115223db453f4e958ace15046e64e5584b20a947ee81449bcf15cc6f344df9e3a159c2a08a3d1f1627f453f84df07ee319c2c285b69b6b0df400a84611ed23a540464d71802a3a7a3f4c13b04a60a921ffc1451ae20a8a0cac1950ade15d42bd84e70fd20ffc42f8db5032a0ffc4318e5510c20d94272885b09d23d243f14e5589ca216c24884e90fc6069c7a24e078d4e1a5c6fc4db58ff60ffe0ca83ff0af615bc2ba84e70fd1299e2b785928fd3164c2c78e93088e0a6429d43ff832a139c27284e907fe222c43e88050fda21440d384571fcd0ffe1b285670fd20ffc22b8fd114cd29b672a840894cf0654272888107fe115c2b3854106ca1b143548f5b10f63814265887e91533c8c13143ff8fd20ffc0ca84e706ca299c45484e509ce21340d388550a9613942738fd71099299e27284e7109a213c7ef86a70d2e3cfc3e348a98996214a3f4c3ff0fd222a41b285d18632115c2b385410d8a39d434c86611e620e4c1c681a91c0e02f42e848a9915206523f4c19509d213943f44a6184b237ec15c8285193a0a0248dc1a3113d22a627384e90fc11ab60098d0087ff1ab42b3819506ca22a41ff891a938b115c2b38fd09237139c3fc48a989ca200204ec07d1bf602740cb893d00411ab60ca84e90fb110c6142828087ff115c7e8419594da11741ff85991fca29b41ff859911521ab44a8874f032a36d448d8a6114ce27140d38fd9086218aa6dac45d0b323e44278874f1d6e25f61b2897d10b612440d384db1be6374a4bec917123a24642488cb912f336d426d48fd834e3ef2454c6ad07fe29b422e8f9109e216643a7819506ca23f44be897b0926136c353869711523f944bc48a98e9e25ec79f88a88d5b0ffc536845d0b321ab47f2c5471f8f36fc2c04f2b88a620526dfc4470526164a356ca6d07fe16644a8874f032a1ab440287ed10fa220c40d81a7091e3fba356c45d1f2213c42cc858d12a20d947e385670a821d3c7e5849109b61a9c34b86ad0fba20b440581a70aaa09547488e1d07f61ada356c49109b61ab432186a70d2e15042cc8e9108a63cac3f383e91eca164c0af8dbe9f97159c2a0887b102e124c2aa825509b61a9c3548ca30d6e1b141fe82649f8f1d3c1b288010fb2200c24884db0d4e1a5c79f87be9f7b15346314e8f9d1e397a7c8c5990b1d3ade2c98ded0526111a4a1c5670a821abc35f86cb0d2e250c4ce89a31e7e22ca1ffc3ff1d6e218c42f84d110c20d942a585590d961a947ad84c710b93ade1ff819506ca1fec75b88630fc6217c42d8f49834e124426584a71f96217275bc3ff10be06541ff87fb1d6e1f8a789c6270d4a3ef41324eb790c6216c4308997834e3fb24a6c3e91eca168c7fa894c91b3190c26d84f11f221462218c6991e7e23621ffca6d07fe11742a38ee506e210c44cb4e818d4a3d6a6d1c5650d8a3f1c2638e271109265e1ff84d1132d26960b08484932f265c1ff8365134a368c229887710ea37be2a585590d961a947ad84c710e5368e56d85650a820d9444486c50d523d6c2638884934b21e4446888b08a6159c2638fe4932f29b41ff845d0a8e3b941b88da31012265c218c3e90b4610c47b24997900a15041b287ff08a6265c36286a91eb613244014997900e15047114405932e26ac2298404886310c4223841f028205d2218c0a501b23adc28c44059b46150435f86cd1972131c4d243ff94da11741b8819507fe)))) (q (q (ReplayFast.packedGroup 6 0x1a943578f5b089a2972388c71112491bce07987fa8d6f0c4c630469b9eb6334c62740f3832a03cc2cc858d0f6e03cc2cc819511fe03cc0ca869b09ce1fa435b89f308c23d946c686f08d6f065407986b70e9e16644a886f3124e3dfc2c949279312266c4d389a1128a15a47a946b781e6163435b47b7924a1fa433746b7832a1adc4f980f3124e139c23087e91eca1edc378492781e606541bc83cf197e1ada492c4e51fb91ade079858d0d6e13940798599032a1a6c3f48fdc8d6f03cc2cc81950d6e23fe2c98d8d05a625541be4893834e068c44946b78d6e0654079859912a21d3c2a083651f2213c42e88e911f951fa62738599032a01f41558d8d1ec627b41688e1b1c051ade0ca80f30d36286c35b859912a21d3c4a187d88f6f139c2cc8f7a8d6f139c172469b81e60654337cd8d06f104f67ad880281e70654079857d09d2139c1bc837b0162007c0f783cd0af604f47b2801d015e19bc6fd8171022919be00e83fe8b13069c63f439389aa1a6a09ec19501e604f42738a10827b065407984e7145613942748365072604f42b287e90b121adc4958a351d722a3a2c4ca2b133619bc18c896e87270d940ca80f30afa13a427284e70f6e0e4c2b38a2b0a82162447f8925132e3d247a18fd1146d249651889c5124923fe5158efa8d03072c26245899b66249a1c9c56714560e4c2c489711fa224122c4c4910ace28ac2c48a930d023f444b4458992021a0447f439387262672079c58909a2065451089f30b12167c07989611ed236d4530837906f620143f6887d10a20f3c527801f002a0c0c0d383191a0206e42658c0b18222fdc25d888294430654079836511161594379854110ea3db44354a1186f227d61bd80af12ab10944aa469b9336264c4b789a10d36257a45eca7d14ee28bc541869b142116260ca85890b4622f40798589032a222c4b089f510d5100e07a840293eb113c2b2880513ea36d43f6887d1d7221424fac5a313e627d42308f651ef61bc24fac5a31ef60de24b0c19501e6222c435844f100a0b942b2887d10a21f4c18c81a318fd23ce24c8f548fd3159437985411c462a2209ec6f315162a84523856907ee04f235bc5411af23de22c4c19501e60d942c486b68de7113c2298a768d6f03cc44545899d4221d209ec3191c7103ce0798545032a0d9437984d10d6e27cc7b482a91dca36d4225837906f602c400f84cb03de3c8c2c48491094e1a4c3518fdf027a0fdc4fa45899102219c2c4887a8d6f0d9435b87e911e612442a08f23200e129c22986931fd62582479c54111e624fa3f4c7ff10121ff47b390088d6f159c2a088711102219c2298f6c8b130fdc2b38541092613cc2a88f5b0fd21a9c37686b71fe61622379c0f30b3e15142a0819506ca0aac6e5844b080a0de41bd80b1015e0f341e7801d09a23d3426583ff03c639d4379440588960b92079c19501e6168c20288bd8a8e1c442a9837d06f63dec2308ee48e23151c4f985a30556372c230837906f602c405783cf149e007418383031e9a0ffc10184b6880b065407989f3080a1c4445e49f3879a3f92388c5a313e611847b286f1149e1c44510844f10da08e40af8cf90daa190c16f8db5104d28862a08a21145b1fbc7fd887e944308e40af854119f21b5432182df1b6a1f747fd882a92c31f947fd88668e231c444b049f386ca3cbc4f98e3f10a61fbc4e2887e93eb21243f289c510cd27ce4b0844f08ae28ca4b0c541127f22047fd87f0917b06544b088071df62022378c37d1ae23692202c0f30b4606541b286f1127e101423083e91eca057c45e84f105ca113c433886d0922152c71d48bd832a3d3428c823905ca113c45e8a7f13ea238424881a305be129c320c6970c8122f667c86cb0daa1a5432182df13e622f424881a3094d137e0258334880b07c42d1836506f20dec05880af079a0f3c527801d047210142278457144223346078a2c880b3d341558adb080a137a510ce4114fd24fe0ca893f12c3113c3fe493f832a0b94155836506f20dec05880af079a0f3c00e8f4d07fe078c49f46f1832a1bc4388c44f10dd1bc61728e0515463e54524440583c60ffa079c541032a0d9407985470e22131c2028ee50896368c2b385411fc62232202c4c706ca1014378844f08a629d453c89379eee3d6a378c3650ace15043788937189a159c2a08f6c926f159c7e48a848de30d9456d86f08fd3124c1fb85670a8219f435286c11b5a1fa47ab46f18a82286c49b89611e8611a46bc868313461bc462749618ace3f244c849378ace3f244c344058aa60df47bd8573098e101444688f306ca25842b38541128e1b8431b85210a9a153c34186a309c2275449b8dac92c3159c72b8a868e2303cc2b38541032a0d94510871112c2290453c844f098e313631b8f8d152929062a0819506ca114c172837906f60f341e78303098e134c62683f71e8611a434186f1189e319c5204c4f89e615442c34c4d950a28c450984f306220f546264961832a25847fa8ada92c3114c56d4711944203cc0ca836514360b941bc837b079e0c0c26384d30e22262c4ca89711c5a25842348311189d1c4650d87111af233e44c38e810d9528860798567032a23cc40482e509a635bc5248a21151a0c441fb8e389adf065447982e5032a151c1bd8307060612dc0cd8f7d04a614ea4cbc56718c9) (q (ReplayFast.packedGroup 6 0x230605383cd1e163d92379c30b01e2104231ace6304d1101620280f308b6111c512837106e613a42a482ab028201f47ae8d451f8a063c10d46139db6205a202c4e901e6116c2a48dcb0b322964512856706ca10142a186130dde18d450289fd0922378435f8e9103c6328c34b84f31182280470e86f3061626c420882551cdd1bbe429845510ed18d62a185670d7e18d4377888d103a246612a82b104dd1ed620c87b48ddf15242b385430c6e1a8c1b282590dde078c379888d1eb62212461ca9b1eb62a52379c2590556116c2a4893d0a760ddc24e80a70de63202377c5431bc2123429d4613880a03cc2a484e914b2184c377872501e6159c274845b0a92372c3778599141a150c2b389ff13661afc12a8ca31186098a377c4e901e6116c2a48dcb0b322964377890b0a96208c2488d530f9a115440782b10aba3e74364847518b61ae2411c87108aa2132377cadb09d203cc22d85491b9616642b385431c2e207a309c54909d2296430986ef0e4b20a422a88228ddf116c51284e90c260d9415585491b96166441986ef04b201f449b882d127a14ec1bb849d014e008439286b11f1e0882377c2590a86116c2a482ab0ace01f41b286370d463d6c4fc893d0a760ddc246849d014e3784010872503c61bba309c4e908b615246e5859914b2184c2a58adb123221c4248891d9aa61f3248cc54b08aa213448bc4911aa61f1a309c613121721e422a88548c2709642a182ab0ace0d9435f86af194618fc4408f1d03c60a7c15782db0472086c10f819b0e4a09a405380f10c251016079854909d229644798fa3080923ce3ff84550ff11bce39286ef8d620882202c0f3080a2002358c45b0a67012c0238410880b12442b386bf0d2e1fe473e84150fed0656234867f0dde2e5c658813b1bb903ce079819510bd0b9627285528333150c6f5419585ca1344202853305ca03cc37981950b1a132c15484e71bee112c1b286b0832b1bcc202853305ca03cc0ca84cb09ce167c7f384671d2e0df4183843d0a860d9447984f10332164c15785430ace3a444f5891711ae23fe11d85b683333a4453289eb14be2704158819891e73e4427385430ace0d9443188f307d2119c31b86a31eb62172479c3651ed2119c35844058a66139c172859f0a8a10146e546b18a86159c3588fc90a86297c7fd891891b313cc7ad8cd31c491ac62a18a651ff6247a299c19506f227d4172443d8a8a0e7612c853a85cb03cc0ca8365087a0aa42c682e50a8e1394772844b0a36242c1ce8461098e154c1be80b1015e134c29987111bf61ac40cd84b70a720a9465381448d63150c2b386bf0d62328c7ec471191e607ba299c975130225dc299897a8a3713941bc837b079a0f3c7a6855285cb10f4079819511b2139c1728543121636d428d8a5114c6247452d844d1ff5146e0ca84e7121636d4079851b079e0df400f801d0e220aa405682bb045e0514151471183de37ec23385430ace1c4228dc19509ce242c6da858d0552159c079807d06ca25141e683ed07320df4772801f060e14dc4a682bb053e0a840f18c9d027613144cd851b089a23fc52e494d855202cc0f782bd053d25160ca84e7121636d40798f25048e119c2a18567128a1c4670b8710928b37ec74d81ef0036007c7d4490b89ce3b9c7ea42e591b2139c21e858d01e606544ba8f5112fe26041728db512ee113471342e5832a03cc4ba84e70b4a0b5c03e824b080a293c172894d089a25da46cc43d0b1a03cc0ca837906f602c41e683cf003e0c1c33781ef0ff623645288a63144e1144337891d0a863fea46cc3cd079e19bc1b280b11bf61fec2b3868111b2153c4cd894708a2211a46cc543138226dc4de890b08a23fea3f4c5430d5d1ede1c58ba28e23150c4e08ffb12151ac64e489c3137a14cc4df466f89d23d3221ec43d0b3206543db86f3087a03cc0ca866f0fd21d3c7c884f112f9119e2338856887b065421e86b109ca168c388451189ca151c1e6839906fa154c2888dca8d63065407986f3087a0d9426386b10a862364079819506ca2b6c4cb844d11ff24dc52b48d98ace03cc0ca8a5314ba11342638fe114d51ac65288a7114b629a4299c4690d3510f6079882501e6218437985330922065421e89f30b4603cc1b286b109ce11847b2815f11fe152c2ac86cb0daa1a9446c48ff81e6218a358c9f30b460d941bc837b01620f3c00f83070d62152c49b88ff128a112c7b2815f0ab21b5432182df0472293c2ba8961927a1a0247fca4d1446114456d46b59b6e3d6a358c5430ace294c51484510d7e25143668cb914d514ce079885a887b03cc379819512c210f44f889ef13d2152c079819513ce11342a18d7c887b150c2b38365087a29445388a5b08d2113434d863714d2316c5a48533138d1a0e12c82a6887b215c1b288ff087a119e226885886df01f405880af06de008416a8261053d10f62a185671d221afc366843d19f2297221ec5430d7e1b3467c85430dc21a0c357863f0d7e328c25c855b0a461ac421e846709ed1ac635a863b0d62179429185250a9e10f422082651a52345416e49559c3e39fa47fc5430ace266c47f8a6b12aa295a4cdca53132f24dc5264961832a03cc3798567149629945318a5512ab113450649458a86159c3628699099a3f3c73f81a3118d250e22a8ada91ff159c2a685590d96) (ReplayFast.packedGroup 6 0x139c2b3819d123a3a942a986f2833b03cc23a891d0ace14f435f86cd094233e40ce491d892224b42a58d53123a24fe22687ca925b21e4226886e923f03cc04e847508c6139c29e85670a92247c2cc874f1b962494433887110f611347f0447588c6139c2a48474923f027448f8827105620cc4148469098e20b46cd8c4e923f027448f80f308c6139c2a48365127e25141558ea51b9625342a5892d10ce11a467c86c90d9a316c0ca8b4904b2205a496c46309ce0c9c289892c929b139c2318881064e131c44385130a9a24b610d8559033624b24a2c91f01e614f42b3813d0d7e328c3668944927f03cc23184e70a9221c443c8327027a3f041558dcb0a26086c0cd8cf9125b1b2c20886271b81247e1b2891f089a219c43784c70a961ad4434491f86ca21c46f78878922f104407885591e261b2a48ac3ff03c63782460c53d0ab511d62d18dcb08e922a629e836512ee3a423f5c2af05451bce29e86bf194610440788eed128d1bc6057845f11811ade2968c668c9f0dec00f8379016207bc00e80af014e0ffc2be8de68aa70aac2738303073e0df411080b1015e3cec1ff429186fa164c1488e9c8a2309645d0447588c6139c4f98f650de202bc460413d88c6139c49283270a22154c2b983b506fa02c405380af0e22023400883fe813b0274403809d01e6116c09e85491dca139c27284e90ace0d942a187ef10fe069c24884130dde1afc78e847503c609546fd881c88eb328c34b82670de612a204ec0f308b604f42a48ee50fa214f404e84751c4e20222d9c53d1f9e068445a4475827a027407984750a9614f46be447588b6152477287d109ca13a40cec53d127d0276079845b0a923b943e884e709ca027440088f30922109c0ce87f70d6e20220cec0f308b6152477284e7013a139440084910fa213a44b988fb0a9615643658695094e0684453409d81e6116c2a48ee50fa2139c272864f09d228941b28475084e16cc04e87eb0a9622a40ce8dd69153205c12a85590d96189c45447eb91021fc440f8491034e153c63145b386ca1fac48a891709223fb40d385b30fbe3d6c6f98e7c922f24dc43d49159102221c3f8849111f911d6079845b0a923b943e884e709ca13a4411890b0a96245c22a87e7034e11d2182c91508aa1f9c1828872922b213c3f08305834e0c123f5ce85061a1fac48a8a3b1cba244248ac365126d1fae1868e85147e397448a47d1857e299a23ac9971bad0c167038f5a827b03cc22d844702822894182813d08ea253440384e50ace15241b285430fd61f446e548c38ace2a547e48a9a8fd7150c272856706ca3c3c3e8c599098e3fa223ac13d100e03cc09e830508ea150c263856706ca221424986370d463d6c26d897711191bf61da80411f5911d622d844706e20dcc512807d12fa20c422d8327082203c41b286fd098e221424984750b323e444a884f11d1e207223ac4c7110a1fbc44687d10d3618fc23a900e8dfb116c272832708221bf407884c706ca24b43f58f59152a124c26d897711851fae0cf88e6827b0c14079845b088e289403e8365027a247c1b9837112ea25f422d84e5064e104407884c7088e152449e87d10d9610162ac854b08091f4626386270d4a09a44bf8f5b0fd6067c3e8497f8fe2067c3eb497588b6131c272854906ca200c65c86cb0d4a3d6c4ba880892ef13c47c8491f81e6116c2238141144a247c272836512fe25dc787497f89ca116c2a483651b9625de26385991216152c6db890b1fbe3d6c22a8872827b0c142b38977027925f6272814105563d747e9497781e6116c193841101e214f46e684c70a7a1afc3668cb9100524f62cc8dc30b251bf61f48f65199a05fa09ec30501e613942b3813d127a1bf4787493d8ace139422d85491b961bf6263859915b6251c202c54d110d04f629e84e50ace0d942028f0f0b3218dc40486a3098e04f2202c0f308b613942a483651b96131c2cc8803126e2022186c54b0a9a290a182c0f308b6111c0a08a25080a0c1440386fd10fe25341b2845b088e050418687ef034e12444bb84db127a1a9a4bbc07d09e23e4444688770fde069c418845b144a15244cb863f083205e43c1816105ba39dc2c2881d17c609643588d9c929b247c377493d99461a5c4bf46fd880a0c14403861b8a8628b2186c4e70922168c1f489771ec90c16202893d129a03cc30d845b088e28940a0897d06460d941828f73033b116c34a86270d4a265c6d7819d034e06a437e87df03ca182c73f830b061a104400680f104ae0992182c3050ab232e42a5887b0e9e2202182c6cb1e461a94313845b144a152403e836504d2098c078852f04a6104426d832909e23e444408f5b060a21ea4cbc45b132d23960cf88e492fb116c48f88230922266c22a897d0fcd266e3f0897d834e25f24cbc6950c4e25fe70e86f304d125f663185251ef92536079845b088e0504512894d0a92116c2738975200125de214817501b2033428c817f09e20c2c6fa494d923e23ca49ec405127a14f42b386bf19461b344a6894492eb16647e3494d99722b6c62c81a70b661d3c3f8494595b6251c62c88810a9a1d3c2d9493d8a7a159c1b288010d7e1b3449e88030e9e401249ec5670a7a18dc3518f5b1ea620243f9842d8b322542191c4e7064610b41f3841100820ed248fc8c106ee007c00a842903fd))) (q (q (ReplayFast.packedGroup 6 0x82609e809d02820dec172801f06f202c40f78307003a0f3c0578209055216346fd8291032a05144ba82931516248c53e823715050a4e2a185690d5e1b2c2a18e2719722a92148c54314ee24ac5478a35139a15a40d384511bd5082609e814106f2363432741ff8ad223020cac455089a28ba09ec09d100a03cc0a0846309ce152409e85990b0216646c68290827b0274079814103fe222407981410412139c04e813d06ca0a4c752855311161bcc1558463082203c42a581951f7e0c8e0d187d28527027443a42098a8604f404e80f3028207fc1048aa715162a6455089350ad211342da4209911221d456d844d10d506562a58a7d13f6065423482590ab2274465586c8832b152c53e8db1032904f607981410de6118c2a482090b3204f2104c475124904f6273814101e6118c19386f30a9204f41558fb71b96144c1048411043625dc1b7413d8de604f20a0c0f3082610bc079809d02820c8c40288751112116c2a48ee50fa20a4a191c09d100a03cc04e814108b61524191859906e20dcc23ac4e91b950dce444874f10fa1fb444181a7091e3ef21b8c4e51b963c3a191c09d0282222443a82939116250c428417b835e06b4010414181e6116c223854909ce24f40bd809d01e6116c223837106e6289403e847506460ca41cf802104be0504402854911161274149414189ce05041558d451eba087a191c0f308b628940bd84e7064511d622d84e7064e0c8e37e841082f703cc22d844706e2050403e83ed016605ec14ac5011f2105ee079845b088e027414a8397082203c40bd84c71116201443e87ed11fa222214ac37106e6139c22d854900fa3d74287417b81e6116c1cb809d088e01f41b8837302f6116c19184d68527220c43e87ed111208de24785511cb905ee22d8411088e05041f680b3144a25f420c86f308b6111c1f6817b144a152407e86b10a0a085c28a8293052a08dc0de8475100a1fb4444882f0fa6067c11d860288eb0a3c501893513522a643dd88f102c238d2217c41701e507fe2a484e708c611d41be801f003a005421781fe88eb167c7728dcb1d2d02760798417013902a60d381a311310276079809d0152067622f8429033a0dec00f801d002a07fa0cec6f308e902a604e80a906f2363404e80a906f60c1c00f8379079e02c40ce80f30a920d942c5898b132a26ac234869b12c2268a2d9c5b308a2113451b45b394f21154518458b813a02a41bc83cf079a162c33782ab0a860dec00e80af016206741b2860907fe078c2d98f1d1f123e2c51e8a91122a11a435b45b3813a02a41bc83cf079a162c33780af06f6007405882ab07fe05142748303060e005400f80f3096e080c28c85711f5d162e04e80a9033a0dec00e8379015e0514304801f016207bc18383cf00fa0d9432782a91bf632944ba82af0b16150c2b386af11861bb4446888508d2313a054c19d100e02740ce80f30de602a427385490b32118c6e589250c12186a2c5ca8511b22a3224ec49d0a7502a6079846309ce067404e856706ca16cc05482ab1d4a154c20880f112ee18242a186bf0c6e328c33d88a9123a22342348e79172e148c09d87eb0b1502a61b286090a863a4427885670d7e1a5c24886b51ba21bcc23184e700fa104449683b5008202a404680a51eea033c16a85190ae63292496c3cd128a0df248ece5f139d22a672f89ca8d6b0d943048f1d03c6150c74884f10ace1afc34b86b506163874378c1a70346227235ac25908c6139c20889770ae625cc1da8d850a3116ce04e819d01e6139c2d98ea510fe0aac2318553082225dc27385491b963edc379851304360dbe0d6836f06fa00747d645538de60c9c2a9460990ee1134436420989ce03cc7db82091f6516ce07986f3033a027409e887e833b027449683791b1a067228dc96908a2260a0cec09d125a0dec00a801d003e0de41e6819d01e61ad448e837901620dec00f83cf079a19bc0f78dfb0a360aa4183801d015e01f41b28305028a32944ba82af0de216cc46c8991130e11a430445b38b66241a378c99f11b2266235ac09d125a0de407986f1033a027449689850d6a1244155837b003a0de405780b10a7a0d9418289148d6b02740ce892d06f20dec00e89850d6a0aac05780b107fe078c1b28fba8d6b0d94454894d0a96131c35a897e930b0274496864e92ff2644226898692ef096472a80e9054925d62628681193a08c41514973879a0df41838ba0929b2614226898e928b007400a8fac925b03cc379819d013a11d42b38305123f14f46f843058ffe11343fe419d813a03cc0ce86f306f20dec1e6801f003a005448e858d0609247622f8f6502e207fa48bc53d1b9922a6454844d08aa28ca182c6f30a360de41e683cf0cde0dec00f80b1060e007405782a900fa0d940a28ca51d360abc3408305079a0f3c337853d0ace245c7fd89ae922f14f435f86cd19f215642a68a9c860b208c182890a8de7152427384631dc9067604e819d06f2363404e819d06f203cc37886f291fb152c0d38fbe915328e42288a7a8de702740ce86f288f30f5423c46f386f60c0c00e8379015e02c429e856701e60d9432782ab07fe078c7dc844b1216152c48b419d813a03cc2a484e708c611d448f8491033a16643a78dcb11521bcc22687e511fa21a2379c7e711fa21ca0cec91f013a1284079847508c6) (ReplayFast.packedGroup 6 0x20543e681c110e506460c8822b039506ee004800b037520ce419887902c21e1250dc4e91ab1050611981d0827b0504290813c828305042ac492181823b2c02f460d8a8624820dcc04b03710796278866e830f061c30681e48d53124434c86a91436129a4bec2ad049625f24e4c04b139124ae29f892a946713a47724a31809e34aa517c193039d28b61e083010679038e0718149027d28ae22d844694530abc2c94a258182017a511cb5d09762d9a510c6950d4a37e450dc9450336078c10d4a1186f2139c4f98da4941b00b468345d1877630aa233c5d108cd02ee2758dde805f02ec017421d81720872168c59705a1281622c8446875f150c7d143ad875e15ec1d64a03897638bc67781c694030d3c015805c93ff14fc35749fb8b36122a4fcc4510d7d27d622c848a93e3012407fcc9501fd27be01d8064859313fc6e442c785920b1c05946b988d21ae24f5cdfb0572080c17b49dd807e01a2340c07700fa0eca048c0cb0121146e340851a93b7276c27989dc93d313942a385131b950a5e24c82968fd726bc28c46eb864e0ed2152c07900f60a9214bc4e5052d0e361ea84530fd60e3429486ea93cf30a45d58bf8890b0f5422a8484939301f44e443778502043c14742e585ca0dda128c0b104a123f605188fc93b308ec0f049d7815a3362128c0a704a12756172837c93a300c45ce49cd82b203ac08a49cb814a02c41fa85188bdb006c2f649c98606008214bc013003e0a5a4e3c24b04452716527837c938713640f349c18a863d424dfc2350a0526f67788b52936f293c1bc46ed88aa1bb24d3c9a716aa3b045fa425d833e077212dc25b04b926ce13a853a935f029405385028a3b14f428e49a7935e269a12ec25d004126c60b0847d88aa0f5423e49af83b607545ae49a9821e10d24d3cc191d822d824d2c2870501268e0e08c969343141c10d48e791ce070454a499b857635b231ac1a70c69265e18a8f4a832b069c0ca499593be0c4c4f244db8922136a4c9c22905a9264616785ba93130b3c6bf49878aca159c537497f863225fa4c2c2bf1afd187630e820092ff0c5450443eb862639b2168c2d10a0216421efc3eb07be02ca4bec5a505ed04f609e84a692ef14ec24dc49b1e4d17a62a785e8863b0c742084975809635422f4c4910bd125be4b784a692e719142e5496f8d3236024b4cfa51289259e2b4836e9243153c49049618b3232ba4afc2551f25246e0d3891a8d1b1a5c346491b9236241a327c0f50d7e193c2f18f80929b139c6f649458922137249ac1a31269187630e869c928706843c4493d862a383a49acfd91cc2374a491c5690ace248a499c1a7125b3b346e9492b8d8a12447244927838212f2492c0d300d5247629f8fce922f159c2a08c7d1e61040e0208102922b03d453648fd815e0fd2478c4f1055e1ca246cc3cd06f1230e2f18e0e917b15a42b38a2e917714c424e46ed87aa26922c3c6af0dda161a454c5650ace2a9a305c0f50e05060e12a864e801b060c006860b03c9162e0c5858a8fd70c441ea8401071a198633086748fa3159c1b747bb993615623dbc2b91e81148e2918e388b9b151c72343938ace0e4a2adc5cd0c5e098c29585250ab51bf629582628d6f153c2a689c284db09542a7826c8d6b08ec16d469b8a96153c2a689d48d031154226896685470a84151807b04bd19ee03c807b0545097e12f82610041193e2a18c7a8c373e6c1bc46038ad2159c54445cd8daa36f22dacfb50765162e11281ee8b13151c2728f0c8aa70c0c1bb442f8a6210ba287c4e51bd912760cf8262887b09646fe442f9f2e1042215c19b0b990ffe0c781b0872715942b48a8a86e7096416782a086e3067c7ec436f8a9e251a148c6af0c7e0b7a104cdfb05723ffa0ffc45510a10676181837a8333245c28f852b1c65065667c814198c61b2c2978ed8827b1494766413b81e605040ce8141013a0d9409e813b1312264c226819503fe06620cac19509d2027409e813b12de264c0a0898906f60c0c1838379079a029c26984b71b1a257c67a82911351065604e813b132605044c4844d027a0dec1b282e5032a06664d384cb0725065609d809d028204f41bd82e5003e0de40588993060e0f3c0798557131211342888681124d04ee0a0813d013a03cc09d81ff0332065420b854306f60c1c54f8a890ad21afc651851113ae22ec7ec41ff828204f41bc809d0412363404e8141032a07fc54582938aca152c46041ff813a05040ca837b060e03cc2a4856903fe23042a7853b04b227620ffc141013a06542a581fe841329dc51a856908a223042a58d8d153104ee09d84e9028204f41bd8303060e0de41e680a7013a03cc26884d3096e33d46c6820915122a5c5228a1f154e0a461ea84691896314c1a58b6e84130de41e783cd0cde0dec18184e9060e12dc0cd801d0412080c5278571082203c411bcee30abd082615580af01620ffa09dc141027a0dec00a801f06f20f34053809d01e60b9404881b9041204ec2c68199082e08da0ccc417152d04ee1bc8d8d06f20dec1838199032a02c405380150122150c18183cd015e01f41b282371d2e132c21e857b0afa0b542088ca501e210ac09d8eab117a2e5c2b28c64846f06545448933153e29145538569034e162423487b71829066653b8a9712562a3c51a8569087a069c22881991399)) (q (ReplayFast.packedGroup 6 0x92c0408ac7025e181a040c0f314c2079c06180f309d215e404d80290a8a092c0f88117051e181c04085cf19e2170c02f81d71602141c5528b2909722c841df834283cf151412581e7022e0a3c5ce420f87961a420f3c0f303e214543678acc81e713a42bc809b033608842a3854503e20d1c28a84d7097203cc56681e71612064413c8b2483cf02dc01481d71d5a382c2fb40f38a8a13a42bc809b0336088412580c3069a2b2c07981e7022e0a3c59041e79a36079c0c882791641079e2a28b01020b04bc14740f3869a0d3c1a385470a9207c42e085bd0d860dfc1978b30813713a4107836b01360f4c079834f100503ce04d80c3041e0dac1018aa1049603cc3038117020a079c5648a010b9219b41ec83bd159d079e107836b04062a8404d80f30496181c08281170186151c02581b703122b142838ad1077e0f645658669097633c42e18eb50d8d04162a3854906fe04140258336820b045c0618ac9140216fc2838cdf15a20efc6b58aca81e7026c107836b04062a842a38e45020a0934122824b03e2079c079838b078a045c36743c58a8a11b2079c0c301e5079e06185470a92012c19b837f01e71b0c2e9866d07b20edc6a7409b841e0dac1018aa1020a151c2a4824b09d207c432c809b154e012c1a3833706fe0f9c56680b71a21026e107864503ce026c566850915a20f2c567409b8c8a079c04d824b020a19640f88d1101e61b5c28483c516860f2c5a043c5878a0e1c59b46d796660e1c59f464586d6083c27485151822200a0f3c20f0c8a092c082865903e202dc0f38d108cb3151408b828f16de2c920f3c20f03ce191628a8acc8c0f15141478ac683cf0dac1018545049607c40798a71070e2ccc5878509166e079c08b846d851e2c7a0f3c4d9004a01bc027805d0b7e181c32286590d22079c27a8b35001611b436b4a718a2a2cfa079c54901e50dae1078ac306d6092c1e8811714c307c436743d18a8a3e1a1b5c23914e229b2107c50715d2083c57b834d07762b041038aeb049a2bfc1e88a6115f213641808da706fe0dac1ec4a61808a151c2a48a6087a3083c1038aeb15d22bdc1a683bb07a62b040398077020a092c57a802b07a10dae333865b06d50f4657e8afb15e62e6c09d83d095f7013c2a281510d2216fc5fc4ae9841e08e45364ac1841e08e40618a6c820b09141258105017e02dc56e8d0d1581041627485151756041457d820f15d12bee4018ae994e22bea401c34710062ccc1a68b30820b2eac28a80630a8e1524122824b03e2041457d8b3315d23434101804b177a2b345508ed51a2104165d58063049607c40828bf717462b945f18ac89747080c55085470a8a152412581f100960cdc1bf8c0f15822e8c6884c0f8a8e012c2a4820315420cdc1bf8063049607c45de8f331a222afc0138c1497ef2b0c5fb86ce820b2eac2a38549041e2bd4022810514c30c0c53041059756083c57a804504962fdc031854915f2303c02e8027020a2b4a607c3b90a8e15242e4866d07b20dfc1ab832e97571454122824b03e200ac5d58c0f041e2bec1a78bf700ba17241078afb0cda1b6457e4bf78a8a2fda607c1f10496091428a8bab0056018c6078acd15860d3c5de8c1580ba172433686d9159d303e031824b03e2303c1a78c1186962ce2607c02b0a8a2f8c57d8d970b9e170c5fcc05d17ef045c7c34be38d9e2ef62a481170232384c0844bab8056151456e8ae91a1a0d3c5608d970b9e170c02e8ba3822e0a3c570406381ce018a5cec5151649018e03185450496042c14785471e762bbc08485470a922e5e744876d03461da2031c06304961514085828f0212093408c8d8915c12dbe0aa8ce4821315141478ad480c700441268ce304960934008806302122d262a2828915612bb62f88f0880c7018c5514adb8c1e0f62553c5470af215241108aa109bd2a9665d88cb04412a8e2a2828f15612a8600f80151859200e2bb85470a920cbc02583b106060cd20adcc8702b60a7a3bfc77f10ba03d44014a9d9bb6202254cca990ed12a6e22987c895331f340b087c2952f04e467448bf81ae27ba451c8a3112622fa54ac0d500d52a4e009801f06691c36228870c8d0313ac23183270d010a4629e8290951f07dc0fa8bbc854b0aa41524a8d8a7e3a42544c5cf150b33c45164a8389d237b253ec86108a621da53cc45310b529de24c81ad017529c61a68af694df030c0608b1894db2bec28a8aec931f22040d187d692530e7c6d34901915a263c0d0890091cb012c6b18334815302a4472892894d3068c3ea452f8a5e098a533cd2f1459299604482228c8f337c3234a61873e0cda19fc0bd145a0e0c19f4a5f891e392a52ec0c31401296e43080f5100d249e2aa892694b3069c09e4a57834604f252ac45d088906562a5819494a3152422d8580933b150c40340918af615fc10f4039807202424a0c3e91b1d1cd61e487348b3b16741638592913b23ac45981a7113924360cf81a1133923d647a8941033e243247ac1a3034223d21ffc03d07fd1d4626c8750949b39ac0594a438052290a525c02900b929262f680fc8327064c0e64a47803603f2311c437028908f6311823c948b130429d4a4383b6016a520c02500b928ee1e685529473004451c41b98096008419081b8947300741994a3780e607cc668482d90e61dfc0b0882c946b) (ReplayFast.packedGroup 6 0x1845a3834d076e2df417782e116e62dfc5c486d90b0a34dc335420597062afc10282510a1a0ad2102c50d00c22d1c55f85070a2a2e2c5c385130b02081404fc09f16f10ad61788b7c84870d3431e412b82562ddc2838ac9171504ae55284b919762de42838b8b170601845a3809f813e2e22030c06104862e1a030cb89077a01845bd8c57170204ac0ac8b8306920bf4325833c80c32e0c0308b81007e0d6c1e2412b971a2dcc23b8b8880c30bf41a483bb16fa2e345b9801b028e04ac08a8cf704d62dfc19e86510c760ad2001cb8316ee000c5ba84bf17161b5c5a3836306d5000e0298159076e0cdc5c583cf170a2e2403a830114c216bc00d8147029a2dcc5c68b47145a194c32a8cd50b92018469a8002897f08e41e78b851712298403a8159076e292c5a3802913a628c4153c14d16e509ce0a88ac083d304bc4d98114839708cc2618018837709cc5be414989761ec4003c00703760d12001c00300bd04fe0ec88030007000c0e140e1878e2e2200dc14900362e2c11a80ed01d608bc153401b8bee05240758b7100e2006c5bd822701c22e0c5bb80510792175c0ac8aa481c303ac5b8814900362dec1128b79044e2ddc0c285f70162038400e85fd0bca07a409f84d9086e0df45c2401b83962ddc5be80ed003609e452281ce8397072c3d88b8283972ba45c483cb0bee01440758b7100e233cc67885dd19aa2e0c25d8ebd1e2105265c184bf1716176c00b81470ba602cc05a81cb16ee03ac5b8807109760f243428b730292001c75f4685816a2e3470a86210e6a2d1a2edcb83002e051c2e980b3016a2a845bf81cb16ee01440758b7100e2038400e84bf171612ec3d883c916f62a8c5cd80dd168e2dcc5c381490bb61b7c2f38b85027e10dc1be44bf803a03ac07685d3002e051c0598abf03962ddc25f8ac5016a2a845bf805116e201c45c4814f0bb61a145658e2b17092b3613b8b7c9597053c21d89bf0b0611c22e9c5d302b22e1c5658aeb168d2b2e0ac8b87171a2b345b945d395422dfc5658b7d04ee174a565c13b01d62dc403883b703962ddc02885db0bce03845c48ba517092b165c483c31a762e12236c46d17112a8607582af01da006c54bc2a71d5e07ba0e5c4f50395291655f8a448397006c0e54a61869a29845a34489829a1222512c3bf19e514265bf814b0a11200e0ec8a2486d72ddc0c08b831e2217fc2fc8655079212ec028836b068a2e04004803f17122e345b9814d19e602d4033461f8caa0daa107c12919c9027e04f8151029a2dfc5b98803028e04a46ca409f869a05641e4805300e61a442df820f013e12ec5bb88cb16ea00a4550805e813f01cc1e4805302b2027a107c05302b2177c32a8ac482b3030c0638ad0828f2e0c5658b77028e05645b88071041e2e1c0aa8b73018e2e24028861f168e0d34244461f952e04b430f4aa7869235aa54bc20f170e05645b88071028e2b2c5bb805102aa2dcc0638b89068e122230fc0a300d511b61e38b82841f083c5a38361014611b2121ca9716f9083e107815d16fd083e553815516e602fc0ac8b7100e22e245658b7703b22b2c5bb8051028e14141218b8b041e187a57ac50517152bae0608aa695d303140608ad196e62e345a34acb815a2afc5658b7c959f09e46654acd818a2a9a565c2791d452b2625d8b82958b12e46964aa1844e232c0e88aa116e92b0e2828b86912b08640f981db11292b0613f8b7e847f07cc11f4489877a1222553c51516f52a9628a8b86954703540594aa183ae2df413c8b7694e3141c5c54a6186922e0401f8347078b0f140344a4b83aa06041dd80530192029c1e78b89170a01d45258b73029a33cc6788a2d06922e041e28c6e949701d41dd80530c4228b43298cf119aa33cc0e1814f04d6355c5b849d38c422dec06481db0052017c2df8cdf13a62ddc36b8a4a93a718845bd80c903b600a402f85c70c4a16fc66f89d3097228ea525cb8b079e28b45c24a3b96f6076c0648cbb047e07cc5bc49d39a622e141e782b31715200e1708b7c8d67055c6ca463d8186017a310c34d06922d1c6388b808c230cdc5bb81890d6633c415984b9039e13d613c8b7c85670d341e48342848313640398e0103e618442fe863d0c42175c27a82b304811ab635680668f6307540ec8b75168e0cdc6368b86866f1b5c5a3833716f91b5e06481d90d9f0d3439a4659872e28ea322c5d316f9181e0978b7c8ba7174c5b98d5d0bef03ac5b8814f1711174e0a48b71025e2732284cd3916e511b603583c582562df21b5c4bb05fa0f241a243378272323a103cd8d0165079e2ae89d282b70aac0ad4109953a1ec2081c76b0fc603d43ec409b9c322f42040c08117a60e1c5c3408187160e045c240638496018c04d808115462aa409b806315620206125808101362e34570409b8136040a082c12f1561040e12580631546043c5a4409b849613a40af85770ada04b40408ce90bb20d641e28b2709162b1c59283b5071611dc42540818a8a04e4147406380c61514125810480c7093412580631b1204a4031c0630aee15b428a848a80c7020404d80630a8a15241258ae1017e079c0818109023210d428a8347164a292c2e4866d0db22c9a0f3cae1017e026c0408207161a013c08b85150a0e2c9459483bf03ce16fc0798a4a83cf01cc348814d164d03ce1a68b208103))))) (q (q (q (ReplayFast.packedGroup 6 0x77a293c8c10ab2149c74345db9e7e190468745d38d2a123425245c788c235822d7c4570d0d14962778dca8a1b123c49345098a8e3b4227bc3cf197d13d62b18b5e89b313a464244bf8a7e123c63e8e7c820f152408344bd8b4611847fb44a78d6234f2074c2ad0b4a03a223cc49309e612f2236c14d0be510c629f854114150bbe20782ee878b121c65a43b78092362a07fc049081e03fa1bec40f02010dae2a788c086d3068c1a0c5430d8a15ac34c862f06810d6e0d386950c4e0d0629784a6866f114c2a1864e865306cc0db84e91a2d0c1e22a847885e303d441242b389860502153c2a70566233a177c0491f320cd216cc07f03ea279a15bc0a51b250ad64ab831912b10ace46382a706222322153c8c5118d09ce066809284c70ed422e837d075909461e183688483090c1dd8ed2847f352c4df829e84670ab42748a50838f068c0e38268845704cc45f4225807a01a2102c61d094d07a6183837a8397139c2d18c5e820f168c08341c986523bf20e2c52718c5070e0a488dd0292260c0a4854d14ea295c2638a728293070c0a48cbe838715342a585250a4229ec54381c51502263447181a304c618ac34c84a90386133450a41c79cc212a20e2c54b0a9a131c54341498292152c2a68a871516131c2a5898d1502152c4718525034624b20e1c3150826294a0ddc4ef030b0aac1114159876a0ec4181837c8293153427c8868828f0074790413f81ea1ffa074c24b05e903862a285a108620bd43aa853a813f07ec30c826280c313b425b405f8c520dc200dc19b1c3900661de81510d21002e11a8e20801303a40a24005818a33ca001c0c71b0d000600180b500c22d1c027801b028e001406e80d9170e2dcc0058cdf08da00046a38b7d04ee2dfc5c1814b069a3cda000c05f08da002c001800501b22dcc05a8061168e013c5be827716fe052c348807316f200645bb8061168e00040eb8b750006001406e8b87016a2e4c5c08a010b9219b4004400180322ddc02f810f04d6002c67086390006001406c8b7301ba2e1c05a8061168e013c00086f90b862b345bf814b038e289415b84b91716160c4d7405f813e017c5bb409f9706002c66f8003000a03745c38061168e0d345cf8a7080bf000c0528abf1d45002e33280098006001406c8b7301ba2e1c0308b4717062e241a686d88003000c00280d916e603745c38b8317120eec0a68000800b2e0c5bd801916ee01845a381d9000a16fc66f8ce10012017c0a481c500160d0202fc0050b7e337c0048b7b00322ddc0308b4700060764670801b170e037c1dd833d0016070c1358d5d16f9002600285bf00322ddc0308b47069a2e1c0a480091711001600d8147000a181c08a400596f600645bb826b171201845a381d900060f1c000814d16e638543108243027e00146c885fe8003000c05a8061168e013c0038149170e0d3400040198036051c30384f5022900066a48001048500261e38cdf000602d40308b47009e0d0c1a2834d00123854153869080072e0c070801b028e027c001826b022a04a41538b888007000c5c38061168e0064574805f16ee07640a4850517160b641a58b81140606ea0a4c4bb15e9027e00c805f16ee2ba404f8b8b0792052204fcac30007006402f8b7700c22d1c0ec81470dae000c5c5809f16f201ec11780b28257013c6a4409f80be2ddc0c28073077601845a3834d00320764574804f1a920eec0308b47069a006402f8b7703b2072c0e185ff19c216fc40180051b21017e00c8ae900c22d1c04f8233045608c45c58b7916fe04ac5c383bf17060d3402f8b750c22056425c84f70b0a2e220acc061168e0064574809f04562de40958b8717060d3402f8b7509ea3ce2095c35d0255017e01481db00be171c312823e82572e0c0958159037719645c24159813e08ac5bc8233171604ac1e4823116fe00645748061168e013c0ac824116e905660c48e08825701845a38b81069604ac04f822b16f2006411c84f51e7222545ba412b8982006c0a38abf03d22df204fc147013e2e1c6758b8517062e2404f8b870032006c0a38505171604ac139814d16e604a408a412b86020f0403a8ae900c22d1c0278cf319e20d145748061168e013c6d585bf0036051c25c8cc516ea290c27a8d46813f00640308b471706027c25c84c3171604ac0ac81db16ea2b3c5be415995d201845a382430046001401580290d8e2e045ba8653096a06243128d1d036904ae0308b470b7e337c159409f9706006411c8061168e33145ba802903b6090c2e38625147500665bd851503762e0c0958061168e051c5c38159069a0eec04f8b851a6233c4334801916f201ec69f8b770a0e0f645c58e1905de2e4c0eb8b7480332e0c0958061168e2e1c04f8b851a62194c66a801916ee072436f81cb84d6191200cc01903c606ec0a382271bf6293200cc09f170a2e0c0308b47170e0d340dd8147040a2ddc1138019039634fc2668751171508160958061168e34c432685fd030a1b7c2838b7d171614244e1822919b5027e0dd814700fa34fc5bb8b83194201845a3850717162e1c17781d716ea027c1128ec883772e0c55f82050af615fc12885070a2a2e2c5c382f116ee1d5415a81bb0a750bc60308b4705de075c5ba8203013d0bbe0308b4702b21b3a15ac19119f60882128c12b0a0e2e2c28a8b8704a2) (q (ReplayFast.packedGroup 6 0x1fd42a785590d96189c72f80f11bc61c94449421189a600da08dc40d081e160410b8bed0a262fcc0158be9069e076449040378a9e155c14685590d96189c415803702363a2472f8800823720042a785590d96189c72f80f11fb21b543218557082614740e481790efa105403482df1f3a371c5a984d7055e076c2dd88ec806f20ac2a785590d961a546e9811b1e46155c2a785590d961a546e98e7f06160fec01b86a50ace08441b540378202066c1468179167e2ee421a835d099a0d8c3bf8b53006e07040ed8be51e7a2fa2108c4e90b46112c57a83e90c9605fc1b284db09e2146410880630b010fee0d183fb0f9120ae2a785590d961a544158dd30fea068c3e148938ace247a3c0c8931146068447b45af8b5e21f22aec8410f0221d44d8885087f7157436485670a9e09541fd8946885f166423a411b8a9e156436985b90d96189c34a85671cfe0dac185842f0896104c2088b3f01e2046c3b6451d8ace153c2098aa687fb0ff428e442f86d6112c217484b90962122251c4f309b910be76d830b094610ba339c4e70ce524b62d1892c877f03241df41c58a3e07120bfc3e902fd2636038898c9693159c72140e1850a03825a3c04f199d267629e899c9687114c460438d86220e32120c34d048124ae2b3892a85b308e416c4003829a000a48bc457122d1df6415877d02c221c25a0c81502c21dba59fcf070ffd2c3e2d184748b5f21442d7885e8093005404580490b690a6614c8a048f4f0c5418987a687f714f4248895507f616b2586c44d10cd2bf6435845110a12bee2b785730435232627988c895f303c450d4af790ba114c439484b889a212a543ca8710b92bd63fd84570ff12bae42f845710a105760ae8592951f0ab42748a8f0c752ba67958810928325043e34ad190b6115c4264ac3901e115440a41ff83fe21d2550c5650ace222a54dc81108ae203a4dfcaa10f9123565618a9b11a9194e22c8652858f0b1c4df4acf819a087a471c4ef11c52b3671e826c85330a646bf4acb8d1e11f24bbc54912ed2b260688442958b106414545298a521002561c4530f992b062298878957f2a3c10d4aa790462302552c54f04aa03d471946538ca632fa54eccbb15392a8e80187fa9543115c3e34a9d839a089c10d4a8f8886087a12dc25b17412a2e1f683e101652a1e22b884e8b2b13c42ca4a7b88b216020dac01f002a06d253ccf23177d177615685dc859b0f8c1f880b285970b2c16680b294eb0aac11049578436255c10f49d780c6275a539c9f910ad291608880fc8f77152c22684690f75290e7c18e9a940f113c43344a78a92129a36dc5650db50b0e16180b2906f290c41b48bf948a22fc503442b84aa10aa35cc6b908f60abc0af897c94e3087c0c7895694c314fc7254337866e105c52d4673849e19ca52dc843107a294e3fb894594ae1f12351c6930d46251241dc83b08aa20d251dc0a518d518363068a3b07060e045d84a3b987a0e2c5da460d976e311c1c38c3e885f10bc306459d9b1a16724c8c0cf01250cde19b88368863068479f823b0d3a181462a4337886228ec21283368863210c51d843114862642526c4f1055e16524c8ca2d0d7e1b342ae8cb9101a264441f4a4b8d3e249a51dc41d083e1dcc51d88431b061fda51dc599089628ec4a88446866f28b43fb883b066e1dca3ccc3190f31291622b88349487114c41d4a4189de3e9a2d7c5af1bad099e22783f701ea099c2014a3b889e20e250cca2d123e210a4e3c367138d283e15682fa92ff283c4bf8a18945b159c4204447939a111a0bfc4e702fd1ace17386b286370bf418d4a2989ce238a512cb5316d611dc5b44a1b88b6104250ac5710a310cf61dd833c93f315a44fc4a0b89de088a501c0bf0182342a500c5a307de14624f5c54d0a9e22e24e9c3830d85271e73f89c39be6136a4decd131061240653c8870815302a448049b38556086a4c5c0791e9d07ce2b6857905f506260f98b9880cf00f44c58067014a33140c48d24931b01bc03a8b8e853f0aac14f460f87720e0c1eb860f0109262e01e818909a606da1dfc3bf07b9260e01e81b692b30ea46d34957808606da4a0c4550f9924b61f98518923701c467648e38a9235ca467c2a9053d23262ae8c5d1d19231e09d8540918b246c45a81a10346241a45fc457106d2256430845710a521a6547800080b7009c05f811900b520a61d88f1b0755200e2478e7c8f631344744475589a2219a3a8c4d110011cd629f8f4a82b315fc2be81588df3133441d46df82ae164a36cc0d319e91b5e31f8a2919651b3e0888dce8d8f044401046ad8926249a343ca9d10c51a1620981008cf7296c3c1466b904a114c41446599d5227741dacce9076900de5f68bef16a62f7c5f989bd05fa00dc12045e58bca21d2329ce930889099e72982668ca319ec65244798aa211e2119c5a50465193e1dd8aa6829311cc0a4464d81aa1ab2107c155041d0c76231831c8c97139c4a04645816e290231dc24b1435189627486248a83116c222422b86be08aa1c6c541071918e61a48f188ab7150c2ad4629855a27aa312c2ad138d18862738f5e85470aa4151461d836606dc0c580908c3303346d346118a7a150c4c54607819a023a2fec22f1b7517de76b8c428be708c40e845e58f02058441744f989f20b122eec4e904960ca44e341df8382) (ReplayFast.packedGroup 6 0x2d5c26389eb0ab21b2c3138e5f01e23f640d286d30d1e1b4432b85a509ca250416b891f14fe15a42b388df0616237423e8b59119911f61ea847d060e0d440a681190bdd23762b488dd16b30aa45284b57882623cc5a0cb0d123d248e463892286e3157c65b8370967f104c3f34371833e0dc4561855a91bf286c46f4b0d8ace201257cc29310112b06276822283bf1b344fc86cb0ace077c3574aa78f0a20247678862953f15fc1114a7f945a20ec48f4a7b8ff61f8c1b8881094ef067c76d45298a521aba539cf831d5d16a62d18a7a8127024c4d785a894c732ec4d34a5f8b4e29ea52acdcf0a7529362ec8ce907590ed61ac83b4949711744b043b58afe15f42ec83b48f672b2404847ab8f660d9c3d54a27947a29fc1b38a9e8d471a8c6e9415b82b60512122c4e9014a09141168abf043e0e9c28c4a2190da11444294a1f83421e724c8c4911442292a2d4c9910b52146250acb0d10e10f7e1ef8c7494270284032497f91c225fa3b1c53f1a3d1b9e2cc8fc31ec902362da80410dce02341d580a70ec5281e501854d150d280e29e88c10ab214b679786cd0a59090e0148242938721a45dd49979582218a4a3c6e70755113e3f1844f0fc92486418816110ed24664d7892c920f14fc52f4903942a0eaa3cdca1f14120d9c50947998f361e643d048f7939a28aa3cfcb530f3e2fb2477c0b11f61161e2b2858691c323844778a628e1b1c3443048ef86220c5451e48e186260c5451348c988a61dda3cfc34b17dd1e7629f8fcc8e9b139425b407780fa01dc306874c8ee30d2c609449b8936131230dc79d0f4a11a43cf437b8c3600741bd409b8ee223ba040c08101362f3a441c01d066921d62728499096d20ae4158b5c905f331c46582f485e7162c17943b388c60eca415cc1f069a308a405c24705c207bc4674483890634623f6c3a3065d0e66601834d180d0c961cc83248fbb30d4619834b16c1162e05280ad02ed080e101858a8f2f2d645ad834916ad1a064e18dd28bef17dc3408ee116d11e2629c83088ee3234c1b388e08e4b0164153471589de3c5a386c44f10d91a0661d834916c9192e29f89968b5f18040f0425b9b9e096a2cac70d0e29157622a845110c914b653988468a3b1ff422787fa813b281c42d4037993211f2019c033013a206a019c037083e00ca26dc80f08a2204a226ca590fb500de01b889309b60274574809d00660c9c07c819b102a11343f98813046f2be411b40f98d02378c05d80f901f6373a01bc09d006d136e04e8ac3112509c642f845310e9027604e8271100a153c2ac86cb0c4e1fb41b887d287f729643f64271813a09c4402854f07f6156436486311db6066c16f89191115121608487d284e302742a78559100a121412a86c90c62131c3e982711105121604e80330a9e10642d744078a5a101a1fdc82f013b00cc20c841f0a9e159c460844b013a119a178c13b14a90b7e15584e705be088603d807704410b7e15584e71b1a27b414a8d4514ca02ca16ec73316b9027604e84448533124c2798926842313a4733400d9b7200346d741df88aa21920c0c7f908a21ff208fc2990a75046e1858734806700cc40d80330a9e156408d86cb0c4e047c4028fd9033e1fb208fc0330fa5046e019811b0556153c2ac86d30d1e1b2c31388051fb2397c3e981a301e2340c43e8de309da134c083855c823700cc417410983463f62019c0330ede0424019811b0f821f6c3f9855f0daa190c3688cfd0476343c0cf81e1023208da08dc033023600dc0198567123e112c57485a30556142208dc11b09d20b7a08dc181021205e42ab828d0066157c2b386d30b72247c2a484e903e22d045618a77064e134c2638eff039e03c41558be50236047a0c0c033006f1fcc40b80370f810426019880a806f12440d1896e806700dc1088109030200cc3b6854f0ab21efc3688cfd0fb21fdc11d805903be3c52019c1090066153c2ac86cb0c4e397c17883710826040a0c0c181021300cc16e81090f7e153c2ac86d10d423c542498927119213c465f88088213153c2ac86d10d421b2c3138e5f098e0bc4209877f0926249c46484f107f632fc08443fb92be32fc43142f18c4e104c3b4895f0f910b762a785590d96189c3fa84e505ba0b7e155810685bb397c0d5c77105e21e5a019c54f0ab21b5432186d10d421b2c019818103560b7c59f8d0f05ba3e742638903055e241c2498595124d0b7e0bc854f0ab21b5432186cb0c4e155c1468fd9098e136c16f81d503b62f945a981cf002601a20d5c5570a7a2a6421a87bf0c4e159c72f80f11bc61f143e684850f8d06062a785590d96189c3e187f506e21f72019c17909ca151c2a785590daa190c369868f0aae0a340f88033033608940c08edb167e2d4c26384351e720aac5f2811b1bc606ac0ec82de835722b43c488a51362229a0c0c0330336153c2ac86cb0c4e3f643fa40338aae10d4263817909ca12842a785590daa190c2ab828d07f600cc0d58b3f05560b7c0c08bde835705e42a785590daa190c36586270aae0a347ec84db055606aa26dc54f0ab21b44350882d092623240e089271066293456641ab85be060611c81d5043606445f2403382f2153c2ac86d50c861b2c3138557051a2a6415587bf17be07c42a78e5f05be00cc11c821b044606442ec8be516a6060450181aa87f7))) (q (q (ReplayFast.packedGroup 6 0x47e16686f3023d0b3608f82cd064612442af86d112de066c1fd42cd859a0c8c1b283230fe61f642f487be859b16341b58323059a207c248854f0942263c631436b859a261440443658ace11342a7825512661f9c5a187e28647201440d83231db50b3667c86cb0d2a0e546e9819b070a0ab408f84ef0d4a1b4429f85a5049618ec312836b0d52078c2788daf0cde0d941d38a2919f21b2c2b2844505990fee15684ef1c9a092c31d86250d5207ac04484f10cde0f841d38217133614dc4be898b05410dae15684ef04960fa41b543959036201467c86cb0c4e12121c2ccf90d961a542508f231ba60c661fd8804861f24fc3e642cd88ce1aba0ffc0e9099a2d7c72681570b16320c16685030cdd070e2a7842b001906a620880470ac203f208fc11f001a066c09e411f8fe6153c006819b1fae2012006c037001a213408f8413001a00dc411889310f905262b4891e823f0524006803715a22d040cc811f1d110526006803715a220040cc841f1d11047e006803710b6077c2118a7e801b047c00681490352295c4a0851f03320c2c0788a1b117a247a0d4c00d0ff10526209811f801a047c734889310a1047e1fe800d0a4e262442a400d8352149c00682cf03fe115408f88f314ae1f3208fc45108aa166c08f81490b222bf40e1855909e212441c2897883ff00dc2ab851f0626296c20a81a98a4e00340d489891cd106a63038af50a4e0034167851f100a159c460854d0b7614a2006c52704b20c641ca84a5001a17bc0d441c395fa070c4aa41a9911633e436585d31741003609e81a914b211541858313061e0e1421385e1121615740ff87170a9633e450d86cb01e21a947198257001917862a4844b161d109e3f384270fbd129640488f319f21b2c34a85e1094a12345d045e1862617821cac395137d0c6618c8af90332147c078830b14360fae1c9891e86330fac1498a570a3e0c6446d460794ae147c18c87c88bdf25542a584131215047e2a48653023d0fae57a829307d6147a2f2c4b909ad149e08380328a3f14f429385210a3e392a296c2930d0e0662291c7a90f5a0c443d044898f4e1e6223ec55d10950dc62d2867286a3031c24441e584962a3a083c58d03ca0d440838a570fad0d460f283508643115c3f441e586420794083852308fa08cc14983711281148e0f2803710460a4a0b3c16712f9146e14182b901d10796190863b0c4a107c0f2447d94ae11f20f2c24b09d2169c2ab81eb03ca0a2c15c8e9b12fa181c0a981731b5200446d08a4f088a05120f2cb5f01d205ac6d482af07ca079435d43eb86322602083c10710110dae33784f10d51041e083832082cf059c1664107820e23cc1494107855a13a40838af505250c861b5832107d6296452b889e87d72024190c36b0642065429187bc86430dac1908cf90a361b2a190c36b0a5a0c843fc8cf90d961a543df83eb0bc3109c3fb43218642223a296c3fd06d514a64b6831912f50ff61fe847c8a47065419043fd872a33e4365856513fd0dae01b8881006e0ff467c86cb0aca14f4209836a87fb00dc1fe451b8aca23cc4ff44a39cc2178223ec9bf052510065aa834b18050ff65688292872b295c57a43718526295c28d436b90461aba1a8c03711010c8652b87d8852f0a4c44040778bee01da0efc45706220a5a0d2c0bd0c1d00de0d28413006e106446381df117a212c48f41df8a7a157c0ef81790aae07fc2f2891f051e2b8a183c11102e10a5e29e82970d96156428f8522852f19c429441a5852e0694269855708690a5e14b853d0abe14b4136429782763662136c91f0ad2159c435403789a600da0b8c32d0642096a01bc5a509ca05c401b82a91d3629447c141a5821e00da0b8c557006e26a427280370a8e0aa452f8a4282c7152c501403782c600dc4088163006e0a5c0198171034a18946cf84c70d6e156436486310da21a8401987c910be217414c824b039e155c4d3828b026e25f415782bf04da070453541a5898e058c01b86b70ab21b2c3138a7b0f9100de0b18037098e0a5c0e780330aae069412586250c76367c0f1881b0f82206424989a70a9a0a2c09b855912fa1b2c15f86a50946207a0d2c1a502c600dc54d84c7060e134c407831110190c1e18386cb0ab2153440c43078c4e19c420087c111761f6a0d2c7f3006f00dc0b8c16315ea2d0201bc16302e239a42638297039e00cc0d284d3006e1f443e940378b4a0b5c01b82ad0496189439989a718f20afc17b403794ee1f7c3f380370fc106960b181711cd200cc16b84d3052621e442287d710aa00de53b803682e309542a784c702c605c45758a8707fa38ca0b8c54f098e058c01985590d961b4431386a109a60a4c0b8841f197e13c472f895f1a061dfc356876882e3153c2ac86cb0d9218c433888450fae221c42a8311038229dc553826d0fe205c4157897c806f0c4401b416389a6069202bc0d5044500de22a855f0da61a3c36886570d96197c01b83d5060e0d441ca814d00ae01640b141a586d600cc0d285570c4a18ec125873303222b144d3436b8f820694019823306d6104c4a0837112ce23321b8c4c713d6156436681a5006608cc29e89f90f950dae20981a5006622b445288a707aa08cc45587bb0b1a22d20d2c1a50fb6069459f87e108aa248c1b541a596ae06942098370834b1ef43e080330826) (ReplayFast.packedGroup 6 0x29c5f28155022e000c3db817481d703ac60e83570006045c0758c1d18de029c5f28b0105b6269c25a815502ee05d424084d903650b6e001811701d6307463783d310561f12121c0bd15b6020a075c117000603ac1a3834f00d62d72075cba701d60e2c05e83d90cce16f44e841f58c9e307a075c3bd1849029e0538b5d022e03ac61181b5800631bc60e8363191e342460f8ea917ea30645d381f90c7103ae0538b5d022e33a206ac5d9174d03466788d6a814f029c5d38055184a053408c8bc101ce02fc08b8c1f0bc206d416d806f009e16c46b540a7822e04645e08041191100be1dc8c20804b12d44d340038006307c05180a5014e03446118c2508ee2f946d48ba701aa308419980a3014a029c0688c2308ee2f946d48ba701b2306401280a3014a029c0688c2308ee2f946d48ba701a62d741de802f016a2b6c36140d581a2308c23b8be501b2306405180a5014e36a45d380d316ba00bc06a8a8913a50356052802583e207e40fa8bf51b76305a001cc25183e000c5d3824317ca034c06c802501aa3082012c0d316ba009406c8c1901d6034461183bd005e02d419983d71ad2199c4d385bd0d8607c40fa83528667034461180a706fe0e2c2a98c1c848701bc029824285b7332460e40eb984e03ac60c80d900a60b6a198c43706e90b6e5f2806f04870344611802f06a103ae037805301a2308c1de802f016a2c0411c83bf06a219a4333866517ca170c2de80191236034c0d28c1b17ae2d7406a8025184203ac199838b183a063c4e44003983e000c61241a596ba269c1218bf48007034461183bd005e02d41ee80cd17ca014c0688c23077a00bc334866519e23cd400140d596ba00940278c1900de034461183bd005e02d41c181a507ae07d43328c17123600645eb829b183500be1a380d1184620ac60f80d50196034c029834918322e9c5f28c1d00de00bc2e58003184900be01f802f06fe0e0c610830305b60cc42078bc0805f00bc7808bf5178204cc64742db85b6283425a8bf486a717f460b40d181a20d0e2828c26836b332473940d1984a06d406e8c1909e2035c5ae804f01a22e9c06d8be5079605345fd8cf11ce60d0c60f4333810a07d414d8c16836b036c5f281b5050f053461241b5983e0f2406e8c1909e2035c5ae804f01a22e9c012806f01b62f9405a80a317f6175c2e185bd036a2d1c02d8117050e2f0410ec111199106d61a980d701a22e9c06d8be501ba02844d384b500960b6c00e81b5093607c426b821d17820fb420b842513e10b6e19983b706fe3c045e0428797ca2d7408c8cd7178109c63208f3e84af39c479f420585720bd20d7c1af14a903de2258e6901ee0814480811f14fa139c6f682db1546235407b82051202047c53e8ae9021218ac34c8f3f09962bda102c205089639a427585471dc9081607b84d1006629f2100c5731b7d03de73482051202112c07b894d14fa0804551420584e208142638af6840b39a422580f7129a29f42c4899719f21b2c352849309e61aec26e82af0879080652b88d481ef2a8c16d8427050e2bdc734837f11aa08ec0cf82011202123c79f82050d3a18bc24e826904ae03da100c28715ee0804365849484030a1c57b88d5084e39a40cf823b06fe18543138201093a09a412b80f70daa125665c849481ef08ec32186050d6a343c0f08119029603dc2298c2e892b134453e4287850e109e154866a850f0a1c16dc2ab084d0a1e46a87bb120212542298aa314ae29f40cf823b06b6180431f81e104ba0b6c0de82af1e820a1c3bd80590df11eee12c85791c8d1256551819f04b208ec0f8885915460b5c2bc853b092a24040d98a5710c210942678179119220dc02c816116a234245ee44078cee101a3d6c0bf0bd51ea6744811f0cf51e6626883368de314f426984c719fe1e6217fc4d1065d094617f838704a225cc04140018002270a36bc013148d0d0e6b58343188212ec60e4531913a14c448686f1120914c6475890d125d100e0bc8bb884cb114c07a86d70c4e19c4132853108050a7e12c829e8f4f14fc2a1895c8f43003c50947998ab233e42a68a1c8f1b207444281c10fa91e064d387d48e2f15943438ad68dbb25f4156855c8d6f014c03a83c119e507560ea8ef887fb0ff4451894f033e243a356c42100d601a4051801102291aa62a1819f1ded19ce1dc83810db9197e51f89b90562278232bc1571f41015e27480568ca7004444140578bb2015c0354647814a35d20a0c5f302821ca2310cbb316960d2c5d8460f809e014c5b3440188023002303cde3006d17be64685e98ae238da2f0cc1f078e30922e9c4f318a116ee6d48222809b013425b4561863e0cac36341ad89da12640d684b68abb2b3c55f454b88ba2902294c4931691149e07c80368a3f15942b48a80809b01346e744a587d205621b9c2ab06e510ae0d1891c81bf022406f4427884e1f9a000c00110d207e45e1431d88561e1c0d1878c81c3096415c82a901c1051e0a3831c85f715bc2be82fa890b0c544b24467834e1e72228cc0b181a0d343cb444d89ce2a2c0598621105111162318947076510ae0d38942884f114c3f143fd89421e021fdc64706350e5605680af0a050e1648e880486d70b3c7a0436583c625a2191c4770151007e00f8f6a820f06cc08341fd8a7e069c0fe411f823e00ca166c4a11e45)) (q (ReplayFast.packedGroup 6 0x59406689890065033626381650a0213940b583f3019a034c14780ff096e21d40bf8e93039a18344d388d281ff139426381650b46151c0b584810b02033427f80ff05e2129207fc16b07e6034c14784d301fe104c33d813482d7131c0b285a30dbe05d20b2c4e512320e540ba4155896a053e14785f6826b3bcc421413383360032092c8f5114222440d388b681d723144768931033e267a071c12306f90356403888910fe207449a87d480b70c7402d40bf819e1faa05cc19b0d4502de27886a2814f0704001408389621042040cb6d03b230e203eca2316d901964be80e9051605b42ce405f8a86017a02ec48f143d016e3c78793033e1e2a01ac461001900be1a08384804f2efc5e281db1699000633d80810002244a00bc2ab1581000e60f802f17ca016c61080651782005c0018c23006a31cc5ae882b004e030c0a740358006308c0178be508e600d409281b4806b000c611805b1842307c1e08b5d105600d2001c02f17ca121c0178be502aa000c0948176806b00bc5f2805b184201945e08017004e030c0b5805d183a172433683d706fe0e0c30c8ba6805f00d405b8ba7005e01f402782dc80fb309401a8c2308ee031c02d8c210786053403a80170bd500be60f8347006a02dc5d38c25184611dc063805b1842000c180807d183a0cf4678802e80fb016c6108301184a00d46118477018e0f0c1c083d70cd233c419e402f8cd200ba01acc25029a016c61080651782005c0418c1d006a01f41a3835f16ba307c05f805d0b861ada03ec083183a016c6108065178201f45d383871e0216f40538c1e80fb020c60f807d1e5a39ca03ecc25029a016c610807d150a1ada053c05b184230941e1814d00ea014c03e85d681070d540418bd7014e10dc7c140a7983e016c610830106aa2d7405f804f184a0f0c0a680750d6e175c2ef8cf10cb61a241a2836d08e213cc1a1408396ba02fc0328bc1009e016c6108c250786053403a843b19ba038a017c02f1b4d01f605c80bf05ba2e9a02dc07d174e020c5f280b7014e016a03ec07d0736308c0418be5184a11dc1de80c706fe04cc17c407d81aa308c03e8c1d002e367c5ae8a5d026616fa06ac08300b62f92041c083174e03541e6839b01d50356611807d183a005c09985bf14ba2d7409a80d4826701f460e8cdf03e9035606a80838266020c05b413396ba01945e0807d183a00d400b8e7302660dfc0b24083826a33a203ec08300fa2e9a0a7ca6700b902de6118065178200b405b8c1f029e05f460e414f87760e2c1a48242816f308c0328bc1005a005c5ae8b95183a20ac099838300fa3082041c003125101f61ab807d18460f341cb805b078a2f9203ec07d034a2d7203ec0bd0332307c0328bc1005a005c2e8805d0bce17042de8c25016e2f9403e8bd7029e3a9c041843706fe067205bc477016d01f660f8199017a005c0328bc1005a01742df8c2500a601bc03e80030252273410583cf0016084a105cc1f0776005c0328bc1005a02f402e85bf00a601bc613820b0427006460d420b802e01945e0802d017a01742e4866d0b862c04359827b183212b41df8bfb066e11ac3d241a5800633020ccc3d3105605f6096835882cb2d7400b8c1d172a308c1e680eb86ba0f12053c39b03322e9c2de806f0172307c0298c250bc205342eb405b983e0f34001805b16ba0d7c1fa8c2502fa029a02dc0bf00b617142f883cd000603ac1ae83f481d7005c239828702c9016e05f80651782009c02a801700b6017473983031aca03aa0ccc06517820dfc1cd8f01174d05f6239817d090e2f920bec06f078e014c00b814d017217aa0b5ca5d1a4219ca032c065083e1a12017c37f073e00bc1eb40b7816e005c32285c515da3092099c645016e35ea075c515134d029e6cf8ba680cb029c21180650201029e05380651ee1034609989ee814f01946934099823e210a012c4d70a2a0092018c64f00620e2c1fd4065882a02646118065082e1064053406588320264611840f183a03441fc8017000627bc5ae802b00ca2972068c349183d029e2078c1d01e2005c1c4838b174e3aa45ae834f0f2206643d14099802e000c04c840f014e10541fa8c250a8208ac73984191b1a186a053c09900060f3420a83f481330dfc1fc8003081e106404c840f08c6139c0bb817902a6055c0748a2b028e33342da4099983a08ac5ae8be51ce602fc015801700ba01962e086490636307a00bc0171846029c5f28117000605ac7824017802e029c5f28117000605ac2408176802f307c1dd801707a6029c5f2811700062c04075847302d605d40be80651056026406881170006029c5f280eb02d605d403280990b4e0b5c580801702fa307c0f88f17042a084c60c89a7047a06920b5c0a702aa2f92032c0eb08e6307c1dd801707a6029c5f2811700062c040b5817d16ba20ac061806501a309cc74f837f008a0f5c60e80d10cd101965808003022e029c5f2801701d605ac0be8b5d0186169c16b8c1f0776014c10a8f1717ea082c109806482fb367c38a85f481d7029c5f28003022e05540bb40659832269c51b8c16802f2e9c0538be502aa045c16d8cd7178200b4075811500220f4c0018c1f002e308419f834700ca20aa00bc0a717ca055408b89cd022a00740088003002e0a8c0ba401782aa045400b82e7173605f427b88ee85b7) (ReplayFast.packedGroup 6 0x2e8426082ab0012013420b804514ea086c067824b01560284157837681570aac28988e281430ebc209800d1b4e1bbc50d8603062e021e68986e113ee277c56589e4808b0aac110808304b22e84260804d082e00241d78413022225dc02281c9010e0abc15c829b059e28ac1c9800d08fa0c5c4de40878502044c6a0833c808b123415580090826013420b8223008a022c50d800d08fa180c09a83af055e0ae418b8d13067626545304083809a01de20b84d6801313a410e8008809311443cb834f0ee1002620981130556013420b88c700122914020803b075e088c75883731d36350c157827707260124006847d062e344c3cf89de8093118c024404d882e0964155854909da2e8424b804d083201dc110811119ee096c0418041002e04d422d82e88107106403b84ed055608840888171009a33dc50d813480ef09645d0804d092e105c14781111c9a05ea026c41504b22e8424b84990b9a13b420b82ab021e0444041845f08c6116c0f480770d8e05c40bd8a9d00ae01340208205063901361558259174212640878417092e0444041845f08c601dc363805702f605c408984ed0c0e0134043817716be0cfa03bc4ed014202ac3d0822107ea12c403b408384b204445d084ed055605cc2088083044205c20b9c2ab0a12044408780fd008e05ca19fc843062e1e7a19ec97d051d0cee41e89fd152228f437687b4866f10640bc43339a8a088a18ec00d02f20a3c18b800317da2f7c5a98bf11722075c1c388d2863719ec5dc431792421e0a184c49706110c3620c846485f314147c8418d80b63a2408181a10419062e56a858082b706340c5815b19250bb62518fda85d7114c32542e7865e0cd40228a0a85bb014434842db8ede204407a87f2856f092c0d942a3896613a40d9429f844600f430e42918412029a143c54509b212045af42098be63cf417a42058b4a092c102414784b2202c104408d828e023213dc59b0dbe27ea13ac2c901661644114851884e7076c60142719dde2da2133c56b0ec618bc2974257891e119a122c41701ed090e22b86ae847b123c08481a31cc508d61788463028e378c193813b011a3a64222422b8476068412b421584e21ad20e3c1a304d2071c203862c842711541b4420d8f9203d43df420b833603c43034031869200c2096c12d0d5907d61ac8a4c83c304bc21a41df846a09120e6c4e7120506fe79d8144836b092c312863b0e66298a0d2c8e7139d05fe268817f10ed066625a89590c4905fe26388730a9a1ffc0bf82af102a28d4566417f82fe03a40c1c13712f905fe2ab828b098e28d40bf4057844a015a0bfc0e90be6000a09fc13f10b105f6157829e82eb0e645aa41738ae615c42b7804113d2088a0b7c2b9026905ae2b18bca82d3068c11d835b0b5d058e18981a30dd2042208ec627021103fe20f898908b2111a072c1ab0fe903360c189ce817702ec01b402788c21492000c0cd0a8e139400085a9004e168c4fa8d9905560f941724001819a05a400080e515fa0a4c44540e58b46009c0728168800303340b48413098e159c503800081cb25440198ec7057e3dba000c0e50ace00040b489850065000626880cd02d200dc25a84c70002134c2d1858f0a0a03fc41f8e570fed03fe72780fe81cb05a420984c7019a0394423885d10ae047443140e5819a05a40b184c709a6039433b86d30809039601b819b02d603941888845107220fc08ec367126d039617e85670a7a014c3858855061a212441a87c7109e13cc1fb833b19720c5c1a584930e061aec65e86cb0da21b4c0a886c119fa1a842dc80e508f206fc20f85ab03c21dd4062811c82d705ac707884882d7383c0ef883882d3104c26384d109a6033444281691112214c421886110da05941888f5b11861a9a0b4c16909a222320b4c16909a2104c00080cd1b1a0de420f87d502ca19ec080878300b22d3a0b4c4d109a6210a0b1c41f0d0a104c26884d30002033401384e50a8e058c23f8f8302d200dc0b5828b1d360a3a0b5c67b179105a62a384b5095e14ec0b48bef16ce2f242fb81190ee505a613a828a82c7104c26884c7019a009c2a3857f1eca1b9c4f98505072605a401b819b095e14ec12981630f0a2024431826710dd05a64428889111a174c0b2c88910da0d9c42941558f561ee2000c41f09a6033401384e50b463aa42688ce9152a01ac034822513ba19e424589b7014a004c01b845f030a07bc000414f896a1e240bd413584b229ca07fc41f029d034e40284f31355033625e802789ca151c2d18027096a0334230817f1a461602066c481019a151c2728ee4819b121c2a385a308ea009c2d184e501a614646a684d30db212d42688547019a13fc6b082e51a4603fc14781550c1a28241b5803281ff140427f815f02de05a407f898b059228b4393874b0e6228143a9859504760a42066c5a309ca034c28c802709a61b6425a84c709a2059407f8a2d0852033207fc1370bed033626980cd1085034e01385a30cba083420f9014819b22fc378402789a2107c0698027202a0aac06640d3804e0bb4066c4e50a8e168c6bb402789ca151c06680d3004e00d477240d38b460bac240865c804f0334269817300d6104c342867b004e1f52066c5a309ca033428c83e9006e33a41f2892d098e0adc0ba898b02ae0adc147878103a232ec34140cd898e)))) (q (q (ReplayFast.packedGroup 6 0x69c7f740938b06024c432886b05d6215a038c5630bed00f6038859702e600f46a284e90b2e1514052850104ea1ca411682ab1e06087a01ecd45151602cc06f80890376056401e832882e735142748a3b1b522a2c0ac8a290446007c26f826280e3363425e80711cb6195c16880b282df158c14341658e660a7a0a1c7351009024e43780931072135443640939072024c26988671c9e047a099c1bf1d35025e4928096817f279c16c81f717f9027e0508982812f17641568a95044a0bec111407588ba357a039c16110b101c61f984e901123a2a037c28f020205e418b831a80db1c7c0368073012e04cc04f406d80e6025c0368f471b7101b6039809700da0b5c019806f02ca1cdc05f80970abe1b2c33e807100ea36b4178876080df050c365806e828719f42308073012e01c403a880514b20bc439b8761161e36b42a4875c817f01143ae40738e3e02fc04b80730d4e1b3467c85590eca15340b74073812e01b416b8033017e050c38e85670a7a01d40398173098e1d943ab8cf90d96138424682591742090c3ad4173812e01b416b8033017e050c38e8173091a14842ac86cb0cfa131c038807505e21d7c6d685110eb505ce03a807309c1050e03a80731eae1c8a05fc09700da0b5c049c42d006501be2af809680db025c036809300de05fc05f406f812e050c0368707023e027c67c806f0ecd050e0498097028601b4383809719f205fc0b9806f0e8505fe04b806d19f2024c383876500df13e403741738346025c0368cf90e0e393c397409380da024c04b416f898e1c720a1c11f00da02fe3a3854f0ab2025a049c4c700df32e438e406d8e0e1b2c03686a50e3636e438f406d833a01bc049858d05e2025c01b84e50b4a01b42218ac90163131c05f406d82762634272824b0552087c04b82f1006e151c036829d028606ba049c6cb0cfa151c27285a51d06112c000806f02fe05bc04b82a9012628a401b819b016105be03880750e7e10fc234858d0e8502c633e862700e201d47ec87451f0a1102049c6cb00de151c27285a51d06000433e862702de11943828c450b4a151c2728e830da21a8436586a500ea01cc26386250e3a0e9c1d4866f00c213c424684e302e501be2c6809709ca1694000813b012601bc01b8c91040636ec76280b1045e134c65a8f2480df16942a384e51d06163409d8093193a01d403781e91752131c38e870503821bea0f4c4e5074e0ea438882471ff1024e272807100ea01bc0398bd9175a131c0f48092833b3a6c04b85a5000205ec0ce803703d30bc47c1419d857237ec15482031b760bd4141815482f700042a38e9b057213942d282590552092c4be851b02a6320c2418f25098e254411f416f80e201d40b74173924e1caa0b7c73b1b5a1cfa04fcdd31be636e204bc0970e4201bc03986ff02de1c3c380817b0df6067c0fd809f0c2e14ac651826901ea1bd421980f703fa05ca0bdc17b0e0e025c37f823b0df505be20b8720812f1c8420b87010e42025c389870f03d205ba0b9c4d10e35025e380819d0e421c8c07f859705561c641028a5111c605cc04b420582f61c1c0ce872301fe1c6439085970e1e099437a84250e4106760ce871f055608143908a8308b21c62102c7210b3e0aac390817300ea01cc1028db91eae1c74267809714a213243ab883d071a1d6a102c1730e4201d403786ab0cc61354385870907aa0e420cec2ab0e4211744a6417b82f61074390417b833a1c84212871302f61c0403a80711b5a19fc2f1860b0de907a607a8758833b1c840ce816e839310943b6419d82f60fe407b80971f56117438c842100ea01bc38087090e1603d41ea8311081219841c7417b882e1c3a0b9c4550e1505be21286f482cb29640a48b4105e223ca0a4c30502921ff20aac2bb0b163b12066c2c105e502f62a4843481330b04161408593621a344014031819a1ffa016c02d08260cda016c045051200b4022841308320552016c099172200b420a81f100622fcc5f7863917da10641774031805a0aac2a4840d042d00b6022841911ee011420a80ab08261064146817902aa2ee404c8b9117de05945f8816f06020f040168ae303e20fe423e803102e62fcc05e8383010a173c67883450066241c513417391fa0452018c031172105be0aa828d02f20fe451c8bed00630e1c0188bf311fa191c16a8beb0cbe047c4294165808a104c067841902aa05e4146809917de2e441fc819d17da00c446c8bf28133011404c8419051902662098415008a10646cf817902ca05543cf80991079059651c8da7014604520aac317023e1df2067c41911ed02ae20b800e813729c410d400f808a003c041c58d0065003e20c858d001d0106274824b0aba2d7a007c045139a104c18b8179008a0a3451580830136003c023804113da0aac2748d8d0665026e0e4837b02ca2fc2041c5491456104c02284150556020c231896081070c5c0bc828d06f6020c5f8879b00d23b0c04d40a19a2e088a043c045023d020e14681790066055418b8bf080ef0a24442860d11a6029c4dd404d89d2092c36e4045882a00260268077083200240cd804d082e09645d080450106104c02386b10a660724225816f091a0ddc157874f01420e4c1d7891f010d028618b877d1e8a20ca041c549009a356c004404584b213045d0400988321054274808304b2) (q (ReplayFast.packedGroup 6 0xa62a2817d0a8e018c0d982470a9200a43c1853115562bbc7188add02323ff2014c0630a8a151c0d982470472041c1bf8029155629b4577804f0a0e135c0618e3105c22bfc1a38add02962bca014c063021205f40c3854701d609ac084805100da00a4001406d80c6151c135824702121514718802915be145426b841b16120c8c585402985ae075c0148cbd0d76054477c86e50bf500a60eb80291df217fc67086550b7e151c2a2851509ae0d1c5cf863d167101462a38063020e0dfc1238545155a2ac40288e310a2a141c26b8aa915722af41a380c708da01b20a5c14b00d9061e2a28547036615241458ab115de000c298812500b6075c08f88d7154a22ba079c0f3164905f62a385450846135a084c8cb044e074403181090106141c0b4c54704f209fc5778b29163a2c9c2c280ea8213018c2a385450a6209e4577405d8312132c41f8199031228b40b4805d03e206e42a8810905ae0ab4420849309e605f40f2854b12b607ec41e87a712562a3431b85870db610e43e285ad02a2092c4c8818683cb06242688841021206e4279805d0aa205a441e87a712561b6c0f182af009905f642081690f8a07ec215883c821305f4084880482fb0624268883d03ca1f1434f817d037205a448e829903d107960c484d1107a14fc0b48a2d0d5d04263e2817d037212e40c4880d04aa0424319869f1346276c28681ec821305f440681890c4e04240f6417d8372154402e81690312134441e87a7091e080c0f2880516921b6c0f1817c83cb06243e284d103ca20f2101c1b909e62102100c4b9052106e60c481ed0372258c2a18169145a1b1434c8a170f8901763e281fb107a080447c8169145a0172100c18909a205a4516883d04ae1f7a0fdc4d1031106e63cc818882d305a422581890a8a167c23a87de82d306e43fb87c50312134441e8f3f0d3a18bc24e8253034209a422581991f562034410821502d2176c11582af023206f44d2877283731f140c481b903db134441e41b9889606640c4823d08623eac4a441998fee15f42bd8189033206e42bd81890afa253441a41b983721f140f2ca2d06d106e61bf8189082e22fa0d6c417083a03da0ccc50f107906263fb88430312251441e418980021fdc4218199107a286407b81ad031201144064189833220f450c80f71086157c36586270fee20ec3ef8de301e2062413441ad9db6082c775419994a6210a0c4c19f0f8906060d186fd06d1020e216808282f7157c36580f702bb14f435785670ab620120a7c44f0a3a296404e413587d2396c273846101fe27ec6d48a1107bd03e608f8800817f279c05f8189175d02ee1068768811b13ac05d80f908c6181c193808c8143060476d84da811f137c1734075801a066c309401780ea005c2578547073901d62688041002e131c79c8025851200cc03a40178082131c2688025006613b41558017035a2a741448074804b009427682ab00de005c3a6813b04420bc409a82cb07c20eb404586ce802f005c01282f11f06010401284ed05560884195831f04be321c15081ed03d6158478f406f849a299200bc599004a13b42a382ab1b1a088400b808902ba3c0c13a40178b322f8400b4025800201042688025008a00dc087806e804b1344020828909da000426384d30142023c0128cc30e66005a050ccbb0566074479e8afb139500962698001006e1344263808f000606943ea8003110a070401289b513760f54138408f898e06b40e784d100820a2401b80758f1a000a032c013011e0282020c17b09a201040a780e88083010411680750b4a13b42a382ad0b02019433784d10002092c72682bd1516119408580db158a2d7a085c419051617ba032c4d100ca04bc1454065821613b403284c70a0a134c2a38b5f1dca26bc0cc85f70db2060e3998624821713c402084c71976134426980650f8a203408580e900060abc0e088850d762872085c4d1051613b42d2824b00ca010426380b10a0a01d472680010a8e26bc77281ed03320c2420c8465075a022c0858020829f060c14540b1845e293c2814041800201d42d282ad09da151c26880b100821604186828a816301d403284ed0496151c156821f1e063c9426385a50b020e841ca80b1028a18ec726814f190d02c603a82611f06321a048c0e918f225f203ac5a509da151c156858100ea019412581fb012207940dc80b083f707ec0fec13b053611220fdc001046603a44be84d318f1019672684d1057e01920dcc24b0f6618ea08ec5690ba9033e0d3834080ef123c2aa811d0c661a7c65688f1124d00f66c685450556292c01e40398b32139401c845b0402294201cc58d000210b401980cf09a216cc30180390e921ce43a0805f0e5900e62688001085a163401980cf0a8e131c51784d3037236341728599083200e40fd801101da2e8404a84ad063900e601c8ce913ba01da0fdc15d022906e62c68001085a00cc2a3818f0bda0ffc0dc8419082e05e4146833e819f0c9c23184e5085a363477e80cf13aa0eac1d983ed19cd07de27586ea83d3068c49c406d80da145a0dfc06d05b906ee03687ac800b01b4002412b80da04aa00cc06d003106be0368a30833b01b45f3417f80da177a0b9c06d19e50196727806480172d7c125800b1c1a13a433783e70ab9056615a83130909024e20e84170125029e2b180a681bf) (ReplayFast.packedGroup 6 0x131c2ab805d00660b5c0468039064e118c6f18ce703ee1454068806d0a4e21d414581cf0006100431086e30fb901b635e84190dad00e60038063007200dc272803300ea131c0cd869b00d90236019800700c600e4263869b09ca26bc1b88037033601b403ac00508b63b92036c39301422302031c017000f047c0318007102d018e07c806d00c6047c2c6808d0d96189c7448e5f102d018e209811f00c60064438858d023e0234366853d0239018e036806305e201d2046ccf903cd01d622d800d12ea06a2036c07505e201b203ac11f102e163408f80f90832027428f836e80db041c031c0f900c6047c03a406380c6047c438858d023e220467c86d30d1e1b2462d84ef055a205c03686b9003101b6002845d1ba9018e07c811f102e070c029c5a7004d013e29e89f912d500ae2fb805c80330064015886c807f0c5402e4019800a013c2af86cb00a600fc041886f0aca00644338857032a0c843f2884908c22c3a029c03f0a3a09b2027c001003100fe20980188057107400cc7fd00320914432804f00a61de40b080190f961344433802b10de159401f817909aa017402c80cf04263d843f28849076a015a015c02b0031014e2128018809f00fc413401990da00fc30880330abe1b2c00c84e5002e04ec2168393009e1aba028c0170276139411a83271bc603ec222404f81ee11f41938de3088a011c0464019807e1ff400c80510726157c36586110d5d00fe0318865000200fc027886d0b1a0fac209814e807f014c2d3803f004f0014013403f807e014c2d38e9b009e21b4006862902a60004099406388e6014e027886d0b1a0fac07b86f308f901464338a57061d013e212841702021ff401f828509a2135402e8779009e01445a680590f95014639982250c4a29e2027c0f510ad00fe01f886d009e047c433404f807e21b43fe804110263b6c3f2819f0f9500fe20e8425082e03dc3bc87fd09aa0174409885704aa245418a87548057024c3aa40298342276200cc42d000e047c40b400784d600ca002c005000e035c1b08c6d000a01ac39981390aea00a42bc82230a8e02a2003c007005215b42ba8518800f00640028007027200fc00380050052151c2bc85450a9215d41128ea9044619ec0158050807f001c0028019027200142bb8575044a1964006402b800a15240988100800f001c00cc3630009001e2828b21164a01740038349163d001e00285770a8e15242ba803f065e0cd418187330761001602985490a8e00140158545000e02f41974005800e00ac029806d0032001403180c1009e01741a58ae6809f01742a3854907d21414392814d00ba11cc1a5804f167a0f2c0dd40c180a600ac2a2854903c102f61f481e080c715142a481e108e601b4572814d00522c54060804f166214141e38b3702fe1a24572814d0a8e15142a4812f08de1614595812104ee1ea456c401980a601740158005000e151c2a2854903c2006459d405386ba001a015c00706ba00ac5708b27000a001c2a3854900ba014c1f4832f163e0d2c590405380ba05340148b110182013c2bb85470af215b42a285490aea02f4091818b16420d2c58f832f072e0dfc0318b231e0238a42e5402b800e083c01481f3005604a41f7802903e6036c2bc856d191500ae01481f30a8a00ac24380bc805700a409481f280330d2c1f4832f1669001655d80070a8a1524082800506ba10d2002cab7078e014c0148aaf0a8e15142a483ef07d2121c1978aa9156a053417e800519e217941a24007800e2ac40038ab700a62ae455d83bd018e15140978019156a193c678828b04ee03645594019800e04bc55c8abb077a031c2bb85470ada15142a48357086a0cbc329847309160dfc67b83db024e2acc3328aad02a206fa003c0290ada15d428c85470a8a15240278a6f0186001c0158347069a0d3c064832f0ca60dfc0798b3b086a33dc1de8473165a00641ed402b80ba00a41ab80dd16422c7c58882fd005609040ed81d915de353400140dd80521514145827704f203745988b15166a2cac58283bb02a2076409540dd805200ac06e8b3b162e2cb458383bd02a207640d740dd8056013c01483bb0c9e0bf4678824101ba036458d81d9161503760148b0303b22c4a06cc15102e5001e0148a6f0a8a2d145928b39078e001c02e835705162ccc13b82791ad62cbc5848cf10339001e5a283c7164a00a458c8a6f0aee151c2b685450a920d1c1a584351666122c329812719ee2c2459781d902a2179400340c3884604bc061401980321992064cb3116660d3455a40c7805229bc0648aae818703cc02e406d8a8a15242438c7680c72c7c1d28ac6805300a429a80630a0e1312031c06d00c6151c13c80c3056e2bba061c06d00c600a426182c50336092c0b4406d805214d4283806d098a018c17085370322233a036c029099a017428a85070a6a2c942628b210c9a0d34558406380da018c4eb85450512151c0d98aef0a620ff40928083132603ac1588b1c80db14dc2a2806d0452089c1bb406d80c63ca4654810f00d902a67918aee80db151c0d985770a8a0a3c1e88ae107fa01b402d40298052151c2a2836309ad01462988ad2805304240be80290a8a018c2bb854703660f44147853100b60ff402880d901ba2b84036c1611eca02a2028c5371c220a0401940298a6e093c01482a50b39))) (q (q (ReplayFast.packedGroup 6 0x3240a4896903c62682007c015001e00540138031002a002c00b802c802b0aac27480150042086c11c801b004e0abc01b8017008500be1ea805c8043066c00d8037002e05cc0918917009d006e00d83e7005e007e155801704220bc479d801f02b604ec010808b00960eb2017c2ab00160bc400c8569004e00546aa8239138203dc157802e8037006c00b81728037017401b8027009e03dc3254015802a009c178812f0035005600b8015047200dc01382af0087002c2b383af025600be2db809e8037002c00b83af02e6005411c80370ace0abc09285b706d2033a00ac0370ace009c017805d002a005c0b984910256048c1898a60802b009c00a8583005e01741788019025e00dc2b3801700620ebc35f85e302e624f40274015813a006c116807b03c6009c15584e905a62a2c00a80fb040d006e0fe8037005e005c0b9849100ba078c01382ab09d2006409881231cb20c4c02186a700fe1a5c00d404389220d9c72c8313067100be01b81e3004e005c0b983af092200bc1f382f1027604bc5a484f102360732017c4cd02c2005c1d7817303c6009c0958043006e159c092802f0a52068c0694043859e0352013c2ab09d200042d1802701ba05cc0a880190ad20106003802e802b00dc274801702e600542cc80b70a31005601b801702e612442b3879d0016027c08280f680170054029801509d2002c4be84810141002e020800b0012053c00a84e9055a0364125806500da18ec10f8043036e3cec0ad406d84961694274851909e201040b981e312d200da032c0151c9a0f941f9899a802b002c004804102e60ab412585a509d200540a780650a3213c401b8365000901962d285050b1e00240058091055e0024020800b002a053c0b980371cfe1a4c31882b9010e014404e825504dd0056032800900160ab4125804109d2023c00a801f0bba01bc4ac80bc801b0ab402084e9001a060a032c00b00ca01041568e4d04961694274806d01720e9c044851909ae13f427d810d016502e62d282ad09d201b422e824b0082189400f80b9138a0eb205cc24b055a13a410f85a500ca39341f683e1017203a47068b5e817304dc4cd82f680cb002400584348013002c004800b049601042748065017a0ab40b2841901330174145840b0bed019612585a500ca036c5628a0e80cb092c08580bc8017002c01b404d81960a7a005c04102e60ab412585a509d2002c1f3851909e2013412480b900dd01362d2824b0016013405780650132283c21181868133002c02682ad0846031c641406592fa03a40298edc809b0104266800b07ce092c2d284e90a32393416380e912fa014c0bd828b02ee393c1ca400b8212013433783f107c60ab4726800b01d1013608484e90496280433783e307e20194726828b133601341f883e31c9a266c0f5816680cb0ab4726824b09d202644be80e905062afc0bb858b02a60194759410984961694084816d141e05f40c3c2b9051505f612585a502da283c020817b850603520b6c4230212055c17185a509d213341568e4d02da0b24036848103fd02e60f180b882db16344d74109899a25f4074810902da26bc727828a821303a44be85a509d213341568109015e01b42408edc8213092c27482ad157e16346a541058062005c0844031802e00dc0b983af0ace0bc409786e10d1e0114178812f00321bcc2b3810508323bf40b480f1006211ec04e410585e204bc08d401b8036088a003c007020905ce003887e8063001c0184171800e06920b4c007062d034e00380d281ab001c06a4161800e22120aec0070a6105460038a20829f001c4bf414b800e1c320a4c00711c104f600388948273001c33d4133800e22a2098c0070b6504be00386088257001c3774129800e244a093c00712e1049600387d48247001c4294121800e21da08fc0070fdd033e0038952813f001c418409d800e2232043c007100d020e00388b280a3001c40e404f800e218201bc007111100d612c8062801b1ccc634809e800f00d4003800c806b00d40068017009e00dc0cd8e510bda05ec028847d11e605c411b40518abe0574365404f8106013c17883ea809f003401a805101ed00d6000800d810e00d404188810526013c00684131429003625382f10019013e0418087052e021c56882f1013900d60418035010e220201ac11f0b4613a467c86cd010e0aac067802701ba112c01a80190336156c027411f810e0a4c41182f11429001e2698006810f047c092808682130b5c01640878242066c0e2855f0d96021c29e813d0211048600680878a7a157c365812300ba048404380831cf6261c3574121823e048402281210896033c07b4125808a0482043c0870241048e21181210246105404180f70a5a04941788148824b0484091c461019d048618c855f0d961a541668dd2823b28ac00c410995ea1aba083c157173616ea082ca69100d03ee0cd806e81f3139c2d2806c81e715ec54f409b81fe0062002c005013503ae002819281bb00142d440d9800a297a06bc00509050346002842e819f001458740c9800a171a063c0050395030e0028f028183001451740bd800a28ca054c0051acd02860028c84812700140cb408d800a085a03ac005031d01b6002858080c7001429d40338026005424f4007800e000401980f701062a8448f403988ba0062019c00700c6) (ReplayFast.packedGroup 6 0x76477a4019800e00740808019004327746748bc7179601245e4401b8012135400484d10036007400380bb020206cc53c401b8012134400e8007020202ec1568b5f09d2003412580e91cca3e9c0148b4d02ae008464180d7020e2f2c4728037003501160da80418996002201dc03f038d00e620e8008806b002400384251d1100b66018c0100862d52012c0311699007e00484cb09a2168411281b3105e2d941258ede803b10940044011801210743ff84d5002200bc3fc801d003e009401c80f8804b00043df8809000e1fec00484d5083a1ffc01f8e0f0cea19c434c868b1cda11ec3ec815f09e9007e004801d09a2000400881c9083a001c07b842509aa0aac1da80150996009c00f8031006e241c458401f8366001c0808b4d031a2d5200ec751001100665a6803d179100463df800909a200040e484d5006210743ff85630996006400e8b6916d60044282899f13322db42c2807d004a2d8a00ec009084a135400385d90cf22a54112892519d2025c5e680530205004600481130ac6134421284d5083a001c5b48515003a2d94177801111ca2d341d183ed074a189437b80cd08990076004842509aa10740038159007e0fb41f0873d019a02ca00cc0090996158c26881c909aa00c4003812d01822da428a8505134e01f4472899912f600fc5b2401789aa002200ac5630011004e5b18bff03b630c2008c2ff0011002e41280730eed00260048001002e04cc00a804102e500260438001001201440998015023e017c092400980123a6c6fd81110226188c02e80930069002612c8087023e027c0928001013a00241578377037a08ec2a180151b8a33f412e40098aca150c00a88fe800f105c004800b082e106420980090556001c008841500260a340bc802d02d2118c647808d16a600ec01e8bee801300440d980078832002420b8013051a104c0bc816917be105c008800702e500263798417002200240b984150026048c08f801f009e021a004c011082e0022008c4190026105c20a80190826378c2638011139a0a2c256806301da030408e8115000602bc47e8171066201340178122802300642088419098e378c2098415082e004c0608011014623f46828098802315fc145801709ca0454008801d012a01a42f680990a2a0c9406b85e90639006620c8019008e005c524403b851a05e40b48bf28033004c20c80e7139a34cc66b80ad0dae03f41968a970a7212dc030857d0ca1004e00c84d1083200ec009804500f23a6a022c3070031004e00c84e5008a00640098065082600ec25b84990096004c522841080cb01d40d840138826004c01d8045006b169401a403b803201bc209841900e200ec032816902f20cb41478bed16a6010c5f7407180e20062037c01900de01c66f184130832019400a8169000201c4090809d133a3e7a038c123005e0482037c1111f5901b661f8b690086310a032c4d30033105c00c404b8ae200d60878dfb028e05540f74019806a118c0228173010e047c09181a7003215a42258065009500d620b8087008a00d4246806d01e2047c31a817280db105c2088173075e0c2c000806d002a00d42468087034e12a434c8dc5013901b620b8045023d019620a801e809b0134623405d813601640998015024a047c35480868047008c2914059883e104c20e813880a72edc61b81f9180d013e1768050809b312421d8bda80130024016404b8a7e099a024c34900b9010e1a5805c807b0d3402e4037869e0172018c05900b9006622d8018805305bc00540218afe0082013c1010e2d009611880ea8047128424440218ae2077a00ac02108260052010c13d05e2052a00ac12b05e204ba007c02913fe1802000c0210002008c216874f09a2050440b80a710f500060128023085a0054178858d001e1d3c25084d70002009c01b803113c601dc4d64037922201dc484403180461d3c007842d0b1a00541788001004e068c1ad823b0c02077440781c1109d009e4a5896d127610c447d4001804a0174000842d002a0bc4011802711e60c4c0a140278626068c0b184ab15861a743178180804b10b400a82f1001e16343a7800109a613540d98161025605cc0ae8289091e2bc43ce4023802a0bc40138025114e00c4011805d09aa020a018c08309a222ba011c0270002009400a82f111e6008c58684be804f16343e14025824a008c216801505e2003c00084d109aa1f0402e87cf091e037c44c8897084a02143c34023885a0054178800f0e9e058426884d511a2226c45c88e91162017418982ec802b1d3c01084d11ec60b4c7c880150276141426a800f0ac6008c212805d0366277479181748047158c02e81b31e4601242fa842500d601a405a8023180230145ea8c0904a22e62010cf630e9e10b42c685f30049007e189805c801f008400b8599004e007c2c882d3001e135415f803c803f009c282801f05bd009e2cc859301a202ac6c6829500420aac00b84e905a6003c0598d4509aa013402e832f05f201c200ac14501de0052010c0170556084200dc10101762f1a00acc9f00c5000600d841d0246107407f8019006e0d9c20e8037000205cc20d8cbf002a13c43404015806e066c02e84a101fe32fc209801909e2005400d8149138e049c0d38128803732fc2808d8d08c20fa413d8134802b017465f84f1082600dc25084e90556)) (q (ReplayFast.packedGroup 5 0x53465d817f0c3e000a003c00b003e003400e8017001e001c02d8b551806300467480490049001e00f801d002e001c155805716ca00ac00480230a2a030c079400f8016007c0068017000e00440078b6500562d54153850b0a2a269c65d89b31e45003e00e8017003200746748025002e001c33c8021027e00bc00f800d000e03dc00e8027008a1fe47448103001e012a008c00b006e003400e8017000e139c0088ce91d522a5433c81f5030a146401080b1017e040a008c4e7003e005c0158b550a2a3c8c15580c30309002e0058111003e003400e8017000e0d6466488e5169a2d540c6801d06b22d34003801f002e23945aa8b97027e0aac00487ed006a2892006c01d002e001c02a803b00620034012803d003e00ac19788e51526139c60181d700b600a4001400d801600ec0888055003a001c00f850b0a0a14540068e13036601d4155895719760144008400d80aa005c003800b134e003413e804300c6004c01980a88027004c016403b803a001c022401b803a002c089803e80272d940ed8c32802300d43bf804d1771002e003801f003a005c0208039008a0004005877f05b6013c0e0800300a617cc79e8f390025002e022810101ee004400d8047001600ec3b64045820200d405d80451771014e75481d300ce193405f82190205013e34382db0562013a028c003010201f425d8eba801b09cc61a400b801a002a027c00d01c90136006882c809700340d54047801a1df2022c00d153100265418008807f003467240378b3e0022014c2ab1539009600484d5001210940068009004a10740bc4025801210740048bf3000e00dc5e580250eee00fc0148c3e807f002400384d1001a00943b4876d11ca1df40d18c06806f001c0804025806e00945b440378012108400481170bb22edc01b8bf30cf22774112806b152a2f2c61f8c07014a30dc506812d0b9e09ac6218c4919e217e417e83c7068a075425c80eb000500de08b8039006b00340bc4025801a045c0128bf3007205e2012c00900aa04645e580e3084201b200cc2ab00ad0046004800d083a100a006c0090ac600240068019003a001c08084d500422d3400880310f91004600485a10032007400380410ed21ebc15480e104021e52006c009000e007405d801909aa000402c80f700821dfc0138011003e00d412b87e3055a2d7c274800d008a03a4472815701ae00aa00fc4d10011006600484d5001206b400c401b8042009200cc009003600740038001004e0104008801901ea1dfc2688035007e095c3b582ad008a239400f4029807e1ec200cc0090b4200740038101008200845a6801902d60aa407082090006) (ReplayFast.packedGroup 1 0x5400080390082002c00f800d003a005c0038225054606cc3078b6716ca00ac15585050a2a006c5b68b6116a60f240628b6b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26695 : (runProg 6 (evenMask 217) (s26695,get4 s26695 0) p26695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h54 h64 h75 h78 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u105 := (R u108 (R u107 (R u75 Z2219 75) 107) 108)
  have u111 := (R u108 (R u107 (R u75 Z2222 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2224 75) 107) 108)
  have u123 := (R u108 (R u107 (R u75 Z2225 75) 107) 108)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5645,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2157 u44 44),(R Z7523 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3509⟩,⟨⟨(R Z268 u14 14),(R (R Z5046 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1389 u123 123),Z5827,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u108 Z2493 108),Z3738⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5201 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R Z6410 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2860 120),(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5381 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z6893,Z1925,Z1925⟩,(R u126 (R Z3210 u125 125) 126),(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4979 u14 14) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1127,Z5707,Z1127,Z1127⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7591 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3546⟩,⟨⟨(R u71 Z318 71),(R (R Z5073 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5859 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2560,Z3789⟩,⟨⟨(R u75 Z575 75),Z5285,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1746,(R (R Z6542 u28 28) u99 99),Z1746,Z1746⟩,(R u57 Z2939 57),(R (R Z4115 u14 14) u78 78)⟩,⟨⟨Z877,(R (R Z5408 u90 90) u117 117),Z877,Z877⟩,⟨Z1959,Z6954,Z1959,Z1959⟩,(R u126 Z3303 126),Z4843⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4998 u14 14) u78 78) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1206 u23 23) u56 56),Z5745,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2320,(R Z7747 u28 28),Z2320,Z2320⟩,Z3616⟩,⟨⟨(R u7 Z340 7),(R Z5125 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1584,Z6042,Z1584,Z1584⟩,(R u116 Z2643 116),Z3835⟩,⟨⟨(R u93 Z641 93),(R Z5321 u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1789 u43 43),(R Z6662 u111 111),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4308 u90 90)⟩,⟨⟨Z926,Z5467,Z926,Z926⟩,⟨(R u7 Z1990 7),(R Z7097 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z166,(R (R Z5019 u14 14) u78 78),Z166,Z166⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5775 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 Z2388 126),Z3675⟩,⟨⟨Z387,(R Z5170 u84 84),Z387,Z387⟩,⟨Z1637,(R Z6310 u28 28),Z1637,Z1637⟩,(R Z2744 u54 54),Z3876⟩,⟨⟨Z777,(R Z5361 u90 90),Z777,Z777⟩,⟨(R u116 Z1863 116),(R Z6829 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z3115 116),(R Z4635 u117 117)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5602,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 Z2059 120),Z7403,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3415,(R (R Z4926 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z5661,Z1108,Z1108⟩,⟨(R Z2162 u44 44),(R (R Z7528 u28 28) u111 111),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3519⟩,⟨⟨Z289,(R (R (R Z5052 u14 14) u78 78) u117 117),Z289,Z289⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5833 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2500,Z3757⟩,⟨⟨(R u75 Z522 75),Z5211,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R Z1706 u99 99) u105 105),Z6430,(R (R Z1706 u99 99) u105 105),(R (R Z1706 u99 99) u105 105)⟩,(R u120 Z2914 120),(R (R Z4075 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5393 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1935,(R Z6898 u111 111),Z1935,Z1935⟩,(R Z3233 u64 64),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4984 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z5716,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2281 108),(R Z7633 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3566⟩,⟨⟨(R u71 Z324 71),(R (R Z5078 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5970,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R Z2585 u54 54),Z3806⟩,⟨⟨(R u108 (R u75 Z579 75) 108),Z5292,(R u108 (R u75 Z579 75) 108),(R u108 (R u75 Z579 75) 108)⟩,⟨Z1756,(R Z6566 u28 28),Z1756,Z1756⟩,(R u57 Z2943 57),(R Z4167 u84 84)⟩,⟨⟨Z884,(R (R Z5414 u90 90) u117 117),Z884,Z884⟩,⟨Z1968,Z6965,Z1968,Z1968⟩,Z3318,Z4853⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5004 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z5752,Z1222,Z1222⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R Z7760 u28 28) u111 111),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3633⟩,⟨⟨(R u7 Z344 7),(R Z5132 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1589,Z6070,Z1589,Z1589⟩,(R u116 Z2694 116),Z3858⟩,⟨⟨(R u7 Z707 7),(R Z5340 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z6717,Z1819,Z1819⟩,(R u126 (R u121 Z2997 121) 126),Z4364⟩,⟨⟨(R Z943 u23 23),Z5472,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z7130 u28 28) u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3359,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5031 u14 14) u78 78),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5781,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2404,Z3691⟩,⟨⟨(R u65 Z418 65),(R Z5178 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1643,Z6330,Z1643,Z1643⟩,(R u126 (R u120 Z2813 120) 126),Z3880⟩,⟨⟨Z791,(R Z5366 u90 90),Z791,Z791⟩,⟨Z1893,(R Z6843 u28 28),Z1893,Z1893⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R Z1049 u23 23) u29 29),Z5610,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R u120 Z2070 120),(R Z7434 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3447,(R (R Z4931 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4956 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R Z5683 u117 117),Z1116,Z1116⟩,⟨(R Z2187 u105 105),Z7545,(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3525⟩,⟨⟨Z296,(R Z5058 u84 84),Z296,Z296⟩,⟨(R u93 Z1474 93),Z5841,(R u93 Z1474 93),(R u93 Z1474 93)⟩,(R u57 Z2512 57),Z3763⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z5263,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1723,(R Z6494 u28 28),Z1723,Z1723⟩,(R u120 (R u116 Z2921 116) 120),(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5398 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u54 54),(R Z6936 u28 28),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R Z3259 u123 123) u125 125),(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4989 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z5730,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2285 108),(R Z7688 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3572⟩,⟨⟨(R u71 Z332 71),(R (R Z5083 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1560,(R Z5990 u28 28),Z1560,Z1560⟩,Z2596,Z3820⟩,⟨⟨Z586,Z5302,Z586,Z586⟩,⟨Z1760,(R Z6602 u99 99),Z1760,Z1760⟩,(R u57 Z2947 57),Z4208⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5441,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1974,(R Z6993 u28 28),Z1974,Z1974⟩,Z3326,Z4867⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1229 u84 84),Z5766,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2356 62),(R Z7822 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3647⟩,⟨⟨(R u71 Z364 71),(R Z5143 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1594 93),Z6098,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 (R u116 Z2703 116) 120),Z3862⟩,⟨⟨(R u7 Z725 7),(R (R Z5348 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6779,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z3029 57),(R Z4500 u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5495 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z2024 u99 99) u111 111),Z7147,(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,Z3378,(R (R (R Z4916 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5036 u14 14) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5788,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,(R Z2427 u43 43),Z3708⟩,⟨⟨Z440,(R (R Z5189 u84 84) u117 117),Z440,Z440⟩,⟨Z1650,(R Z6363 u28 28),Z1650,Z1650⟩,Z2825,Z3885⟩,⟨⟨Z803,(R Z5371 u90 90),Z803,Z803⟩,⟨Z1899,Z6885,Z1899,Z1899⟩,(R u126 Z3202 126),(R (R Z4738 u14 14) u78 78)⟩,⟨⟨Z1076,Z5616,Z1076,Z1076⟩,⟨(R u120 Z2075 120),(R Z7447 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3472,(R (R Z4936 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4961 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,Z5696,Z1123,Z1123⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7578 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3531⟩,⟨⟨(R u7 Z304 7),(R Z5066 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1485 93),(R Z5849 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u121 Z2542 121),Z3780⟩,⟨⟨Z557,Z5272,Z557,Z557⟩,⟨Z1729,Z6514,Z1729,Z1729⟩,(R u120 Z2928 120),(R (R Z4095 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),(R Z5403 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1952,(R Z6949 u28 28),Z1952,Z1952⟩,(R u126 (R u120 Z3292 120) 126),Z4838⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4994 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z5737,Z1182,Z1182⟩,⟨Z2306,(R Z7696 u28 28),Z2306,Z2306⟩,Z3606⟩,⟨⟨(R u7 Z336 7),(R Z5097 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1580 93),Z6010,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2613,Z3824⟩,⟨⟨(R u108 Z592 108),(R Z5315 u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1764,(R Z6634 u99 99),Z1764,Z1764⟩,(R u121 Z2962 121),Z4248⟩,⟨⟨(R Z915 u90 90),Z5458,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1981 7),(R Z7072 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3337,(R Z4899 u117 117)⟩⟩,⟨⟨⟨Z161,(R (R Z5014 u14 14) u78 78),Z161,Z161⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5770 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2377 126),Z3661⟩,⟨⟨(R u71 Z368 71),(R (R Z5153 u84 84) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1614,Z6138,Z1614,Z1614⟩,Z2735,Z3868⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5353 u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u108 Z1859 108),(R Z6799 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4539 u117 117)⟩,⟨⟨Z976,(R Z5505 u117 117),Z976,Z976⟩,⟨(R Z2053 u56 56),Z7337,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3385,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5041 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u75 Z1375 75),Z5821,(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R (R Z2475 u44 44) u64 64),Z3715⟩,⟨⟨Z470,(R Z5196 u90 90),Z470,Z470⟩,⟨Z1657,Z6378,Z1657,Z1657⟩,(R u120 Z2856 120),(R Z3979 u84 84)⟩,⟨⟨(R Z807 u78 78),(R Z5376 u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1921 u117 117),Z6889,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 Z3206 126),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z1088,Z5638,Z1088,Z1088⟩,⟨Z2136,(R Z7502 u28 28),Z2136,Z2136⟩,Z3501,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R Z5649 u117 117),Z1103,Z1103⟩,⟨(R Z2159 u44 44),(R (R Z7524 u28 28) u99 99),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3512⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5047 u14 14) u78 78) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1426,(R Z5828 u117 117),Z1426,Z1426⟩,Z2495,Z3739⟩,⟨⟨(R Z490 u90 90),(R Z5203 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1692 65),Z6414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2877 u117 117),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5390 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z6894 u99 99),Z1928,Z1928⟩,Z3211,(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4980 u14 14) u78 78),Z35,Z35⟩,⟨Z1128,Z5712,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7592 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3547⟩,⟨⟨(R u71 Z320 71),(R (R Z5075 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5862,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2570,Z3801⟩,⟨⟨(R u108 (R u75 Z576 75) 108),(R Z5288 u117 117),(R u108 (R u75 Z576 75) 108),(R u108 (R u75 Z576 75) 108)⟩,⟨Z1749,(R Z6546 u28 28),Z1749,Z1749⟩,(R u57 Z2940 57),(R (R Z4119 u14 14) u78 78)⟩,⟨⟨Z879,(R Z5410 u90 90),Z879,Z879⟩,⟨Z1961,(R Z6956 u111 111),Z1961,Z1961⟩,(R u126 (R u120 Z3304 120) 126),Z4847⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5000 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1207 u23 23) u56 56),Z5746,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2330,(R (R Z7749 u28 28) u99 99),Z2330,Z2330⟩,Z3619⟩,⟨⟨(R u7 Z341 7),(R Z5126 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1585,Z6046,Z1585,Z1585⟩,(R u116 Z2646 116),Z3837⟩,⟨⟨(R u93 Z644 93),(R Z5322 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1790 u43 43),Z6670,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4311 u90 90)⟩,⟨⟨(R Z938 u23 23),Z5468,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1992 7),Z7107,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5020 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5777,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 Z2391 126),Z3677⟩,⟨⟨(R u1 Z392 1),(R Z5171 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1638,(R Z6311 u28 28),Z1638,Z1638⟩,Z2745,Z3877⟩,⟨⟨(R Z779 u14 14),(R Z5362 u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6839 u28 28),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u116 (R u108 Z3117 108) 116),(R Z4679 u117 117)⟩,⟨⟨Z1023,Z5603,Z1023,Z1023⟩,⟨(R u120 Z2062 120),(R Z7408 u111 111),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3437,(R (R Z4927 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4953 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,Z5666,Z1112,Z1112⟩,⟨(R u108 Z2173 108),(R Z7539 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3521⟩,⟨⟨Z292,(R (R (R Z5053 u14 14) u78 78) u117 117),Z292,Z292⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5834 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R Z2504 u111 111),Z3759⟩,⟨⟨(R u107 (R u75 Z523 75) 107),Z5212,(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1712,(R Z6438 u111 111),Z1712,Z1712⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5395 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6900,Z1937,Z1937⟩,(R Z3234 u64 64),(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4985 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z5725,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2282 108),Z7661,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3568⟩,⟨⟨(R u71 Z326 71),(R (R Z5080 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5974,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R (R Z2586 u52 52) u54 54),Z3808⟩,⟨⟨(R u75 Z580 75),(R Z5294 u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1757,Z6570,Z1757,Z1757⟩,(R u57 Z2944 57),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨Z887,(R Z5417 u90 90),Z887,Z887⟩,⟨Z1971,(R Z6972 u28 28),Z1971,Z1971⟩,Z3319,Z4857⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5005 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1223 120),Z5762,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2348,(R Z7809 u111 111),Z2348,Z2348⟩,Z3642⟩,⟨⟨(R u71 Z361 71),(R Z5138 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1590 93),(R Z6074 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 (R u116 Z2697 116) 120),Z3859⟩,⟨⟨(R u7 Z713 7),(R Z5341 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1822,(R Z6721 u28 28),Z1822,Z1822⟩,(R u57 Z3019 57),Z4424⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5486,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),(R Z7132 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R Z5032 u14 14) u78 78) u117 117),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1341,Z5782,Z1341,Z1341⟩,Z2411,Z3694⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5181 u84 84),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1644,Z6354,Z1644,Z1644⟩,(R u126 Z2815 126),Z3881⟩,⟨⟨Z794,(R Z5367 u90 90),Z794,Z794⟩,⟨Z1894,(R (R Z6845 u28 28) u111 111),Z1894,Z1894⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨(R u93 Z1051 93),Z5611,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2071,(R Z7444 u28 28),Z2071,Z2071⟩,Z3469,(R (R Z4932 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4958 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,Z5685,Z1118,Z1118⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7547 u99 99),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3527⟩,⟨⟨(R Z297 u78 78),(R Z5060 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1476 93),Z5842,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u57 Z2518 57),Z3775⟩,⟨⟨(R u107 (R u75 Z538 75) 107),Z5266,(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1724,Z6498,Z1724,Z1724⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z4091 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5399 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u54 54),Z6946,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4990 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),Z5731,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2287 108),(R Z7689 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3574⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5086 u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1563,Z5994,Z1563,Z1563⟩,(R u116 Z2599 116),Z3821⟩,⟨⟨(R u108 Z587 108),(R Z5308 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1761,Z6610,Z1761,Z1761⟩,(R u57 Z2948 57),Z4211⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5442,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1975,(R (R Z6994 u28 28) u99 99),Z1975,Z1975⟩,Z3328,Z4881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5010 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5767,Z1235,Z1235⟩,⟨(R u62 Z2360 62),(R (R Z7824 u99 99) u111 111),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3649⟩,⟨⟨(R u71 Z365 71),(R Z5146 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1595 93),Z6114,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 (R u116 Z2704 116) 120),Z3863⟩,⟨⟨(R u71 Z733 71),(R Z5350 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 Z1855 108),(R Z6783 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z3031 57),Z4508⟩,⟨⟨(R Z969 u67 67),Z5498,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2030,Z7158,Z2030,Z2030⟩,Z3380,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5037 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z5817,Z1369,Z1369⟩,Z2454,Z3710⟩,⟨⟨Z450,(R Z5192 u84 84),Z450,Z450⟩,⟨Z1653,Z6366,Z1653,Z1653⟩,Z2836,Z3886⟩,⟨⟨Z804,(R Z5372 u90 90),Z804,Z804⟩,⟨Z1902,Z6886,Z1902,Z1902⟩,(R u126 Z3203 126),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z1077,Z5626,Z1077,Z1077⟩,⟨(R u120 Z2076 120),(R Z7448 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3489,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,Z5697,Z1124,Z1124⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7588 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3533⟩,⟨⟨(R u7 Z306 7),(R Z5068 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1487 93),Z5852,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u121 Z2547 121),Z3782⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z5273 u117 117),(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z1734,(R Z6522 u111 111),Z1734,Z1734⟩,(R u57 Z2935 57),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z864,(R (R Z5404 u90 90) u117 117),Z864,Z864⟩,⟨Z1954,Z6950,Z1954,Z1954⟩,(R u126 Z3293 126),Z4839⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4995 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5738,Z1193,Z1193⟩,⟨Z2310,(R (R Z7741 u28 28) u99 99),Z2310,Z2310⟩,Z3610⟩,⟨⟨(R u7 Z337 7),(R (R Z5098 u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1581 93),(R Z6018 u111 111),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2632,Z3825⟩,⟨⟨Z599,(R Z5316 u90 90),Z599,Z599⟩,⟨Z1771,(R (R Z6642 u99 99) u111 111),Z1771,Z1771⟩,(R (R (R u121 (R Z2964 u105 105) 121) u123 123) u125 125),(R Z4275 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5462,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z7083,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339,(R Z4900 u117 117)⟩⟩,⟨⟨⟨Z162,(R (R Z5015 u14 14) u78 78),Z162,Z162⟩,⟨(R u121 Z1276 121),Z5772,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2380 126),Z3663⟩,⟨⟨(R u71 Z369 71),(R Z5156 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6139,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2740 u54 54),Z3873⟩,⟨⟨(R u71 Z745 71),(R Z5355 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1860 116),Z6801,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4567⟩,⟨⟨Z982,Z5593,Z982,Z982⟩,⟨(R Z2054 u56 56),(R Z7357 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3386,(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5042 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u75 Z1379 75),Z5822,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R (R Z2477 u44 44) u64 64),Z3733⟩,⟨⟨Z481,(R Z5197 u90 90),Z481,Z481⟩,⟨Z1658,Z6382,Z1658,Z1658⟩,(R u120 Z2857 120),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z808 u78 78),(R Z5377 u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1922 u117 117),Z6890,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 Z3207 126),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R Z1097 u30 30),(R Z5639 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2141,Z7506,Z2141,Z2141⟩,Z3503,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1104,Z5652,Z1104,Z1104⟩,⟨(R Z2160 u44 44),(R Z7525 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3515⟩,⟨⟨Z270,(R (R Z5049 u14 14) u78 78),Z270,Z270⟩,⟨Z1427,Z5830,Z1427,Z1427⟩,(R u108 Z2497 108),Z3754⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5206 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),Z6418,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5391 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1929,Z6895,Z1929,Z1929⟩,Z3231,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4981 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R Z5713 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z7594 u28 28) u111 111),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3550⟩,⟨⟨(R u71 Z321 71),(R (R Z5076 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5865 u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R (R Z2581 u52 52) u54 54),Z3803⟩,⟨⟨(R u75 Z577 75),Z5290,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1751,(R Z6550 u28 28),Z1751,Z1751⟩,(R u57 Z2941 57),(R Z4123 u84 84)⟩,⟨⟨Z881,(R Z5411 u90 90),Z881,Z881⟩,⟨Z1963,Z6958,Z1963,Z1963⟩,(R u126 (R u120 Z3305 120) 126),Z4848⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5001 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),(R Z5748 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R Z7753 u28 28) u99 99),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z342 7),(R Z5127 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1586,Z6050,Z1586,Z1586⟩,(R (R Z2665 u99 99) u123 123),Z3839⟩,⟨⟨(R Z647 u78 78),(R (R Z5323 u90 90) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1791 u43 43),(R Z6678 u111 111),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u126 (R u121 Z2992 121) 126),Z4339⟩,⟨⟨(R Z940 u23 23),(R Z5469 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1993 7),(R Z7118 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5029 u14 14) u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5778,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R Z2396 u78 78),Z3689⟩,⟨⟨(R u1 Z395 1),(R Z5172 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1639,Z6318,Z1639,Z1639⟩,(R u126 (R u120 Z2809 120) 126),Z3878⟩,⟨⟨(R Z780 u14 14),(R Z5363 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1871,(R Z6840 u28 28),Z1871,Z1871⟩,(R u62 (R u57 Z3125 57) 62),Z4691⟩,⟨⟨(R (R Z1044 u23 23) u29 29),Z5606,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u120 Z2064 120),(R Z7413 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3443,(R (R Z4929 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4954 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,(R Z5668 u117 117),Z1113,Z1113⟩,⟨(R u108 Z2175 108),Z7541,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3522⟩,⟨⟨(R Z294 u78 78),(R (R Z5056 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1445 u84 84),Z5837,(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2507,Z3760⟩,⟨⟨(R u107 (R u75 Z526 75) 107),Z5216,(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1715,(R Z6454 u28 28),Z1715,Z1715⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4080 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5396 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1945 u54 54),Z6918,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3246,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4986 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),Z5726,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2283 108),Z7673,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3569⟩,⟨⟨(R u71 Z330 71),(R (R Z5081 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),Z5978,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2589 116),Z3809⟩,⟨⟨(R u108 (R u75 Z581 75) 108),Z5296,(R u108 (R u75 Z581 75) 108),(R u108 (R u75 Z581 75) 108)⟩,⟨Z1758,(R Z6574 u99 99),Z1758,Z1758⟩,(R u57 Z2945 57),(R Z4184 u84 84)⟩,⟨⟨Z897,Z5432,Z897,Z897⟩,⟨Z1972,Z6976,Z1972,Z1972⟩,Z3321,Z4862⟩⟩,⟨⟨⟨Z87,(R (R Z5006 u14 14) u78 78),Z87,Z87⟩,⟨(R u120 Z1224 120),Z5763,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2351 62),Z7811,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3644⟩,⟨⟨(R u71 Z362 71),(R Z5140 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1591 93),Z6082,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 (R u116 Z2698 116) 120),Z3860⟩,⟨⟨(R u7 Z714 7),(R Z5342 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,(R Z6738 u28 28),Z1825,Z1825⟩,(R u57 Z3020 57),Z4472⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5490 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z7134 u28 28) u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z5034 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1363 u28 28),(R Z5784 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2417,Z3696⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5182 u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1646,Z6358,Z1646,Z1646⟩,(R u126 Z2816 126),Z3882⟩,⟨⟨Z801,(R Z5368 u90 90),Z801,Z801⟩,⟨Z1897,(R Z6847 u28 28),Z1897,Z1897⟩,(R u126 Z3200 126),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R u93 Z1054 93),(R Z5613 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u120 Z2072 120),(R Z7445 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3470,(R (R (R Z4933 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4959 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,Z5686,Z1119,Z1119⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7558 u111 111),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3528⟩,⟨⟨(R Z298 u78 78),(R Z5061 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1481 93),Z5845,(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u121 Z2535 121),Z3776⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5267,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1726,Z6502,Z1726,Z1726⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4092 u14 14) u78 78)⟩,⟨⟨(R u65 Z853 65),(R Z5401 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1950 u54 54),Z6947,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4803⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4991 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R Z5734 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2294 108),(R (R Z7690 u28 28) u99 99),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3575⟩,⟨⟨Z334,(R (R Z5087 u84 84) u90 90),Z334,Z334⟩,⟨(R (R Z1574 u23 23) u29 29),Z5998,(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,(R u116 Z2602 116),Z3822⟩,⟨⟨(R u108 Z590 108),(R Z5309 u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1762,(R Z6618 u111 111),Z1762,Z1762⟩,(R u121 Z2951 121),Z4231⟩,⟨⟨(R Z913 u84 84),Z5452,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1976,(R Z6995 u28 28),Z1976,Z1976⟩,Z3331,Z4892⟩⟩,⟨⟨⟨Z141,(R (R Z5011 u14 14) u78 78),Z141,Z141⟩,⟨(R u57 Z1239 57),Z5768,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 Z2362 62),Z3651⟩,⟨⟨(R u71 Z366 71),(R Z5150 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1604,(R Z6130 u28 28),Z1604,Z1604⟩,(R u120 (R u116 Z2709 116) 120),Z3864⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5351 u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1857,(R Z6796 u28 28),Z1857,Z1857⟩,(R u57 Z3033 57),Z4511⟩,⟨⟨Z971,Z5502,Z971,Z971⟩,⟨Z2041,(R Z7310 u28 28),Z2041,Z2041⟩,Z3382,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u75 Z1370 75),Z5818,(R u75 Z1370 75),(R u75 Z1370 75)⟩,Z2458,Z3712⟩,⟨⟨Z456,(R Z5193 u90 90),Z456,Z456⟩,⟨Z1654,Z6370,Z1654,Z1654⟩,(R (R Z2849 u23 23) u56 56),(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R Z805 u78 78),(R Z5374 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1919,Z6887,Z1919,Z1919⟩,(R u126 Z3204 126),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z1079,Z5630,Z1079,Z1079⟩,⟨Z2078,(R Z7491 u28 28),Z2078,Z2078⟩,Z3498,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4964 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z5701,Z1125,Z1125⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7589 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3534⟩,⟨⟨(R u7 Z310 7),(R Z5071 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1490 93),Z5856,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u121 Z2548 121),Z3783⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z5275,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨Z1743,(R Z6534 u28 28),Z1743,Z1743⟩,(R u57 Z2936 57),(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z873,(R Z5406 u90 90),Z873,Z873⟩,⟨Z1955,(R Z6952 u99 99),Z1955,Z1955⟩,(R u126 Z3294 126),Z4841⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4996 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1203 u23 23),Z5741,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2316,(R Z7742 u28 28),Z2316,Z2316⟩,Z3613⟩,⟨⟨(R u7 Z338 7),(R Z5119 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1582 93),Z6026,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2635 u52 52),Z3830⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5319 u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1787 u43 43),(R Z6650 u99 99),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4276 u90 90)⟩,⟨⟨Z917,Z5465,Z917,Z917⟩,⟨(R u7 Z1986 7),Z7084,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3341,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5016 u14 14) u78 78),Z163,Z163⟩,⟨(R u121 Z1277 121),Z5773,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2382 126),Z3671⟩,⟨⟨(R u71 Z370 71),(R Z5165 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6294,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2741 u54 54),Z3874⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5357 u90 90),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6808 u28 28),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4575 u117 117)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5594 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2055 u56 56),Z7400,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3388,(R (R Z4924 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u75 Z1381 75),(R Z5824 u117 117),(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R (R Z2480 u44 44) u64 64),Z3735⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5198 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),(R Z6390 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2858 120),(R (R Z4053 u14 14) u78 78)⟩,⟨⟨Z809,(R (R Z5378 u90 90) u117 117),Z809,Z809⟩,⟨(R Z1923 u117 117),(R Z6891 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3208 126),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5641,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2143,(R Z7512 u28 28),Z2143,Z2143⟩,Z3505,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,Z5653,Z1105,Z1105⟩,⟨Z2161,(R Z7526 u28 28),Z2161,Z2161⟩,Z3517⟩,⟨⟨Z285,(R (R Z5050 u14 14) u78 78),Z285,Z285⟩,⟨Z1430,Z5831,Z1430,Z1430⟩,(R u108 Z2498 108),Z3756⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5207 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R Z6422 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R u1 Z828 1),(R Z5392 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1931,Z6896,Z1931,Z1931⟩,(R Z3232 u64 64),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4983 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5715,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2279 108),(R Z7596 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3564⟩,⟨⟨(R u71 Z322 71),(R (R Z5077 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5871 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2582 u52 52) u54 54),Z3805⟩,⟨⟨(R u75 Z578 75),Z5291,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1755,(R (R Z6558 u28 28) u111 111),Z1755,Z1755⟩,(R u57 Z2942 57),(R Z4144 u84 84)⟩,⟨⟨Z882,(R (R Z5413 u90 90) u117 117),Z882,Z882⟩,⟨Z1965,(R Z6961 u28 28),Z1965,Z1965⟩,(R u126 Z3306 126),Z4849⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5002 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1217 120),(R Z5749 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z7754 u28 28),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3632⟩,⟨⟨(R u7 Z343 7),(R Z5128 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1588,(R Z6062 u28 28),Z1588,Z1588⟩,(R u120 (R u116 Z2693 116) 120),Z3854⟩,⟨⟨Z705,(R Z5326 u90 90),Z705,Z705⟩,⟨Z1818,Z6713,Z1818,Z1818⟩,(R u126 (R u121 Z2996 121) 126),Z4347⟩,⟨⟨(R Z942 u23 23),Z5471,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1995 7),(R Z7129 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3357,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5030 u14 14) u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1312 u28 28),(R Z5779 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2403,Z3690⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5176 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1640,(R Z6322 u99 99),Z1640,Z1640⟩,(R u126 (R u120 Z2812 120) 126),Z3879⟩,⟨⟨Z790,(R Z5365 u90 90),Z790,Z790⟩,⟨Z1879,(R (R Z6841 u28 28) u99 99),Z1879,Z1879⟩,(R u62 (R u57 Z3129 57) 62),(R Z4719 u117 117)⟩,⟨⟨(R Z1046 u23 23),Z5609,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u120 Z2068 120),Z7428,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3446,(R (R Z4930 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4955 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5670,Z1114,Z1114⟩,⟨(R u108 Z2177 108),(R Z7543 u111 111),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3524⟩,⟨⟨(R Z295 u78 78),(R (R Z5057 u84 84) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5839 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u57 Z2509 57),Z3762⟩,⟨⟨(R u107 (R u75 Z529 75) 107),Z5241,(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1718,Z6462,Z1718,Z1718⟩,(R u120 Z2920 120),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5397 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1946,Z6926,Z1946,Z1946⟩,(R (R (R Z3258 u111 111) u123 123) u125 125),Z4778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z5728 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2284 108),(R Z7675 u111 111),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3570⟩,⟨⟨(R u71 Z331 71),(R (R Z5082 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,Z5986,Z1553,Z1553⟩,(R u116 Z2590 116),Z3818⟩,⟨⟨(R u108 (R u75 Z582 75) 108),Z5301,(R u108 (R u75 Z582 75) 108),(R u108 (R u75 Z582 75) 108)⟩,⟨Z1759,Z6582,Z1759,Z1759⟩,(R u57 Z2946 57),(R Z4187 u84 84)⟩,⟨⟨Z909,Z5437,Z909,Z909⟩,⟨Z1973,(R Z6982 u28 28),Z1973,Z1973⟩,Z3322,Z4863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5007 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5764 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2354 62),(R Z7816 u111 111),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3645⟩,⟨⟨(R u71 Z363 71),(R Z5142 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1592 93),(R Z6090 u111 111),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u116 Z2700 116),Z3861⟩,⟨⟨(R u7 Z720 7),(R Z5346 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,Z6742,Z1831,Z1831⟩,(R u57 Z3022 57),(R Z4499 u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5492,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),Z7146,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3375,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5035 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5785 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R Z2426 u43 43),Z3707⟩,⟨⟨(R u65 Z430 65),(R (R Z5188 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,(R Z6362 u28 28),Z1649,Z1649⟩,(R u126 Z2818 126),Z3883⟩,⟨⟨Z802,(R (R Z5369 u90 90) u117 117),Z802,Z802⟩,⟨Z1898,(R Z6875 u111 111),Z1898,Z1898⟩,(R u126 Z3201 126),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R Z1072 u117 117),Z5615,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 Z2073 120),(R (R Z7446 u28 28) u99 99),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3471,(R (R Z4935 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4960 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,Z5691,Z1121,Z1121⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7568 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3530⟩,⟨⟨(R u7 Z302 7),(R Z5062 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u93 Z1484 93),(R Z5848 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u121 Z2541 121),Z3778⟩,⟨⟨Z546,Z5271,Z546,Z546⟩,⟨Z1727,(R Z6506 u99 99),Z1727,Z1727⟩,(R u120 Z2924 120),(R (R Z4093 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),(R Z5402 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,Z6948,Z1951,Z1951⟩,(R u126 Z3291 126),Z4828⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4992 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,Z5736,Z1177,Z1177⟩,⟨Z2295,(R Z7692 u28 28),Z2295,Z2295⟩,Z3579⟩,⟨⟨(R u7 Z335 7),(R Z5096 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1579 u23 23) u29 29),(R Z6002 u99 99),(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,Z2611,Z3823⟩,⟨⟨(R u108 Z591 108),Z5312,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1763,Z6626,Z1763,Z1763⟩,(R u121 Z2953 121),(R Z4239 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5454,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,(R Z6996 u28 28),Z1977,Z1977⟩,Z3333,Z4893⟩⟩,⟨⟨⟨Z157,(R (R Z5013 u14 14) u78 78),Z157,Z157⟩,⟨(R u57 Z1245 57),Z5769,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u62 Z2365 62),Z3656⟩,⟨⟨(R u71 Z367 71),(R Z5151 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1606,(R Z6131 u28 28),Z1606,Z1606⟩,(R u116 (R Z2716 u84 84) 116),Z3866⟩,⟨⟨(R u71 Z739 71),(R Z5352 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6798,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z3071,Z4531⟩,⟨⟨Z973,(R Z5504 u117 117),Z973,Z973⟩,⟨Z2052,(R Z7322 u28 28),Z2052,Z2052⟩,Z3384,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5040 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u75 Z1373 75),(R Z5819 u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,Z2463,Z3713⟩,⟨⟨(R Z462 u14 14),(R Z5195 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1656,(R Z6374 u99 99),Z1656,Z1656⟩,(R (R Z2850 u23 23) u56 56),(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R Z806 u78 78),(R Z5375 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1920 u117 117),Z6888,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 Z3205 126),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z1082,Z5636,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z7493,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4965 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R Z5703 u117 117),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z7590 u28 28) u99 99),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3545⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5072 u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5858 u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R Z2556 u117 117),Z3786⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5276,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1744,(R Z6538 u28 28),Z1744,Z1744⟩,(R u57 Z2938 57),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨Z875,(R Z5407 u90 90),Z875,Z875⟩,⟨Z1957,Z6953,Z1957,Z1957⟩,(R u126 (R u120 Z3301 120) 126),Z4842⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4997 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5742,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2319,(R Z7743 u28 28),Z2319,Z2319⟩,Z3615⟩,⟨⟨(R u7 Z339 7),(R Z5121 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1583 93),Z6030,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u116 Z2640 116),Z3833⟩,⟨⟨(R Z625 u29 29),(R Z5320 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1788,Z6654,Z1788,Z1788⟩,(R u62 (R u57 Z2970 57) 62),(R Z4283 u90 90)⟩,⟨⟨Z921,Z5466,Z921,Z921⟩,⟨(R u7 Z1987 7),(R Z7085 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5017 u14 14) u78 78) u117 117),Z164,Z164⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5774,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2386 126),Z3672⟩,⟨⟨Z386,(R (R Z5168 u84 84) u117 117),Z386,Z386⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6298,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2743 u54 54),Z3875⟩,⟨⟨Z758,(R (R Z5359 u90 90) u117 117),Z758,Z758⟩,⟨(R u108 Z1862 108),Z6823,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4627⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5596,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2058,(R Z7401 u28 28),Z2058,Z2058⟩,Z3390,(R (R Z4925 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5045 u14 14) u78 78),Z247,Z247⟩,⟨(R u75 Z1384 75),Z5826,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R u108 Z2491 108),Z3737⟩,⟨⟨(R Z488 u78 78),(R Z5200 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u1 Z1666 1),Z6398,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2859 120),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R Z810 u78 78),(R Z5380 u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1924,Z6892,Z1924,Z1924⟩,(R u126 Z3209 126),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5642,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2154,(R Z7522 u28 28),Z2154,Z2154⟩,Z3506,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26695 ok26695)
